import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s29563 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9329115222) (lf 57349) (lf 57349)) (node (lf 10625756967207516225552) (lf 9371999937318829768768) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98530627489893313900199942) (lf 7674737324360576057356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140204310388959)) (node (node (lf 9740205152083120300038) (lf 981870486714236956) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1400875) (lf 8634058127770183745620) (lf 1400875) (lf 1400875)) (node (lf 5839151123) (lf 972891878788300822) (lf 5839151123) (lf 5839151123)) (lf 3277089)) (node (node (lf 11879456905) (lf 94566053478444) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 7674476113383164837896) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008928926708908190) (lf 891813892295540772) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260753)) (node (node (lf 972878684649324680) (lf 123151745466420) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 96114251527134608588390430) (lf 7305793433487435923464) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13503516619794991923246) (lf 972886382974910512) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 85770966892555))) (node (node (node (lf 1335429) (lf 774704903586414620) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 123151745466440) (lf 1335331) (lf 1335331)) (node (lf 12175256455500754599946) (lf 7231844334202947633172) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3318163)) (node (node (lf 9887652997285959254020) (lf 1144008871808172072) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26941055082509) (lf 8053899350) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564368533) (lf 7305793443383040573466) (lf 14564368533) (lf 14564368533)) (lf 3326251)) (node (node (lf 10403111059) (lf 116559775957036) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461703188) (lf 7231817306008113594376) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123710025113761) (lf 7305703377987562766374) (lf 123710025113761) (lf 123710025113761)) (lf 3375457)) (node (node (lf 18143888236565) (lf 864791192066850870) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551833759) (lf 5534689831825006821388) (lf 140200551833759) (lf 140200551833759)) (node (lf 15973613744) (lf 936857586492899398) (lf 15973613744) (lf 15973613744)) (lf 100059182333963))) (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 119860995244116) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 118759605043220) (lf 6375989323) (lf 6375989323)) (lf 3260685)) (node (node (lf 81605370723245044590002182) (lf 105561169854504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 1144037459111116896) (lf 3288719403) (lf 3288719403)) (node (lf 12765696388194831515674) (lf 7305676353091263610912) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3522871)) (node (node (lf 10537312389) (lf 94566053756972) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669479) (lf 7305649318299359805448) (lf 135802102669479) (lf 135802102669479)) (node (lf 1613989) (lf 8191237165519779430438) (lf 1613989) (lf 1613989)) (lf 3285391)) (node (node (lf 2214846491) (lf 981884780365398070) (lf 2214846491) (lf 2214846491)) (node (lf 106115221553312) (lf 6051225687487578062860) (lf 106115221553312) (lf 106115221553312)) (node (lf 135255098540210) (lf 8191246185913173721150) (lf 135255098540210) (lf 135255098540210)) (lf 425995))) (node (node (node (lf 13221798021) (lf 85769960620060) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 139652607492186) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 7305658333195195957270) (lf 1712209) (lf 1712209)) (lf 3277079)) (node (node (lf 1187857) (lf 1144030862041055272) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 118759067967536) (lf 16040452267) (lf 16040452267)) (node (lf 1826911) (lf 7453376406470775062560) (lf 1826911) (lf 1826911)) (lf 3162439)) (node (node (lf 12416458903) (lf 8053653556) (lf 12416458903) (lf 12416458903)) (node (lf 12819194011) (lf 7305703361494888349704) (lf 12819194011) (lf 12819194011)) (node (lf 109412288176133265261609002) (lf 999900283755282474) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3187075)) (node (node (lf 14966579355) (lf 119859653066816) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 828753600296828940) (lf 15235375299) (lf 15235375299)) (node (lf 17047675062) (lf 8191264204709729747014) (lf 17047675062) (lf 17047675062)) (lf 119856096297032)))) (node (node (node (node (lf 548869) (lf 9060679782) (lf 548869) (lf 548869)) (node (lf 12953329823) (lf 14630469704) (lf 12953329823) (lf 12953329823)) (node (lf 113263053914246) (lf 999917873928060940) (lf 113263053914246) (lf 113263053914246)) (lf 140204243271902)) (node (node (lf 221195) (lf 8634058096983858167836) (lf 221195) (lf 221195)) (node (lf 11745468587) (lf 9371954912317672259668) (lf 11745468587) (lf 11745468587)) (node (lf 14698569923) (lf 6125039693076896153626) (lf 14698569923) (lf 14698569923)) (lf 3309861)) (node (node (lf 14027202705) (lf 7822239236948668891180) (lf 14027202705) (lf 14027202705)) (node (lf 864788446912544912) (lf 828743704423596040) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1144036915530023070) (lf 7305793448880598712356) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3424597)) (node (node (lf 10404098780955983101962) (lf 119853613269044) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953575583) (lf 8781532959386884407304) (lf 12953575583) (lf 12953575583)) (node (lf 17114718443) (lf 999917876343980080) (lf 17114718443) (lf 17114718443)) (lf 1105931))) (node (node (node (lf 1597575) (lf 774704905868115996) (lf 1597575) (lf 1597575)) (node (lf 3422871587) (lf 119853613269064) (lf 3422871587) (lf 3422871587)) (node (lf 129207314768067) (lf 8781370836397368541204) (lf 129207314768067) (lf 129207314768067)) (lf 3514795)) (node (node (lf 702640716170477700) (lf 128649974415400) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11068262641749675245580) (lf 1008926170144309338) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232641372183) (lf 8781541976481743814682) (lf 52232641372183) (lf 52232641372183)) (lf 3211569)) (node (node (lf 14161240211) (lf 11543560236) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 6051252706886319079432) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622460577) (lf 891813892429758502) (lf 123709622460577) (lf 123709622460577)) (lf 3514795)) (node (node (lf 1279039888305635348) (lf 116560447045686) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926223028272) (lf 6124985642184786214924) (lf 175926223028272) (lf 175926223028272)) (node (lf 974899) (lf 936859785516154954) (lf 974899) (lf 974899)) (lf 9060401192))) (node (node (node (lf 2483200005) (lf 105563585773596) (lf 2483200005) (lf 2483200005)) (node (lf 10773096719422698307588) (lf 14228062292) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7449862223) (lf 972885281584218132) (lf 7449862223) (lf 7449862223)) (lf 3211535)) (node (node (lf 1433745) (lf 14227767336) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 891787501265010696) (lf 3154468903) (lf 3154468903)) (node (lf 14698504347) (lf 7305703374689027883040) (lf 14698504347) (lf 14698504347)) (lf 3309887)) (node (node (lf 1237015) (lf 1008900881376870444) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 828753600028393480) (lf 135802505322647) (lf 135802505322647)) (node (lf 13208400242012121219142) (lf 8191246172719034187814) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359091)) (node (node (lf 2080595991) (lf 981884782378696758) (lf 2080595991) (lf 2080595991)) (node (lf 5570601027) (lf 7305604284502109274124) (lf 5570601027) (lf 5570601027)) (node (lf 2023543) (lf 7453376426261984362564) (lf 2023543) (lf 2023543)) (lf 1008906381149601846))) (node (node (node (lf 188423) (lf 119857237147676) (lf 188423) (lf 188423)) (node (lf 819750800901554310) (lf 139653010145376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1513254010252492816) (lf 882806692101259286) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3195163)) (node (node (lf 5435957261) (lf 1008926169741606952) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 118760544362566) (lf 1450033) (lf 1450033)) (node (lf 69825498701911) (lf 8781541979780278698016) (lf 69825498701911) (lf 69825498701911)) (lf 3293511)) (node (node (lf 14564139159) (lf 14630469684) (lf 14564139159) (lf 14564139159)) (node (lf 12752076954) (lf 855785093397463048) (lf 12752076954) (lf 12752076954)) (node (lf 130857656139978) (lf 855785096081817648) (lf 130857656139978) (lf 130857656139978)) (lf 3416479)) (node (node (lf 8191210140627843104918) (lf 12885884992) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953868501719538221060) (lf 7305676342096147333132) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 25233924212) (lf 8781587036667273412678) (lf 25233924212) (lf 25233924212)) (lf 14228185172)))) (node (node (node (node (lf 548875) (lf 10469310492) (lf 548875) (lf 548875)) (node (lf 12953329821) (lf 983112) (lf 12953329821) (lf 12953329821)) (node (lf 44535120453701) (lf 7231817312605183361044) (lf 44535120453701) (lf 44535120453701)) (lf 1148553160883421374)) (node (node (lf 1269899) (lf 1144000075715624988) (lf 1269899) (lf 1269899)) (node (lf 11745452195) (lf 9371999948313946046548) (lf 11745452195) (lf 11745452195)) (node (lf 46734814781461) (lf 7674566195271317061658) (lf 46734814781461) (lf 46734814781461)) (lf 3260711)) (node (node (lf 1812111379) (lf 8265006130714777223212) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 972858892499451912) (lf 3557187603) (lf 3557187603)) (node (lf 193520556818464) (lf 972886382169604132) (lf 193520556818464) (lf 193520556818464)) (lf 3490135)) (node (node (lf 10537361555) (lf 123152148201524) (lf 10537361555) (lf 10537361555)) (node (lf 140200686117039) (lf 8191246156226359771144) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114718383) (lf 936853188446388286) (lf 17114718383) (lf 17114718383)) (lf 85771235688476))) (node (node (node (lf 1335443) (lf 85766739230748) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 1053965465221333064) (lf 12013838499) (lf 12013838499)) (node (lf 1053962173196812426) (lf 828753600833699860) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 3211529)) (node (node (lf 139275) (lf 981884780365135912) (lf 139275) (lf 139275)) (node (lf 95119232770189) (lf 1144034160576086106) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104419007622332438) (lf 7305649331493499338784) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3375413)) (node (node (lf 46732801122323) (lf 954857684774584364) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512784544503578646) (lf 7231844327605877866504) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6913024067) (lf 999900283486847014) (lf 6913024067) (lf 6913024067)) (lf 3457383)) (node (node (lf 88521223397517) (lf 12214648886) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389105) (lf 7010429357724455305228) (lf 106115691389105) (lf 106115691389105)) (node (lf 679987) (lf 122060287705182) (lf 679987) (lf 679987)) (lf 9060679720))) (node (node (node (lf 10000343173) (lf 8633941003393546321948) (lf 10000343173) (lf 10000343173)) (node (lf 94569074278532) (lf 835670) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040730831) (lf 8191246162823429537812) (lf 16040730831) (lf 16040730831)) (lf 3326223)) (node (node (lf 1695883) (lf 835624) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 118758262661156) (lf 7449468967) (lf 7449468967)) (node (lf 999919527894007962) (lf 118759605141536) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440961)) (node (node (lf 10256777044239291965446) (lf 12214255668) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651925142) (lf 972868788104249352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925227) (lf 1071975469710950438) (lf 1925227) (lf 1925227)) (lf 3252619)) (node (node (lf 6375596055) (lf 1144014369366786102) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 6125039685380314759180) (lf 13356277955) (lf 13356277955)) (node (lf 8121147447) (lf 7674755369545411149892) (lf 8121147447) (lf 8121147447)) (lf 105557948629003))) (node (node (node (lf 1237127) (lf 10469965852) (lf 1237127) (lf 1237127)) (node (lf 819750800901554310) (lf 15704457322) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101206673) (lf 7305793441184017317910) (lf 15101206673) (lf 15101206673)) (lf 3326235)) (node (node (lf 3288604689) (lf 1053965465221333032) (lf 3288604689) (lf 3288604689)) (node (lf 35737416572945) (lf 5682227753418909384712) (lf 35737416572945) (lf 35737416572945)) (node (lf 105785658228184424664121374) (lf 828753601907441700) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162443)) (node (node (lf 14563844233) (lf 983092) (lf 14563844233) (lf 14563844233)) (node (lf 35738356211759) (lf 936849886690279432) (lf 35738356211759) (lf 35738356211759)) (node (lf 7315742765) (lf 7305766433879904206896) (lf 7315742765) (lf 7315742765)) (lf 3539325)) (node (node (lf 35736342732817) (lf 8634031095177303195712) (lf 35736342732817) (lf 35736342732817)) (node (lf 14295801989) (lf 7231916387398939181068) (lf 14295801989) (lf 14295801989)) (node (lf 1007725) (lf 8191291228506517274698) (lf 1007725) (lf 1007725)) (lf 15033491552)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144000075715117084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 1053958868151468104) (lf 15100813457) (lf 15100813457)) (node (lf 1477224663142154308) (lf 8781343814799604269076) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 3227907)) (node (node (lf 80999653353768227677749252) (lf 94561490010152) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 119854821228630) (lf 1417261) (lf 1417261)) (node (lf 14564368595) (lf 828753601236353050) (lf 14564368595) (lf 14564368595)) (lf 3162411)) (node (node (lf 10134659219) (lf 981879282807144492) (lf 10134659219) (lf 10134659219)) (node (lf 1466531) (lf 7674521149379438624776) (lf 1466531) (lf 1466531)) (node (lf 15101321425) (lf 972891879727824932) (lf 15101321425) (lf 15101321425)) (lf 3490139)) (node (node (lf 14698143899) (lf 128650914381876) (lf 14698143899) (lf 14698143899)) (node (lf 17114325175) (lf 8781587002582412951560) (lf 17114325175) (lf 17114325175)) (node (lf 1958097) (lf 118760410644548) (lf 1958097) (lf 1958097)) (lf 85770967367708))) (node (node (node (lf 1089541) (lf 85769960456220) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 139646433280072) (lf 15235080355) (lf 15235080355)) (node (lf 5436465223) (lf 7305703368091958116372) (lf 5436465223) (lf 5436465223)) (lf 3326217)) (node (node (lf 385031) (lf 12885426216) (lf 385031) (lf 385031)) (node (lf 96768634470540) (lf 123153356210272) (lf 96768634470540) (lf 96768634470540)) (node (lf 52232909840411) (lf 7231871362397781671968) (lf 52232909840411) (lf 52232909840411)) (lf 3506485)) (node (node (lf 10182836931262867980292) (lf 954857687056285740) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015777091751) (lf 6272631650169745866760) (lf 105015777091751) (lf 105015777091751)) (node (lf 15772442819) (lf 8191210143922015158310) (lf 15772442819) (lf 15772442819)) (lf 3506539)) (node (node (lf 10805813389) (lf 954863183406465078) (lf 10805813389) (lf 10805813389)) (node (lf 106115624272048) (lf 7674512144379207122956) (lf 106115624272048) (lf 106115624272048)) (node (lf 2023603) (lf 972885284402790462) (lf 2023603) (lf 2023603)) (lf 11543085067))) (node (node (node (lf 11074117765) (lf 954848888547246108) (lf 11074117765) (lf 11074117765)) (node (lf 56628003282983) (lf 123159932829786) (lf 56628003282983) (lf 56628003282983)) (node (lf 14966972615) (lf 7305631311597431685142) (lf 14966972615) (lf 14966972615)) (lf 3277077)) (node (node (lf 1433759) (lf 1008922871206674472) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 891803993939427366) (lf 12819243183) (lf 12819243183)) (node (lf 1843413) (lf 7674728328156437577760) (lf 1843413) (lf 1843413)) (lf 3178821)) (node (node (lf 819742003734659206) (lf 12885426228) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526455) (lf 7305676339897124077576) (lf 12953526455) (lf 12953526455)) (node (lf 61030076801099) (lf 882806693443436586) (lf 61030076801099) (lf 61030076801099)) (lf 3449251)) (node (node (lf 12819112095) (lf 981890277923422272) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 7674566187574735667212) (lf 13624729795) (lf 13624729795)) (node (lf 7986798679) (lf 999917877686157380) (lf 7986798679) (lf 7986798679)) (lf 589835))) (node (node (node (lf 40134926016521) (lf 954848889755303964) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786647049) (lf 1008922871206690900) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107603027) (lf 7674737329858134196246) (lf 6107603027) (lf 6107603027)) (lf 3522845)) (node (node (lf 10805715085) (lf 139646433427496) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681310224) (lf 6493884492663606050824) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 140202833862815) (lf 828759099465662500) (lf 140202833862815) (lf 140202833862815)) (lf 3342667)) (node (node (lf 14564139169) (lf 1053958868151468084) (lf 14564139169) (lf 14564139169)) (node (lf 69823350956063) (lf 7231979435594699227144) (lf 69823350956063) (lf 69823350956063)) (node (lf 69826438324303) (lf 972885283463266352) (lf 69826438324303) (lf 69826438324303)) (lf 3441023)) (node (node (lf 10625612834976808796176) (lf 981890279936835648) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56629748359235) (lf 118759604977676) (lf 56629748359235) (lf 56629748359235)) (lf 14093884496544902529118) (lf 1106040))))) (node (node (node (node (node (lf 90117) (lf 139646433148939) (lf 90117) (lf 90117)) (node (lf 10625756967207516209168) (lf 1144019866925072448) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 98531217785703672605851654) (lf 972886380558991372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140204310388927)) (node (node (lf 9731907717) (lf 1053928081825906716) (lf 9731907717) (lf 9731907717)) (node (lf 10994466657705893576714) (lf 1008922871609426004) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698586323) (lf 999917874599149590) (lf 14698586323) (lf 14698586323)) (lf 3326241)) (node (node (lf 14026940553) (lf 1144008871808237612) (lf 14026940553) (lf 14026940553)) (node (lf 12953460909) (lf 972854494452875272) (lf 12953460909) (lf 12953460909)) (node (lf 1144037465621479582) (lf 936849888569327652) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3293521)) (node (node (lf 972878685320429704) (lf 8053768244) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11732696719070564040734) (lf 7674728314962298044424) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 13503584176538449985582) (lf 8191246178216592326704) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 9060024331))) (node (node (node (lf 1597573) (lf 8043555121041219354652) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 6845808712) (lf 2617548835) (lf 2617548835)) (node (lf 12175328513094792527882) (lf 7305631310497920057364) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3326211)) (node (node (lf 95118293082253) (lf 426024) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416805) (lf 139646433280086) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311307415701) (lf 7674728324857902694426) (lf 119311307415701) (lf 119311307415701)) (lf 3391789)) (node (node (lf 12013723795) (lf 11543429164) (lf 12013723795) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 7305604282303086018568) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272273) (lf 972874287675736102) (lf 15101272273) (lf 15101272273)) (lf 3408225)) (node (node (lf 18143888236557) (lf 12214403126) (lf 18143888236557) (lf 18143888236557)) (node (lf 9371810785588483047582) (lf 5682263784414951669772) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1007735) (lf 118760544862278) (lf 1007735) (lf 1007735)) (lf 327687))) (node (node (node (lf 1409392645) (lf 8633895967397272535068) (lf 1409392645) (lf 1409392645)) (node (lf 29139809902627) (lf 123159530176596) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449731147) (lf 999900282278887444) (lf 7449731147) (lf 7449731147)) (lf 3293453)) (node (node (lf 1187979) (lf 589864) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 1144042956669141094) (lf 3288719399) (lf 3288719399)) (node (lf 14967070923) (lf 972870988738150432) (lf 14967070923) (lf 14967070923)) (lf 3162431)) (node (node (lf 14295474325) (lf 1144008871808516140) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669463) (lf 7453223270889304653832) (lf 135802102669463) (lf 135802102669463)) (node (lf 15168209060) (lf 7453376409769309945894) (lf 15168209060) (lf 15168209060)) (lf 3309935)) (node (node (lf 2214846487) (lf 1008906378532274230) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 6125012663782550487052) (lf 1597507) (lf 1597507)) (node (lf 991349) (lf 8781541996272953114686) (lf 991349) (lf 991349)) (lf 123154362794036))) (node (node (node (lf 7231862348606289805445) (lf 1144000075715379228) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952419553286) (lf 15033221216) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 53331750412361) (lf 972868789043773462) (lf 53331750412361) (lf 53331750412361)) (lf 3293463)) (node (node (lf 1140957193) (lf 119852807929896) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 118760007491646) (lf 12819226791) (lf 12819226791)) (node (lf 53332690034775) (lf 7674737335355692335136) (lf 53332690034775) (lf 53332690034775)) (lf 3211591)) (node (node (lf 14563942551) (lf 139646433034292) (lf 14563942551) (lf 14563942551)) (node (lf 12013887643) (lf 7453277314084833198088) (lf 12013887643) (lf 12013887643)) (node (lf 109412288176132714901618730) (lf 7453376411968333201450) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3219847)) (node (node (lf 12819095703) (lf 123158187999296) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 7231871351402665394188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 206716307161204) (lf 8781560015069509140550) (lf 206716307161204) (lf 206716307161204)) (lf 9060679752)))) (node (node (node (node (lf 548871) (lf 9329115238) (lf 548871) (lf 548871)) (node (lf 15100813471) (lf 15033172040) (lf 15100813471) (lf 15100813471)) (node (lf 113263053914246) (lf 6051225691885624573972) (lf 113263053914246) (lf 113263053914246)) (lf 140204243271870)) (node (node (lf 352267) (lf 981870488727535644) (lf 352267) (lf 352267)) (node (lf 129204361732267) (lf 1053958868151615572) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698569875) (lf 828750302701420570) (lf 14698569875) (lf 14698569875)) (lf 3162407)) (node (node (lf 7674638256168252833928) (lf 864785691287486508) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1466419) (lf 7231790284410349322248) (lf 1466419) (lf 1466419)) (node (lf 1843297) (lf 7674728330355460833316) (lf 1843297) (lf 1843297)) (lf 3490133)) (node (node (lf 85232590831888008332066826) (lf 1053962166686400564) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114341567) (lf 7453376393276635529224) (lf 17114341567) (lf 17114341567)) (node (lf 16040943823) (lf 8781650074967428808752) (lf 16040943823) (lf 16040943823)) (lf 123154362793995))) (node (node (node (lf 1204363) (lf 9371720694350722990108) (lf 1204363) (lf 1204363)) (node (lf 6644097059) (lf 1053962166686400584) (lf 6644097059) (lf 6644097059)) (node (lf 981897982089117834) (lf 7305649324896429572116) (lf 981897982089117834) (lf 981897982089117834)) (lf 3547567)) (node (node (lf 774698310208405636) (lf 8053489704) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11068532859376786292772) (lf 8634085152666482901082) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 65426780905495) (lf 999917874867585050) (lf 65426780905495) (lf 65426780905495)) (lf 3244337)) (node (node (lf 7748434236364146507923) (lf 128654404042796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 6125039683181291503624) (lf 34638307581975) (lf 34638307581975)) (node (lf 1013431976446263456) (lf 909828290939273254) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3539297)) (node (node (lf 1279039888305635340) (lf 12214517814) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926223028256) (lf 6272559594774731063308) (lf 175926223028256) (lf 175926223028256)) (node (lf 1007699) (lf 118760813297738) (lf 1007699) (lf 1007699)) (lf 123154362794024))) (node (node (node (lf 4630683653) (lf 864776896133988380) (lf 4630683653) (lf 4630683653)) (node (lf 10773132748219717271556) (lf 139652204838996) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14027448523) (lf 8191237155624174780436) (lf 14027448523) (lf 14027448523)) (lf 3244303)) (node (node (lf 1695889) (lf 704552) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 118756383612936) (lf 4228243499) (lf 4228243499)) (node (lf 122610245066907) (lf 7674638256163890004000) (lf 122610245066907) (lf 122610245066907)) (lf 3350935)) (node (node (lf 47832447049751) (lf 1008900882584829996) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 7231871349203642138632) (lf 135801968320663) (lf 135801968320663)) (node (lf 13208400242012121219110) (lf 8781541983078813581350) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391859)) (node (node (lf 4228112411) (lf 9371927874227233570870) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 7674539165976971395084) (lf 5033746499) (lf 5033746499)) (node (lf 8523817079) (lf 972886384317087812) (lf 8523817079) (lf 8523817079)) (lf 100064618659894))) (node (node (node (lf 319495) (lf 123155772080156) (lf 319495) (lf 319495)) (node (lf 95668720124038) (lf 15704342630) (lf 95668720124038) (lf 95668720124038)) (node (lf 1513262256791076880) (lf 891813891356016662) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3244315)) (node (node (lf 2214731785) (lf 1053962166686400552) (lf 2214731785) (lf 2214731785)) (node (lf 26941189365801) (lf 118761215451216) (lf 26941189365801) (lf 26941189365801)) (node (lf 69825498701855) (lf 972891879459389472) (lf 69825498701855) (lf 69825498701855)) (lf 3342663)) (node (node (lf 12416458901) (lf 15033172020) (lf 12416458901) (lf 12416458901)) (node (lf 11946770586) (lf 882806691161735176) (lf 11946770586) (lf 11946770586)) (node (lf 130857656139946) (lf 882806693846089776) (lf 130857656139946) (lf 130857656139946)) (lf 3441021)) (node (node (lf 1318945) (lf 139650862661696) (lf 1318945) (lf 1318945)) (node (lf 1459205866317692932) (lf 7453250294686092181516) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1040507) (lf 999917877820375110) (lf 1040507) (lf 1040507)) (lf 14227767307)))) (node (node (node (node (lf 286739) (lf 85767678656540) (lf 286739) (lf 286739)) (node (lf 15100813469) (lf 17046683720) (lf 15100813469) (lf 15100813469)) (node (lf 40136939708425) (lf 7305604288900155785236) (lf 40136939708425) (lf 40136939708425)) (lf 3162371)) (node (node (lf 1400971) (lf 1053928082765594652) (lf 1400971) (lf 1400971)) (node (lf 15772016811) (lf 1144030862041350228) (lf 15772016811) (lf 15772016811)) (node (lf 1531287650685304900) (lf 972865490777276442) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3309863)) (node (node (lf 3422724115) (lf 864785694508711980) (lf 3422724115) (lf 3422724115)) (node (lf 1499315) (lf 8191020976244990836744) (lf 1499315) (lf 1499315)) (node (lf 1585320401457250336) (lf 8191246171619522560036) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359067)) (node (node (lf 120407060603027) (lf 1053965465221333044) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200686117023) (lf 8781541966586139164680) (lf 140200686117023) (lf 140200686117023)) (node (lf 140203773485263) (lf 118760007991358) (lf 140203773485263) (lf 140203773485263)) (lf 10469212167))) (node (node (node (lf 1597587) (lf 10469408796) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 123153356161096) (lf 15235063971) (lf 15235063971)) (node (lf 8634058124478159274122) (lf 7305658332095684329492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3227913)) (node (node (lf 253969) (lf 1008906378532012072) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 1053962167626055770) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101272277) (lf 972867690203217952) (lf 15101272277) (lf 15101272277)) (lf 3391797)) (node (node (lf 29139004465157) (lf 8265096202707324796972) (lf 29139004465157) (lf 29139004465157)) (node (lf 11437512780695877238806) (lf 7305631303900850290696) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1925347) (lf 1071957877524906022) (lf 1925347) (lf 1925347)) (lf 3391851)) (node (node (lf 10805813403) (lf 128655075131446) (lf 10805813403) (lf 10805813403)) (node (lf 106115691389089) (lf 7231790286609372577804) (lf 106115691389089) (lf 106115691389089)) (node (lf 111830139851395718072385586) (lf 130856380727406) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 8053391371))) (node (node (node (lf 11074084997) (lf 864776898415689756) (lf 11074084997) (lf 11074084997)) (node (lf 30239321546787) (lf 15704342614) (lf 30239321546787) (lf 30239321546787)) (node (lf 13893198023) (lf 972891878654083092) (lf 13893198023) (lf 13893198023)) (lf 3178773)) (node (node (lf 1302663) (lf 15704342568) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 101166210785318) (lf 7449600047) (lf 7449600047)) (node (lf 1843419) (lf 7231979448788838760480) (lf 1843419) (lf 1843419)) (lf 3506497)) (node (node (lf 84023517546408279781031942) (lf 1053942375476805684) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 6494019600652427411464) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 61030211084387) (lf 8781650069469870669862) (lf 61030211084387) (lf 61030211084387)) (lf 3375481)) (node (node (lf 6375858207) (lf 1053942376416755766) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 828750301761896460) (lf 13624713411) (lf 13624713411)) (node (lf 8523800679) (lf 972891881875308612) (lf 8523800679) (lf 8523800679)) (lf 12885426187))) (node (node (node (lf 1368199) (lf 139648446742556) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 139653681234026) (lf 26940786663461) (lf 26940786663461)) (node (lf 123159329751184) (lf 7674728322658879438870) (lf 123159329751184) (lf 123159329751184)) (lf 3391773)) (node (node (lf 5436088337) (lf 123153356161064) (lf 5436088337) (lf 5436088337)) (node (lf 91880723694654925561987088) (lf 5903588682303826657288) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 105785658228184424395685918) (lf 7305658340891777351716) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195211)) (node (node (lf 14564139157) (lf 17046683700) (lf 14564139157) (lf 14564139157)) (node (lf 35738356211743) (lf 118759604944904) (lf 35738356211743) (lf 35738356211743)) (node (lf 1957999) (lf 972881984928333872) (lf 1957999) (lf 1957999)) (lf 3359103)) (node (node (lf 53328528777233) (lf 9371900858127027437632) (lf 53328528777233) (lf 53328528777233)) (node (lf 116561454579844) (lf 972874285930905612) (lf 116561454579844) (lf 116561454579844)) (node (lf 208915397509228) (lf 999917878491463760) (lf 208915397509228) (lf 208915397509228)) (lf 1106022)))) (node (node (node (node (lf 1106053) (lf 6715389547731715719196) (lf 1106053) (lf 1106053)) (node (lf 15101075617) (lf 116556286296136) (lf 15101075617) (lf 15101075617)) (node (lf 1477220814650114056) (lf 6051252713483388846100) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3260675)) (node (node (lf 9887580933094851559428) (lf 94562832187432) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941055131685) (lf 123152148201558) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 891813891624452122) (lf 119311307530437) (lf 119311307530437)) (lf 3195179)) (node (node (lf 10403094675) (lf 1008900880974020652) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 972859992011096072) (lf 1466515) (lf 1466515)) (node (lf 15101321377) (lf 828755801064947750) (lf 15101321377) (lf 15101321377)) (lf 3277151)) (node (node (lf 14698111123) (lf 1144042956669141044) (lf 14698111123) (lf 14698111123)) (node (lf 17114325167) (lf 999917873659625480) (lf 17114325167) (lf 17114325167)) (node (lf 1958065) (lf 999906881764573252) (lf 1958065) (lf 1958065)) (lf 85767678558219))) (node (node (node (lf 872488965) (lf 1144000075715215388) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 128650914381896) (lf 12013887651) (lf 12013887651)) (node (lf 6376005711) (lf 972874286467776532) (lf 6376005711) (lf 6376005711)) (lf 3178765)) (node (node (lf 385055) (lf 981890277923356712) (lf 385055) (lf 385055)) (node (lf 95119165653132) (lf 1144037459110969440) (lf 95119165653132) (lf 95119165653132)) (node (lf 12765696389844703002698) (lf 7305658338692754096160) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3522869)) (node (node (lf 10182981046450943836164) (lf 9371900847131911159852) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015777091735) (lf 6493992579054663139336) (lf 105015777091735) (lf 105015777091735)) (node (lf 15772442787) (lf 7305793449980110340134) (lf 15772442787) (lf 15772442787)) (lf 3539307)) (node (node (lf 10537312397) (lf 8634031089679745056822) (lf 10537312397) (lf 10537312397)) (node (lf 106115624272032) (lf 972858892767887372) (lf 106115624272032) (lf 106115624272032)) (node (lf 1859795) (lf 7453376422963449479230) (lf 1859795) (lf 1859795)) (lf 11543863340))) (node (node (node (lf 13221601413) (lf 981870486714122268) (lf 13221601413) (lf 13221601413)) (node (lf 56628540153895) (lf 14630568026) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714439) (lf 8191075027137100775446) (lf 16040714439) (lf 16040714439)) (lf 3162391)) (node (node (lf 1695903) (lf 116555078336552) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 936839990213214246) (lf 16040468655) (lf 16040468655)) (node (lf 1843357) (lf 972885282389524512) (lf 1843357) (lf 1843357)) (lf 3195205)) (node (node (lf 12416376981) (lf 1053947873035026484) (lf 12416376981) (lf 12416376981)) (node (lf 12886417590) (lf 7674611221371986198536) (lf 12886417590) (lf 12886417590)) (node (lf 61030076801067) (lf 891813892698193962) (lf 61030076801067) (lf 61030076801067)) (lf 3473785)) (node (node (lf 14966595743) (lf 105561169920064) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 972865489837752332) (lf 14161600707) (lf 14161600707)) (node (lf 7986798647) (lf 1071975471724216388) (lf 7986798647) (lf 7986798647)) (lf 116557561364552))) (node (node (node (lf 9740061023700435124228) (lf 8634031075386093895708) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1333091880732508196) (lf 1053958868151484500) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5704933443) (lf 972886381230080022) (lf 5704933443) (lf 5704933443)) (lf 3178785)) (node (node (lf 11879456909) (lf 819749693805723692) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 828739306377019400) (lf 106114751783085) (lf 106114751783085)) (node (lf 140202699612367) (lf 7305703376888051138596) (lf 140202699612367) (lf 140202699612367)) (lf 3178833)) (node (node (lf 14564139145) (lf 116556286296116) (lf 14564139145) (lf 14564139145)) (node (lf 69823216672799) (lf 7305766411889671651336) (lf 69823216672799) (lf 69823216672799)) (node (lf 69826438324271) (lf 8191237171017337569328) (lf 69826438324271) (lf 69826438324271)) (lf 3473791)) (node (node (lf 10625756950164884652048) (lf 1008911876493148224) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 47834058006599) (lf 7305793435686459179020) (lf 47834058006599) (lf 47834058006599)) (lf 14093884496544902529086) (lf 983051))))) (node (node (node (node (node (lf 155653) (lf 123154362843232) (lf 155653) (lf 155653)) (node (lf 10805829789) (lf 14227767368) (lf 10805829789) (lf 10805829789)) (node (lf 98531217821735768226848774) (lf 8191246158425383026700) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 140204310257855)) (node (node (lf 79174032212100) (lf 85769960734748) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 8634085149367948017748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 8781650060673777647638) (lf 14295916739) (lf 14295916739)) (lf 3178789)) (node (node (lf 11879587985) (lf 819749695013699628) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 5682263782215928414216) (lf 11879686289) (lf 11879686289)) (node (lf 9371954918371161129118) (lf 118759605174308) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3342673)) (node (node (lf 972878685320413320) (lf 139646433148980) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953575607) (lf 972885280778911752) (lf 12953575607) (lf 12953575607)) (node (lf 13503584176538181550126) (lf 8781541988576371720240) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 100064618266635))) (node (node (node (lf 1204359) (lf 774704904660156444) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 139646433149000) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 7674566191972782178324) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3350935)) (node (node (lf 95118293049477) (lf 5771788328) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926672416781) (lf 1144042956669141078) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295802005) (lf 7453376403172240179226) (lf 14295802005) (lf 14295802005)) (lf 3457325)) (node (node (lf 14161207443) (lf 119858310889516) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461588500) (lf 7674539163777948139528) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101272225) (lf 855785095410728998) (lf 15101272225) (lf 15101272225)) (lf 3440993)) (node (node (lf 15944730714125) (lf 981884780365283382) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 5903624713299868942348) (lf 1581121) (lf 1581121)) (node (lf 974947) (lf 999907981276201030) (lf 974947) (lf 974947)) (lf 1105960))) (node (node (node (lf 2483134469) (lf 819740902141902876) (lf 2483134469) (lf 2483134469)) (node (lf 29140078370853) (lf 14227914836) (lf 29140078370853) (lf 29140078370853)) (node (lf 6375989319) (lf 7305793440084505690132) (lf 6375989319) (lf 6375989319)) (lf 3326221)) (node (node (lf 1187975) (lf 119852807815208) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 139646433427558) (lf 4228259887) (lf 4228259887)) (node (lf 14967070875) (lf 828759099197227040) (lf 14967070875) (lf 14967070875)) (lf 3244351)) (node (node (lf 14295408773) (lf 8265123224305089069100) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841239) (lf 7674584199774221926408) (lf 105015642841239) (lf 105015642841239)) (node (lf 61029808365639) (lf 7674737338654227218470) (lf 61029808365639) (lf 61029808365639)) (lf 3342703)) (node (node (lf 4228128799) (lf 100063611895862) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 828747003226963980) (lf 4765294659) (lf 4765294659)) (node (lf 958549) (lf 999917877283504190) (lf 958549) (lf 958549)) (lf 12214255623))) (node (node (node (lf 1105927) (lf 116558702215196) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 128657893703776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750363153) (lf 7305703369191469744150) (lf 53331750363153) (lf 53331750363153)) (lf 3326231)) (node (node (lf 2214731789) (lf 123151745466408) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 936856482484977732) (lf 16040452263) (lf 16040452263)) (node (lf 53332690034767) (lf 972886381901168672) (lf 53332690034767) (lf 53332690034767)) (lf 3227975)) (node (node (lf 12416376969) (lf 14227767348) (lf 12416376969) (lf 12416376969)) (node (lf 12752142506) (lf 7674638242969750470664) (lf 12752142506) (lf 12752142506)) (node (lf 131407411962027) (lf 7674737340853250474026) (lf 131407411962027) (lf 131407411962027)) (lf 3375485)) (node (node (lf 14966579351) (lf 12885737536) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 7305658327697637818380) (lf 1613893) (lf 1613893)) (node (lf 206716307161204) (lf 972891882009526342) (lf 206716307161204) (lf 206716307161204)) (lf 9329115208)))) (node (node (node (node (lf 155659) (lf 774704900767809564) (lf 155659) (lf 155659)) (node (lf 123708011454623) (lf 835656) (lf 123708011454623) (lf 123708011454623)) (node (lf 13356253318) (lf 6125012668180596998164) (lf 13356253318) (lf 13356253318)) (lf 140204243140798)) (node (node (lf 614411) (lf 1008892086491807772) (lf 614411) (lf 614411)) (node (lf 11611234467) (lf 116556286443604) (lf 11611234467) (lf 11611234467)) (node (lf 981901281160872082) (lf 7231844337501482516506) (lf 981901281160872082) (lf 981901281160872082)) (lf 3211559)) (node (node (lf 1204243) (lf 105564659515436) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 7305577260705321746440) (lf 3691421747) (lf 3691421747)) (node (lf 53332689952801) (lf 7453376408669798318116) (lf 53332689952801) (lf 53332689952801)) (lf 3539285)) (node (node (lf 10404368998033136959498) (lf 119854821228596) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691372703) (lf 7674737322161552801800) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040943791) (lf 882809992917844030) (lf 16040943791) (lf 16040943791)) (lf 9060532235))) (node (node (node (lf 1335435) (lf 819740897712701468) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 119854821228616) (lf 11208532131) (lf 11208532131)) (node (lf 1053955576127045770) (lf 7674584206371291693076) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3383707)) (node (node (lf 774704907479523466) (lf 139646432870440) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318390292645) (lf 1008926171352268890) (lf 97318390292645) (lf 97318390292645)) (node (lf 12618104422856248672326) (lf 6125057710773940551712) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3260721)) (node (node (lf 1220629) (lf 11543707692) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 6493974564656153624584) (lf 65424633159703) (lf 65424633159703)) (node (lf 1859683) (lf 936849888703545382) (lf 1859683) (lf 1859683)) (lf 3359079)) (node (node (lf 1279038238836817932) (lf 119858981978166) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047604256) (lf 6493920523659648335884) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1007667) (lf 118761215950928) (lf 1007667) (lf 1007667)) (lf 9328967720))) (node (node (node (lf 4630814725) (lf 8043645193033766928412) (lf 4630814725) (lf 4630814725)) (node (lf 11611185315) (lf 14630469718) (lf 11611185315) (lf 11611185315)) (node (lf 14027448519) (lf 7674737328758622568468) (lf 14027448519) (lf 14027448519)) (lf 3260687)) (node (node (lf 1302667) (lf 14630469672) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 747685507328426016) (lf 7449468971) (lf 7449468971)) (node (lf 122610245001371) (lf 972874287273082912) (lf 122610245001371) (lf 122610245001371)) (lf 3375425)) (node (node (lf 10256632915856606773254) (lf 9371954890327439704108) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 7305658325498614562824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13208400238163494748198) (lf 972891879862042662) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424627)) (node (node (lf 6375596059) (lf 1008906380142968886) (lf 6375596059) (lf 6375596059)) (node (lf 5570617411) (lf 972862191302819852) (lf 5570617411) (lf 5570617411)) (node (lf 8121147495) (lf 8191246189211708604484) (lf 8121147495) (lf 8121147495)) (lf 100064887242806))) (node (node (node (lf 581639) (lf 10469818396) (lf 581639) (lf 581639)) (node (lf 100066766635142) (lf 983142) (lf 100066766635142) (lf 100066766635142)) (node (lf 12396644407632502259728) (lf 118759605059606) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3277083)) (node (node (lf 3288473609) (lf 119854821228584) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622121) (lf 130856380227694) (lf 35737416622121) (lf 35737416622121)) (node (lf 69825364451415) (lf 999917875270238240) (lf 69825364451415) (lf 69825364451415)) (lf 3408201)) (node (node (lf 14563942549) (lf 835636) (lf 14563942549) (lf 14563942549)) (node (lf 104465551409306) (lf 891813890416492552) (lf 104465551409306) (lf 104465551409306)) (node (lf 130857655943338) (lf 891813893100847152) (lf 130857655943338) (lf 130857655943338)) (lf 3473789)) (node (node (lf 35736342749213) (lf 8043735284817523802176) (lf 35736342749213) (lf 35736342749213)) (node (lf 1459212463387459588) (lf 972870987395973132) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1007723) (lf 1071975471858434118) (lf 1007723) (lf 1007723)) (lf 704523)))) (node (node (node (node (lf 548883) (lf 1053928081825529884) (lf 548883) (lf 548883)) (node (lf 106113677893777) (lf 981901273039798344) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120453641) (lf 7674539170375017906196) (lf 44535120453641) (lf 44535120453641)) (lf 3187075)) (node (node (lf 1663115) (lf 9371999917527620468764) (lf 1663115) (lf 1663115)) (node (lf 15771984035) (lf 119853613269078) (lf 15771984035) (lf 15771984035)) (node (lf 1531287650685304852) (lf 8191075029336124031002) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3326247)) (node (node (lf 5570207763) (lf 11543314476) (lf 5570207763) (lf 5570207763)) (node (lf 12282388643) (lf 7231799291609604079624) (lf 12282388643) (lf 12282388643)) (node (lf 193520556703776) (lf 8781541981979301953572) (lf 193520556703776) (lf 193520556703776)) (lf 3391835)) (node (node (lf 14698127515) (lf 8053899316) (lf 14698127515) (lf 14698127515)) (node (lf 12819292335) (lf 972891877848776712) (lf 12819292335) (lf 12819292335)) (node (lf 140203773485231) (lf 891820490707484740) (lf 140203773485231) (lf 140203773485231)) (lf 10469212171))) (node (node (node (lf 1597603) (lf 85767678754844) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 1144037459110920264) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 7674593213570546450452) (lf 1695823) (lf 1695823)) (lf 3260681)) (node (node (lf 647185) (lf 100062403674152) (lf 647185) (lf 647185)) (node (lf 792728653582860428) (lf 9371999951612480929882) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15034163412) (lf 6494001599448057430048) (lf 15034163412) (lf 15034163412)) (lf 3424565)) (node (node (lf 46732801187861) (lf 954857685848326188) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091763) (lf 7674566185375712411656) (lf 105015777091763) (lf 105015777091763)) (node (lf 1859779) (lf 7305766428382346068006) (lf 1859779) (lf 1859779)) (lf 3441003)) (node (node (lf 10537361557) (lf 12214796342) (lf 10537361557) (lf 10537361557)) (node (lf 106115691323553) (lf 7305577262904345001996) (lf 106115691323553) (lf 106115691323553)) (node (lf 2023651) (lf 7305793463174249873470) (lf 2023651) (lf 2023651)) (lf 9329115176))) (node (node (node (lf 13221568645) (lf 9371810766343270563868) (lf 13221568645) (lf 13221568645)) (node (lf 56627600613411) (lf 983126) (lf 56627600613411) (lf 56627600613411)) (node (lf 14966972619) (lf 999917874464931860) (lf 14966972619) (lf 14966972619)) (lf 3195157)) (node (node (lf 1433735) (lf 983080) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 101166210834470) (lf 11879702699) (lf 11879702699)) (node (lf 1794261) (lf 7305766425083811184672) (lf 1794261) (lf 1794261)) (lf 3522881)) (node (node (lf 12282159251) (lf 100063611633716) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 828755799051681800) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 61030211084363) (lf 7305703380186586021930) (lf 61030211084363) (lf 61030211084363)) (lf 3408249)) (node (node (lf 10805829787) (lf 1144014369366933558) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 7231844329804901122060) (lf 14161584323) (lf 14161584323)) (node (lf 8523800663) (lf 8191291225207982391364) (lf 8523800663) (lf 8523800663)) (lf 589831))) (node (node (node (lf 1630343) (lf 954848888681562140) (lf 1630343) (lf 1630343)) (node (lf 22542605918217) (lf 17046683768) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 972885281718435862) (lf 1728595) (lf 1728595)) (lf 3440925)) (node (node (lf 5436219409) (lf 8053899304) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 6051162634893771505672) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 140202833862875) (lf 972868789983297572) (lf 140202833862875) (lf 140202833862875)) (lf 3244363)) (node (node (lf 12416458889) (lf 1008922871206674484) (lf 12416458889) (lf 12416458889)) (node (lf 69823350956087) (lf 999900281473581064) (lf 69823350956087) (lf 69823350956087)) (node (lf 69826438324327) (lf 7305793455477668479024) (lf 69826438324327) (lf 69826438324327)) (lf 3383707)) (node (node (lf 53330676293661) (lf 981890277923536960) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630279) (lf 882806691430170636) (lf 1630279) (lf 1630279)) (lf 2089087) (lf 835595)))) (node (node (node (node (lf 1138821) (lf 774704902646890524) (lf 1138821) (lf 1138821)) (node (lf 123708011454609) (lf 1144030862041055304) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663051) (lf 6125039689778361270292) (lf 1663051) (lf 1663051)) (lf 3285391)) (node (node (lf 9887652990688889487364) (lf 11543085096) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131661) (lf 1053965465221333078) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916741) (lf 118759605092378) (lf 14295916741) (lf 14295916741)) (lf 3244331)) (node (node (lf 12013707411) (lf 94564845682732) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 8191029983444245594120) (lf 29140480991253) (lf 29140480991253)) (node (lf 123710025179345) (lf 7305676356389798494246) (lf 123710025179345) (lf 123710025179345)) (lf 3318163)) (node (node (lf 8043492070650799079562) (lf 139646433427508) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325151) (lf 1071975467697684488) (lf 17114325151) (lf 17114325151)) (node (lf 16040730801) (lf 1071964475802632260) (lf 16040730801) (lf 16040730801)) (lf 1008892087498440732))) (node (node (node (lf 1409359877) (lf 7084369465202851627036) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 139646433427528) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 891813891221798932) (lf 7449747535) (lf 7449747535)) (lf 3195149)) (node (node (lf 647199) (lf 1008911876090232872) (lf 647199) (lf 647199)) (node (lf 96768634421388) (lf 1053965466160939104) (lf 96768634421388) (lf 96768634421388)) (node (lf 12765696389844703002650) (lf 7674593220167616217120) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3359031)) (node (node (lf 10537312403) (lf 981879282807259180) (lf 10537312403) (lf 10537312403)) (node (lf 135802505339063) (lf 828752500516749320) (lf 135802505339063) (lf 135802505339063)) (node (lf 1859781) (lf 7674728331454972461094) (lf 1859781) (lf 1859781)) (lf 3162479)) (node (node (lf 720662262378037388) (lf 954863184614424630) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115624206496) (lf 8191020978444014092300) (lf 106115624206496) (lf 106115624206496)) (node (lf 1859763) (lf 7674737351848366751806) (lf 1859763) (lf 1859763)) (lf 94567329103916))) (node (node (node (lf 11074183301) (lf 85768752660508) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 128657491050586) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040845519) (lf 972867689532129302) (lf 16040845519) (lf 16040845519)) (lf 3211543)) (node (node (lf 1695919) (lf 1053958868151468072) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 118758396878886) (lf 11745452199) (lf 11745452199)) (node (lf 1745053) (lf 8191237162221244547104) (lf 1745053) (lf 1745053)) (lf 3227973)) (node (node (lf 14563860629) (lf 589876) (lf 14563860629) (lf 14563860629)) (node (lf 12819259563) (lf 828759097586614280) (lf 12819259563) (lf 12819259563)) (node (lf 61030076604459) (lf 936849888971980842) (lf 61030076604459) (lf 61030076604459)) (lf 3506553)) (node (node (lf 10671579287) (lf 116561118134336) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 6493992581253686394892) (lf 15235342531) (lf 15235342531)) (node (lf 7986667575) (lf 7674755370644922777670) (lf 7986667575) (lf 7986667575)) (lf 119852807815175))) (node (node (node (lf 9740205138888510980100) (lf 954848890963263516) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1333091880732508168) (lf 116556286312532) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 6107619411) (lf 8191246163922941165590) (lf 6107619411) (lf 6107619411)) (lf 3211553)) (node (node (lf 14026940557) (lf 11543150636) (lf 14026940557) (lf 14026940557)) (node (lf 11879702701) (lf 7231754255613330292744) (lf 11879702701) (lf 11879702701)) (node (lf 140202699612319) (lf 7453277329477995986980) (lf 140202699612319) (lf 140202699612319)) (lf 3211601)) (node (node (lf 828750302433935496) (lf 1144030862041055284) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11732417495893667069982) (lf 7674701293364533772296) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 69826438291535) (lf 7453376415266868084784) (lf 69826438291535) (lf 69826438291535)) (lf 3506559)) (node (node (lf 10625756967207516225564) (lf 8634085138372831739968) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 56630687899719) (lf 7674728317161321299980) (lf 56630687899719) (lf 56630687899719)) (lf 14093884496544902398014) (lf 1138808))))) (node (node (node (node (node (lf 286725) (lf 123154362990688) (lf 286725) (lf 286725)) (node (lf 106113677910173) (lf 704584) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217821735768159698950) (lf 972891878117212172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 140203773386943)) (node (node (lf 106507) (lf 1144000075715493916) (lf 106507) (lf 106507)) (node (lf 10994736874783047434250) (lf 1008922872817385556) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14295916691) (lf 6051252716781923729434) (lf 14295916691) (lf 14295916691)) (lf 3195173)) (node (node (lf 14027071633) (lf 100067101294636) (lf 14027071633) (lf 14027071633)) (node (lf 12953460881) (lf 5903624711100845686792) (lf 12953460881) (lf 12953460881)) (node (lf 1144037465621381278) (lf 1071957877390688292) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3391829)) (node (node (lf 1269787) (lf 1008926169741606964) (lf 1269787) (lf 1269787)) (node (lf 12953575599) (lf 8191237149027105013768) (lf 12953575599) (lf 12953575599)) (node (lf 110621361574202983892762670) (lf 972891880533131312) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 105562176487435))) (node (node (node (lf 1335431) (lf 8633850931400998748188) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 1008926169741606984) (lf 2886000675) (lf 2886000675)) (node (lf 129207314800843) (lf 972865490374623252) (lf 129207314800843) (lf 129207314800843)) (lf 3449251)) (node (node (lf 6346382602072256233604) (lf 6845530152) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403915789) (lf 139646433427542) (lf 59926403915789) (lf 59926403915789)) (node (lf 972894631594852500) (lf 7674737332057157451802) (lf 972894631594852500) (lf 972894631594852500)) (lf 3178801)) (node (node (lf 12013756563) (lf 123156845821996) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 972862191034384392) (lf 1499191) (lf 1499191)) (node (lf 15101206689) (lf 882806693175001126) (lf 15101206689) (lf 15101206689)) (lf 3490145)) (node (node (lf 18143888187405) (lf 100063611781174) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 6051198665889813790732) (lf 35738356162593) (lf 35738356162593)) (node (lf 974931) (lf 1071965575314260038) (lf 974931) (lf 974931)) (lf 327691))) (node (node (node (lf 4630618117) (lf 864776895194464284) (lf 4630618117) (lf 4630618117)) (node (lf 29139809902597) (lf 128657088397396) (lf 29139809902597) (lf 29139809902597)) (node (lf 7449731143) (lf 7674728321559367811092) (lf 7449731143) (lf 7449731143)) (lf 3162383)) (node (node (lf 1302673) (lf 8053653544) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 891787500862357512) (lf 7449485359) (lf 7449485359)) (node (lf 14698569931) (lf 7231916398394055458848) (lf 14698569931) (lf 14698569931)) (lf 3277119)) (node (node (lf 954848892909928580) (lf 9371927868729675431980) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642742935) (lf 972867688592605192) (lf 105015642742935) (lf 105015642742935)) (node (lf 61029808136231) (lf 972886382303821862) (lf 61029808136231) (lf 61029808136231)) (lf 3482023)) (node (node (lf 6375612447) (lf 1144014369366655030) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 7231817308207136849932) (lf 5033730115) (lf 5033730115)) (node (lf 958517) (lf 8781650082664010203198) (lf 958517) (lf 958517)) (lf 12214255627))) (node (node (node (lf 73735) (lf 10469687324) (lf 73735) (lf 73735)) (node (lf 100617059360931) (lf 15033368672) (lf 100617059360931) (lf 100617059360931)) (node (lf 12396644407632502259728) (lf 972874286601994262) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3162395)) (node (node (lf 3288473613) (lf 8053768232) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 936856482887630916) (lf 16040583343) (lf 16040583343)) (node (lf 69825498701915) (lf 8191246169420499304480) (lf 69825498701915) (lf 69825498701915)) (lf 3260743)) (node (node (lf 14563860617) (lf 704564) (lf 14563860617) (lf 14563860617)) (node (lf 12752142490) (lf 972874285662470152) (lf 12752142490) (lf 12752142490)) (node (lf 131407411765419) (lf 8781541985277836836906) (lf 131407411765419) (lf 131407411765419)) (lf 3391869)) (node (node (lf 14966841503) (lf 128655746220096) (lf 14966841503) (lf 14966841503)) (node (lf 46734143692867) (lf 972868788372684812) (lf 46734143692867) (lf 46734143692867)) (node (lf 206716307161204) (lf 8191291226307494019142) (lf 206716307161204) (lf 206716307161204)) (lf 139647037456456)))) (node (node (node (node (lf 286731) (lf 819740897712603164) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 15704342600) (lf 10805813393) (lf 10805813393)) (node (lf 13826056326) (lf 828747003763834900) (lf 13826056326) (lf 13826056326)) (lf 140203706269886)) (node (node (lf 1155211) (lf 85769960865820) (lf 1155211) (lf 1155211)) (node (lf 15772000427) (lf 1053958869091172436) (lf 15772000427) (lf 15772000427)) (node (lf 1744981) (lf 7305631313796454940698) (lf 1744981) (lf 1744981)) (lf 3227943)) (node (node (lf 1543675923) (lf 8043645201829859950636) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 7674512142180183867400) (lf 3557187619) (lf 3557187619)) (node (lf 193520556818512) (lf 7674737337554715590692) (lf 193520556818512) (lf 193520556818512)) (lf 3359063)) (node (node (lf 10671595675) (lf 1144034160575987764) (lf 10671595675) (lf 10671595675)) (node (lf 140200686117047) (lf 972886380290555912) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114718415) (lf 891817192172601406) (lf 17114718415) (lf 17114718415)) (lf 774704900767711243))) (node (node (node (lf 1597579) (lf 864776894657495068) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 1144034160575987784) (lf 11476967587) (lf 11476967587)) (node (lf 1053962173398212746) (lf 972867689397911572) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 3178761)) (node (node (lf 774704907278172292) (lf 12214255656) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318390292621) (lf 119854821326938) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104422856248672278) (lf 6493992592248802672672) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309873)) (node (node (lf 29139004465171) (lf 139649520484396) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544503578662) (lf 828750301493461000) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181492323) (lf 118759605190694) (lf 7181492323) (lf 7181492323)) (lf 3408231)) (node (node (lf 1279039888305586188) (lf 123157516910646) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926222913568) (lf 828743704692031500) (lf 175926222913568) (lf 175926222913568)) (node (lf 811091) (lf 1071971072872398928) (lf 811091) (lf 811091)) (lf 128652189450280))) (node (node (node (lf 9463472261) (lf 8265006121918684200988) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 15033172054) (lf 11611185285) (lf 11611185285)) (node (lf 14966989007) (lf 972886381095862292) (lf 14966989007) (lf 14966989007)) (lf 3293455)) (node (node (lf 1433739) (lf 15033172008) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 101166076616740) (lf 4228243495) (lf 4228243495)) (node (lf 120410684874907) (lf 891813892027105312) (lf 120410684874907) (lf 120410684874907)) (lf 3408193)) (node (node (lf 10256777031044682629126) (lf 1144008871808794668) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651925158) (lf 7674593206973476683784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13208400242012120989734) (lf 999917875672891430) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3506547)) (node (node (lf 4228112407) (lf 100063612026934) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 6051252709085342334988) (lf 6644359235) (lf 6644359235)) (node (lf 8121147479) (lf 8781541999571487998020) (lf 8121147479) (lf 8121147479)) (lf 105562176553024))) (node (node (node (lf 1122439) (lf 128653330300956) (lf 1122439) (lf 1122439)) (node (lf 100067236438150) (lf 17046683750) (lf 100067236438150) (lf 100067236438150)) (node (lf 15101206735) (lf 999900282413105174) (lf 15101206735) (lf 15101206735)) (lf 3293467)) (node (node (lf 5435957257) (lf 1144034160575987752) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605737) (lf 5460866824533992112136) (lf 35737416605737) (lf 35737416605737)) (node (lf 105784551419033653416149022) (lf 8781650066171335786528) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490121)) (node (node (lf 12416360585) (lf 15704342580) (lf 12416360585) (lf 12416360585)) (node (lf 1564735) (lf 909828288926007304) (lf 1564735) (lf 1564735)) (node (lf 129207784521898) (lf 118759605272624) (lf 129207784521898) (lf 129207784521898)) (lf 3506557)) (node (node (lf 53330676293663) (lf 8265096213702441074752) (lf 53330676293663) (lf 53330676293663)) (node (lf 14295802051) (lf 828759097855049740) (lf 14295802051) (lf 14295802051)) (node (lf 1007707) (lf 8781650087062056714310) (lf 1007707) (lf 1007707)) (lf 14630469643)))) (node (node (node (node (lf 548899) (lf 85769960357916) (lf 548899) (lf 548899)) (node (lf 12953329809) (lf 116555078336584) (lf 12953329809) (lf 12953329809)) (node (lf 44535120437257) (lf 972862191839690772) (lf 44535120437257) (lf 44535120437257)) (lf 3195139)) (node (node (lf 1155085) (lf 1144000075715772444) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 1053962166686400598) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531287650685190164) (lf 972867689800564762) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3457321)) (node (node (lf 1812127763) (lf 954857684640268332) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 7305586267904576503816) (lf 12282388627) (lf 12282388627)) (node (lf 15101321433) (lf 972888581192892452) (lf 15101321433) (lf 15101321433)) (lf 3440987)) (node (node (lf 10671579283) (lf 139646433280052) (lf 10671579283) (lf 10671579283)) (node (lf 12819292319) (lf 8191291192222633558024) (lf 12819292319) (lf 12819292319)) (node (lf 1144045712696787118) (lf 936856486981271620) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 954848891969896476))) (node (node (node (lf 7158066364012550996100) (lf 1053928081825628188) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 8053899336) (lf 12013854883) (lf 12013854883)) (node (lf 5436465227) (lf 972868788909555732) (lf 5436465227) (lf 5436465227)) (lf 3293449)) (node (node (lf 385035) (lf 100063611633704) (lf 385035) (lf 385035)) (node (lf 96768634470564) (lf 1144034160576233562) (lf 96768634470564) (lf 96768634470564)) (node (lf 1794139) (lf 828753601639006240) (lf 1794139) (lf 1794139)) (lf 3473717)) (node (node (lf 46732801122309) (lf 8634031084182186917932) (lf 46732801122309) (lf 46732801122309)) (node (lf 101717107957927) (lf 972865489569316872) (lf 101717107957927) (lf 101717107957927)) (node (lf 1859747) (lf 972881984257245222) (lf 1859747) (lf 1859747)) (lf 3457387)) (node (node (lf 10537361549) (lf 8265096208204882935862) (lf 10537361549) (lf 10537361549)) (node (lf 106115288670369) (lf 7453151215494289850380) (lf 106115288670369) (lf 106115288670369)) (node (lf 2023635) (lf 7674728344649111994430) (lf 2023635) (lf 2023635)) (lf 139647037456424))) (node (node (node (lf 10000375941) (lf 10469572636) (lf 10000375941) (lf 10000375941)) (node (lf 30239724216359) (lf 17046683734) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040714443) (lf 828747003898052630) (lf 16040714443) (lf 16040714443)) (lf 3227925)) (node (node (lf 1695879) (lf 17046683688) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 855775196920397862) (lf 11879702695) (lf 11879702695)) (node (lf 1794205) (lf 7305793446681575456800) (lf 1794205) (lf 1794205)) (lf 3547567)) (node (node (lf 12282224791) (lf 1144014369366392884) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 7231889363602151653384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 61030211084331) (lf 972874287944171562) (lf 61030211084331) (lf 61030211084331)) (lf 3424633)) (node (node (lf 10805829783) (lf 12885491776) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 7305631306099873546252) (lf 15235326147) (lf 15235326147)) (node (lf 8523800631) (lf 8781587035567761784900) (lf 8523800631) (lf 8523800631)) (lf 1105992))) (node (node (node (lf 1122313) (lf 8043735265026314502172) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 981901273039814740) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839167571) (lf 8191237156723686408214) (lf 5839167571) (lf 5839167571)) (lf 3490077)) (node (node (lf 9731940489) (lf 1144042956669141032) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 6272523563778688778248) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 140202833862863) (lf 972870989006585892) (lf 140202833862863) (lf 140202833862863)) (lf 3293515)) (node (node (lf 14563942537) (lf 116555078336564) (lf 14563942537) (lf 14563942537)) (node (lf 69823350956079) (lf 1071957875511640072) (lf 69823350956079) (lf 69823350956079)) (node (lf 61030076833839) (lf 7674728336952530599984) (lf 61030076833839) (lf 61030076833839)) (lf 3408255)) (node (node (lf 53330676293649) (lf 105561170034752) (lf 53330676293649) (lf 53330676293649)) (node (lf 47833655337027) (lf 891813890684928012) (lf 47833655337027) (lf 47833655337027)) (lf 69826438225983) (lf 15704612970)))) (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624773776) (lf 119852807929928) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 58829979607107) (lf 828750302298767380) (lf 58829979607107) (lf 58829979607107)) (lf 3293443)) (node (node (lf 9887652997286160605194) (lf 954857684640038952) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 24741897609229) (lf 123153356161110) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564368581) (lf 999900282681540634) (lf 14564368581) (lf 14564368581)) (lf 3309867)) (node (node (lf 14161191059) (lf 1144008871808401452) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461703204) (lf 5903651732698609958920) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123710025179297) (lf 828759099599880230) (lf 123710025179297) (lf 123710025179297)) (lf 3342687)) (node (node (lf 1286173) (lf 105565330604086) (lf 1286173) (lf 1286173)) (node (lf 140200551833775) (lf 8781650052977196253192) (lf 140200551833775) (lf 140200551833775)) (node (lf 1712305) (lf 909835988728627270) (lf 1712305) (lf 1712305)) (lf 85770967646236))) (node (node (node (lf 2483101701) (lf 819740898920677404) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 14227783764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 936849887495585812) (lf 5302214727) (lf 5302214727)) (lf 3244301)) (node (node (lf 647215) (lf 1053947873035026472) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 9371999954911015813216) (lf 1433647) (lf 1433647)) (node (lf 12765696389844702937114) (lf 972868789714862112) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3424567)) (node (node (lf 14295408787) (lf 1008900880974135340) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 7231862342004387381256) (lf 101717107859607) (lf 101717107859607)) (node (lf 1859749) (lf 972885282792177702) (lf 1859749) (lf 1859749)) (lf 3244399)) (node (node (lf 1302559) (lf 9371900852629469298742) (lf 1302559) (lf 1302559)) (node (lf 869299194036617376) (lf 8781316788803793485836) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1728691) (lf 972886383914434622) (lf 1728691) (lf 1728691)) (lf 9328721972))) (node (node (node (lf 13221666949) (lf 1053928081825792028) (lf 13221666949) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 14630715482) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781650092566125297862) (lf 828753600967917590) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3227927)) (node (node (lf 7600842271574581133446) (lf 116556286296104) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 1071947979034574886) (lf 12819226795) (lf 12819226795)) (node (lf 123159933780124) (lf 8781532972581023940640) (lf 123159933780124) (lf 123159933780124)) (lf 3342661)) (node (node (lf 10805764233) (lf 123151745351732) (lf 10805764233) (lf 10805764233)) (node (lf 12819259547) (lf 7231916385199915925512) (lf 12819259547) (lf 12819259547)) (node (lf 109412288176133265261609034) (lf 118759605223466) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539321)) (node (node (lf 12819095707) (lf 12885606464) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 972867688861040652) (lf 14161633475) (lf 14161633475)) (node (lf 17114783927) (lf 972888583474593862) (lf 17114783927) (lf 17114783927)) (lf 119852807815179))) (node (node (node (lf 79791760605864921497911300) (lf 9371900838335818137628) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1333091880732491784) (lf 8265123246295321624660) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5839151171) (lf 8781541974282720559126) (lf 5839151171) (lf 5839151171)) (lf 3244321)) (node (node (lf 10805715081) (lf 94564845518892) (lf 10805715081) (lf 10805715081)) (node (lf 12953460911) (lf 7305541231908302716936) (lf 12953460911) (lf 12953460911)) (node (lf 1144037465621479630) (lf 972874287541518372) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3244369)) (node (node (lf 972865490509791368) (lf 119852807929908) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11732696719620923834398) (lf 972881982243979272) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 13503584176538450182190) (lf 7674737344151785357360) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3539327)) (node (node (lf 87046201075363972919820304) (lf 1053947873974894656) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630687883331) (lf 7453376395475658784780) (lf 56630687883331) (lf 56630687883331)) (lf 14093884496544365527102) (lf 123154362794070))))))
set_option maxRecDepth 524288 in
private def p29563 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9cc17a4e178a42385a054c08f01f202a2055c08f053202aa7abc6fb08d53d5616282f69ea7197c3624f518a3e076c2834f4f8b12183a364c71d0d913d36274893c8df31b2c37c46678ec2199a7a5c10f02993d2604881e11e753d1e1168f4585ca09ae039826a9e87075c06f4f4182aa04aa72ec0c701961422370ce5d0dc119361708596818319340604f3f82ca0d5a79ec109089a037a79dc1091e73113c06f4f378d16027279ac50d08d519663a086589e670a6417a4f31882a11a2797c08b1d653cb6744862e8c43019c04686211e093cae36b86d5075d3ca633486e2885f02542174f2780e6103a769ced304013bee1e58efa95572ad455584e9152d39c61648e709e4b042478f4f238df611b2790c6e30de71d8c3794f1f81260b5406f4f1d860a037a74bc0c11d2e053a219c09508653c6e03982d701bd3c6620b84669e27072c0448f129dff019c77f4847874e211a78bc44f0a111a4e19586929e2b11742844f13822e3c461958eb2885f112c2174f0f80760272786c5470b09193e060864f1e171c743a185849e1318cc34e4f05886e019c1e58f049e0f019c782c4150805191e0608e5d0c8d192e32580c09cef39dc0604f03812a115c217464b8c9618cc03f4f018a5211ca77fc00900f9194632880c09dfb019c0a74efb8aba109277cc50d1c193bde31986fe9deb191c0604e739ce609823a5c7690e9616ca779c50b08d93bc61e884a307e53bbe0338275007e01ea776c30307791aae31986aa9dd703ac13b82c30d253ba61d382f89cfb1434236469380ce3a8438e869304be004c0038e7c9d43019c31b86631d411b1e3a086c69d03030474082009dcf0a641844ee58cbe19aa742c01901823a1430b469f8e3a1a7a36ec7510db91bae36586ea8d171a2c0604ee380b20ac4770c22f04a1192632480c09d0f030474381889c1b03042368e0d0c8d3b7e07d83089dbb3ad40fc4269845a09a276dc06701c6026403e8ed98c6618fa76bc47d09c612f2141c08b05051a5e34b8ebf8b863afa34bc6970eb53b5617783ae9da7197c33f4ed186060942767c7050d961912766c69f0e3a190a765c0fb05660c22755c08f01f60acc7554ec98eae1b422f2c5e51d8f17cc3aa87690ecd1a5e3a3869704f53b1635b8ec38e8e1a5a314c6290e153b0671b85109d7f172c2f247158ed21c523abc7590ead3af632780c09d771c44394877c8e0f1da438345fd8baa13a42fe47738eea1dcc72f4eb988a2037a34dc28501823a1434d46998ec21a6275bc2270a8e0992347c7510d1d3ad633f86338ea218ca756c06b04ee3ab2759c06901823a5c0a94eb1812a10ba757c08f01553ab601e807a8c7b1d8c31e4e6f9cde0bd2701c5b30be6380c3a4462d8c5a17f2755c059014d3a9e3b1869a9d2701ac753468b8c8e1d8431d462581ce0a8417a46218dd6030431286508c2b1a2c34986150c4218bc3748e929d53192c0604e939d2601fa372c7510dc93a9e11382609d4b0f2c25484069d47045c30e4ea180f600140a64e9f80a6383a74ec63d0ec61aa274dc0950896037a74cce970181187630e80c08cbf1d4432f4e978cbe1d44325461d8c3a193274ac0c10c9e0bdc357c6210d5d3a4e00484029d2315d447f465b8ec2196a736c069007e03ac336c07b018239b4317426985c601cc19c82688cc31d04336461d8c3a19840a64e8f811e02a273cce790d153a360e4814c9d171d8434546698ec619a2744c7610dc13a1e3348e858ec61922741c67b03f539de73b864e9d0339b433d4e7f818e0c22348c6610e821a4273ec14d00f639ee32d8e798ec218ba32ac7630ca939de12f8e758c421a4a399c7690e6539ce34980c10c42193a738c22704bd39be06086a71cdb1d843234e6b80e60b8c116826a9cd3172c2fd8e019c02178a733c07507a21032732c023006a09423b2c0551c111b062e985fb0c5b1dcc31687650be518ae31586c09cc708dc11c85c08c5318a43ae4e618b9a178a72fc5cb1ca11ace3b486b28c4f1d5c31386d10751397630a86fb08d1396e083821e9cb317641fe84ac9caf08cc01b4e558bae17f235ec7750d79394e0fa83aa9ca317ac2fe46b58d6a0eac31386d09c9f0c8470fc5f31c3e1ad2726c3fd1bd9392e12d832e8e9b1d342d947098eb21c22389c7750e25392608283088e1f1dd43874e4786ce0da418c82969c8b1d6435a4e43877a390618382ff01bd38fe11e82e1052d38f616e82968db3006436c87610c2538ee2f18e398a1e38de3ab87590e4938d62eb8375065d38ce2e28477092538c600f803307e538be118822f06d538b61b3836b1c57024c11782df052d38a61c583669c170f647054e27818e032c28046c38ec21b0a204c075081138963738e238e821982710c0d101ae00da70fc7590ed508ce11882330b81387603a84530811386e22e80de9c33047c2464e17889e38560ed85009c2710dc2354e1181b2087a042c06f02020212707c06f010938363b086fa9c170254229842a9c0f02541e98e068a071134205c07507a2102a27fc50301b613fa704c06f02060212703c44b085538162f987131c071dd43b24e018ea637fe3ba87729bfb04a40ce45e98b8617a26fdc5c30bcf17442f34df9890a121c01b4dc78b86179c2d4831e9a73371c6e085471a7137de11a82dd04e137d62f784e308fa12ea2f1c5c30bc5) (q (ReplayFast.packedGroup 6 0x15862b0903d86de0a041b2503b870a40e618983649fe30dbc7f8503784b6349281ac477092940ce393877c8e131c243bc503187b21022817c05b07a60fca816c70b0ed538d61868375075238d4139831ea057139c288502989d21442813c28f06d5409680c8494a04714cc2b4502186de0d9a80fc7230a1d40761858320a037139c25f50198e16405e3ae85e2a02b1c2424a50138e461c943838757092a169c2f150118a6e14d401b4f1d85fa3c72807c59101bd40362f1900b9d920eaa0d6c13503594026147856aa00f17cc2d185e2a00b0a3c1b2500387163ffa800c3030b413ffe2c4860a9ffb08bc14b4ffb8eae1cd27fcc1eb07793fde0448087035707d40d54ff59dae3fce7f787169fe307ac1dd4fef8eae178a7f6c44f08e2037a7f5c47909813fa603586e90dca39d47f3cea9001e09827f2c08d08861ca27f1c08f01f2037a7f0c01f04a13f7e02d8e8e8dc718f43714f2d88063cb403f4f3983b6041c79c4e2580d212a43b68e2502a53f6e021806901ca3f6c3b38fdd8cb618ea7edc1a701313f6616283a706f93f5e16283a71d7a1b241be4fd581ce011c75b4fd38082104c2018fd19e5a01f27e7cd811f9b104c6bc4fcb899637f27c5c0991f1607ea7e4c1011f8f01547074fc5839e0cac0a64fc381d2011c04e4f5d80b63aba29dc53b1eb93f0625b85009f7f113c2834df19be210ec2228ddc9be337c421c8de09d0f0f741ed85c08d13022c1658e868c3f1a2430f4fbd83723a3a7ddc3d707e53ee62c786089f6f0b6408283b506113ed6330864101353ece1118eef1cf2097a7d8c43b0e513ebe03881e301bd3e9e01d84171f4d3eb631c870508d93eae2c986089d07196c7414fa98b1215b27a1c0711e853e9e7c0807c9f4b0b347544fa381ba11ca7d0c69f0c861d327cfc01b1d1d3e5607d80591f293e761d18f9b86260daa7ccc38901bd3e5e16c81e71e753e561598eae9c37079c70d4f93878a10027c8c58b01bd046608c81589f1f01841f94f6383c601c47b14f8d83f6026c7c5c63d0cf93e261a483450b81386e1738e1a9f0f11642074f858a6615ba7c1c6570c7d3bee07881a700863bea7c0c6310c7a026a77dc29d1df53bc602f8ef08ca7194c33d813903f23dfe18f86b30d9e0ea27bec14f1ef7388c30d4f79889a11ca7bbc0fd03763a3a7bac4a902a53dce3948e829ee338bc1284f6f833e051a772c14f1dca062a7b6c71d0b053dae01382509e9701647474f3d8c6601fa79bc45b08153cc622684089e33013c7474f138c0e0b9c1d145b38e2216ca787c05901fa3a3a783c117038218ec33381889dfb026431f863300f53bee04c8ecd05093bd636a83aa87af0f5c1ea85c09dd707343944e8d80f639ec74640a980b202a2774c19f1d1d3b6e3b587270a1d0d560838472869b0d342dc83549d6f021c79b4e7380d639ca316c5eb0c593a9607a8f308c4310fc310461580da1852736c1c31cd939f60778f189cd310ec73e4e55858a3ba23bac08d1df51dc61678f128edf01b475b476d88823a923b4c0871db51d9e0e18f4a8ec701d479e476183863bf23acc1c31dd51d4621c8f068e9b021c787474780ba09423a2c5eb1cd11d0e2f58e5480ff019c03f407b80ce01ea03ec06700f9020603380808ac717b42b145618bda15822afc5ed0abd12fe2f784be897717bc25d41898112062212fc06b04bd0276043809c8143021c050428581160a120c5c08903150636044818c880701b42014099810e0262211c08d084510060368400880f01b4203440580da1012132c06b04c90986035826084c701ac131415380d2054a0a7c069029d05460348150829b01a40a64421811a108204dc0870135027e043809e8647171c19143218b8e0c82192c5c70649125e2e28496892b171424a431f8b8e0c7a143c08b050d109604684248bf317ac2fc44c18bde130225ec5ef0979124e2e284928bf717ac2fd45ff8bd617fa3a0c7590e991afe3ac86be8e7b1da43b346a38ed21a8a339c7690ce518663a886188caf1d4432b47298ec23bd2309c7610c251bc63b0873c8daf1d8437846d58dae1b5235dc6d70d7519e636b86788e4f1ca439347198e521c62388c7290e211c2e394870a8ddf1ca437746778e5219da39bc7470e6d1cc63a387308c471dd4311472d8eea1cb2365c6cb0e891c7e365871e8e0b1b2c38246df8d961b7a38ec71d0e851a2638e86888e371d0438d46818e821a0230bc7630c2d1b6e3b186da8d0f1d8c34345f38ee217ca3b5c76f0be51d9e3b385f28e9f1db42f947498ed617ca2d9c74f0b65188e3a485b28033188c00c461f8c3e006230dc61b0031186630c80188c2f185c00c46138c26006276ec0eb00ce3b727b4c1cb05960df27b3c067038203b413b803d03423b72738c06b1ce13a3608b80691d193d7e0e08f5e9e4f11347934ed78bde3b5a2fec5eb0bf938fe0498e3e9c7b024c71e442b812a10aa057c08f015d10b604a842c88630254218427180e609c2136c07304d909be039826e852f024c14b415980e20562053c08f014d02b604780ac9bfb02446fe419d81220672206c0750819103e03a840e9c3b0f6470e408580a602127b2c1031d3d37de0398df69ec70b9c75c4f618a6a0f8a76ecedd00f53d7e0448111034206227aec539006d1a963a386a49d5b03b47564f5b858a03c41d382f29eb3) (ReplayFast.packedGroup 6 0x2ac06b80c5193611cc61f4c9b993605b405580d7018a363a64dc07100de326c0c14d8f88e636b264dc4b5094601d405590f1187b368432cc4131b2d193e67c90f6815701d4037864f0cb22db488e8da3015630f425184b48157196403a864f00de2db46d1911d1b4a01c463580731a521194069812d007a043c765862f0c6218dc32d863d0caa1abc7e28d8f19362fdc055817d21ae067c09d848f096902ae03a80731a52031400d8d6d21ea0b0c05582f4993701bc03a8b6d007a04b4069807101361d340cf81a7034a333c64d836121ae356c14e8d6c9d9701bc03a8b6d00e634a477785411a011966327807500e2196488d8c7c8cb3193c563910d20ee12d432c849f223d30160628f9e8cb311943278ac720ee12d42478179018a01d400d803d021e446c67381c31f063014774807300ea352401e80d50276195c32c867f0c6a07e47778ead074a344c7658d829f07069c7c1511b958e193c83b9111896a035c0698b0497932f2464781a517ad2f260d381a1179141de20b807520ed443656384170c9e01d40b990779b9601d40398d471cef15046888b1f84ea1e92564c5cb0bf12b1e327806f00ea2e443c48ac700e62d345648071162e118c23280d701a601940148b8f02e605e45868b33021e070c58f85010a0e12dc2fa8e770c3a1924328832906561bcc3658b7b0c0e2e4c2c185850aa214bc879847f084210b45c54e7780e601d40378b4d05a20b3c5c9860716f52c7e037807500e22c5c0e1810f00e62d3406b80d31d2e0b4416482cf17262d645bd86070a0a12dc1b08ee51645193e208841501ae034c037864f170e2c140378411082a12d45c247cb87961082327cb1f096a193a3c6c1c920ed193e2a0841508c61194037911b168e4434037807316a201c458d85f50f9639dc30391110f1a202432785e903863b0273bc07300de2d441118071163601945bf860b039e0cac167859b16ce09cc3c18e76963f035c069849f22362c1626a85008c9f01cc0378b5100ca2e7488882d10c9d1f2e039806f16a201c458d85df0c02181488887cb16fd2bce3aa86b3063d2bc65788b0715de068c5824af195e22bcc0d28b1e95e3069c0d08af09f07026c7c1813aa24f44745b651258e0e1c8c2884f2d802e001c7965123808201f41f586db0c61448618183c0a23f01d488f8415082e311288fc07500de2c2e58684111615447620a84171b291f2e19587caa23701d40378b9b082a37aa7bfc30d1efd3f4e1e28fd2a23301d4039806f222f2d3488accf304f23482889c27304ea2d9a888c07500de2e742a38b8ea21f1aac17a510d81ae034c283510b86de0d5a1f4c6db07d11f263e4880504b61eaa884c06f1735441e132869102a544161ba874322070ea4880c6d50efd43fe1fe87a8a1fb13741f950fb855a0c2287cc38b077943de039806f1692347c13c8cf099f309dc13a8cf8a1eb01d40378b6d04ee35b2879c5d90b663962878c0d721df031423950ed8c6a1b9c20a8eff08013f660e28fd8a1d70b0c73946158c2a0982874c31306cd439e11190e585a20982871c4671e7b3cf437f50e1804600a401780351bf2129a86fce210811437622d8408a1b7032c06486070b2d43661e9842aa1af04141da821f0a3e060286ac5df0c15434e16380e71d51434621185810e3a1bda867c4b903194336045808916b60d8459250cb8392045c0a950c980d2074475e50c787c21702705c4cd1c1543161648264824b04940ac4ee58392045c0d08ee4a18703dc70750c1850a1a843658580a13f427c2c050bf87e201742a150bd80e609ac01680dea133169c2d49098a177177c1c7860ca173076482450b789ce12ea85ac375075542ce02d80ae9b3b36745bb84131b4d42c65a48d27082634a2857cd1b1a561574699451389c2144a701c5db0a5e380a826d04d0a2142b67bd8766a157086c1e050a98a02183a607cc1f181e068c5d750a7a10e0c82852c08f01260ae2851c08f01260c0c15c50a1861a0c8284fc71d1d79427660d81a3174d1fde04a80930ae21fda84dc4790929426624a90978642425635d870ca127007401682508fef3e143fb50918ba24242315c62b0661421e35d9086a1230cc42f1862b8c561d7a847c4e70979423601d807d1db21d32845c21107752f2e0d381a11795405680a8748a05b40b424950898b121682843c75f0bc52f6e0d28bdaa10b0b7411a826a9cf739ec0a6508385ae41fa2d2c5a50b5e12b2840c5c70d661cf415383248d8317ac2b885750d8141fe116826a9e4310fc1e584071e42109283ec06b0446184a83dc105076e0c2283cc4430796151c20344058a8e101283bc1171d2d41d604684410e5141ce07380f115e541c607d82af1d5d41be2a88296a0db174c2fd506b820a41a60ec80dea0cf0414832c1db01bd418e6cc84171b59418622d840ea0bf0b542b48296a0bb0eac36786d10d661d5c6e347738ee61d4a82dd04901be02441b550599d8e37ea7e8cfd10801006637c8018a0af041c07c8bb8a0ab12e42105053853a3f52766c22701323b3414150518392045c0c4504f9dee11a2826c7270ed5412e2ae8582a093024c16f80dea08f043c08b8ba29d2f01a474b4f099e120a0a822c29d2087089c141504180c200da112c2c1044a0a6c142503f81ba032c13580211c1d3a660ee812102b105460e18e9902a1))) (q (q (ReplayFast.packedGroup 6 0xb247844d7180e201d463c80731a8a35fc6b88ead04ee1a4c3178dbd0d320d848218d64980b05b40cf8255082e069c03a8c0517f6313c6014d7180ea0b0c16782c91ae20d846aa513189661e5c3cc879f08ee173c88cc4ad0e22405a87bc0ab0f3942b60b6812d00e201bc0be4f8381ae03147c1847284a7197c087876704a61862809c2d10592359a7c6d0f700ea446467dc27519f53e0e0b6806f025a01c4291817e9ed7006c7b540ab8a1a02aa402c1a710093b2e062801b0562029a622c08b044e185a402c0e501351fce2fa83a284ab01bc03a8255171d106e014801b09b20fca12ac16d00de01d45b6841b096605e4037807504aa2cca3e4c1a71f190956037807500e22c5c0878073169a0194014801b07e62e0402587890fe61fa43d2825507ce096c85646ef808603947c1441b81ae0314239806f00ea2e340b68b6d00e22c5c5c781791666106c286843b01e6070c0878073169a1e2c03288050f921eac19382590c39106e03a806f171e035c0698ecb1721092e2f186ef083505b606b80c5049611cc0b6901300ea01bc6228b6d16d610445b84c45a02605b4622511b80ea01bc598cb31166a10445994c45a2363112897c411169d447e580841115f943be5af841116c9092e0b69013049601d403790ef16da2dac208852316e143be125901302da148c0b98c44989b01c40378b151633104458c4c4580de447c587416d849605b429180d721de05b6622841702da092c03a8da102e63132634c32b0eb1311e150809c988b05b4809824b00ea36540b98c4482db092c8098413082a311c0b984150826404c0b6807500e601c461e8c691a4e435c896c59f1ad5311e623912b8a4643c2894c70508d5446e0b9824aa2230f3c87850878d760c92809c24b189f00a400d8b07893e0fca125c029004a006c12584db09b20fcc0a38b069857173c2f1424ba1e2092a583c07500de2c44627841318911ea680981f50a29092e0b684e100ea31ac843911102d61ea41258b131bca339420b850d1856372a3d4c4e1222205ac0398071160e104c20a8dd31a9a32042a084a91a3209d43d4511182d614aa87ac0ed04ee0b0c3948e970c5e001403d50d7895209dc3d4508780ea421c627841518a5421e0378b1098d701d486b8da3185b10546d64b0780e201bc59b8b951636143425487fe849701d40378b8e82db2c1c0b68c2d210e092c20a841318d6376428c8dd29bdb089c739424b960e30b4843824b00ea379420b8c6b1b9520261648e928497421c616807502da43d42908ce501d601cc6a388090496372c0208ded00f609dc2cf8fce9bdb01c403a8c7b0a4233940e180eb00e6351c06b80d501a60194014862f0c6a1a0410083a50b3e36041618759074e0c9c6df83a31e2613d46f68fe50856377a125cc2d00e201d463d816d210e43d42908ce500e6351c23083e50a82106468886ed04ea1acc2cf824b1b013ece13a8fb2a1ef0ba413b9118a1eb01d46f55087985a2c1c03a806f210e2e3c0378b95082231ac5c247738ee63afa86bc06f16e5421e0b68c2d0a32442283bc27321d5326e84390a098d700a400d84a507e530b60b68b0700de30b4635851d02e62dd2635cb0702da30b46358c9b02e612cc208806f0f862daa7abc7291ead326e5838c2d00de326a635cc2d20ee2c1a2d2c5a50a9130b60b68b07185a104c20b83e500ea435c28e8c6aa1af01d40b98c3c985b05b45838075185a14740b984b30f8644746cb4d9b99ae105466c4c6b82e63692616c4b3185931462cf8d7a985b1f0c0b98d9a8f8700a400d83f282db20240b6880507fa1ffa0b6d0d7160e31446168809100e01d4039807102e605b488e8c3d1a5231ac66787ff0f86167c2e78d6d0bc630cc3ac50d7960e314483bc07500de05cc5b64c5180ea01bc5c78c2d01ae031403a8dcb082e41da616c809185a2c1a61ac5a9064130ce3aa86b3214130b6014801b07e6128c589807500de2e3c615c54121ea3442589c07500e6351a583c80900ea01cc0378b0718662c345898c4d223e30b42a090f5185530b658380751626313403a8c4f079e447a589c06f00ea2c1c628807121ae2024583806f00ea2c340398c330b3e30d461c4b07960e202458990f1185930d613b87aa985b104c20a8c47186a15046164c3580e630d487ac2750f552c4e5838413082a2c4c87a851718a543d6038806f21af1474290817e9627315462583cf8052006c25983f2845708ac1148622865b151c1688ea90dca101c00a83cf079a3acc19683291613178c3118752960f01bc5848b13160e05e45884b1380de2c4c03881eb02fe145c037911116253b2e28084d50969202606b80c500de142c05588091d9611cc5874ecb8a16035c062880908e63b2a377c6ef0eb93b2e055806f172a01bc0558c9b82e62dc2404cecb101205cc64d48098156435c40446878de61a32125c223007e03ac3ac807b065218c419086870495376e1678692901343d420980ab00e6202487b8ddb0a82446a6edcdd30b32376a88dc7b1221b443413a82791a9a167c691510d99ea346413b859f19fd43de06b80c500e6151c2398d4ca1eb02ac03a80731bca351c2cf8d8104ee1ec486bce390bd141de2398de49f3f1acc1924ecb8156035c06280751d9611cc6264ecb8156104c8788c4700e630d42a08b1f1859363e01d866c9937) (ReplayFast.packedGroup 6 0x5b40ca810f00e643c428e84b30956193c12a837d1a81193e28580eb018a006c277c65f0cfe3ba40fd44ab832a147428581c302da043c09c80730f862f8c6a081a71d060952196c1c301d6043c7568277058618bc319865b1d161d841fe83fb1fcd095e0b681390276065412b841302f201d4014801b065a2c1c6cd432d832a313c196441b8e0e124a196c195065a137425a432d8272104c20a8ae515ce01cc69e81c301d605b4062806500363a3c5fe8087034e1e743cf85e90eba1c9c2878445095243d41968d770b36375a12bc415082605e406b80d300520094269841b09b6145c0ce842b19b237546518dd1095212e477241b1891a17020cac139032a104c20a81b104ae106c6e9425782da04b4038806f04ae05fa1f3c1a703422f3212bc37d036214840ca8139082601cc69f8dd90b3e435c7e641b1827206c40ca841302da105409d812d00e201bc0bf90f11ba6095c0398d4d076e361c13b87b084af034c0628029003643f410f41b181ae03142398139032a10542098dd300e635340d884a90956178c3ae87270a82346413a850f0f5506c60b6819502721054096807100de1ffc2f4817f0eba07ac3938514832b05b4096807100de05fc09c806f04ae2e542088b85083604ec09c82570c9e05b4087806f172a10e41f380d701a60314032821f033e06c4277865301823a5c33084a92212414470a8195164d194e037813b04ae2e5432981d102962b1c3ff4653827604e412b806f172a05b4087843907ce13bc06980c5043e06c432780650c3a07240d98b268c9f01cc0378b5105860b445b3859b173913be23287f08363021c0448b0303622c9a1f3c07300de2d4403283b707662d9c5bf82c301ea0cac0e7861d06b21e1212bc13902da035c0628473021e034c062806f004a006c28585211736074422284a904aa1994109871f0f3213bc25b819d164e06947478b02827701bc09d825718d62dc409c8411189e2daa1bec0d7018a106c239413b827603ac07680e307ce2fbc1be8cc487cf167c09c841500ea31ac6278c3c827704e420a807500e604ec1f38c3d1a5a3bbc2a08d0287cf05b409d8139082601cc1f38d271d5a44b21f3c16d007a04ec03d859f0a82193a09dc13b04ae313c6354257a15a035c0628f0100de05b40968071030109560e884a9029d04ee09c841300e6349c20a8d970c6e1abc31786f11d16035403a806f004e16642cf8d9d1ad6111c2a382c704ee0bd47498581053241bc6ac413981ae031403a8255027204ec12b83e7223a3c046d043e78272095c2928257093e12d212bc16d00e204ec037812d030104ee09d813904aa095c2a08f8d0f490df6062801b1f790ace0e8814c827704e412a8075056605e409d42b38a4e43c212bc59f02f201d45898e770277372c20b8de4827309540b6807500e604e46678cbb0276332412b837d05662c7c658437d818a006c757425780ea00f45eb80e304ae0df431f809a86fb01d45eb80e300e632ec3198eef196215042cf8cd7082e338a12bc07517ae038c0388c59021e01cc65d80d5018a2f241f38cd5039e0b3c1958fc50d26198c13a86c919620df41d2830905320ab412b8cc087cf0354062807507620d846608ee704af01cc03a8cbb044e0b240718fa1050504ee0b6807500e204e462c810f00e632ec12a8ead058618bc34c865b1f8a335409d825717ae2f241b090451981095e0b68255027201d409d819f00e632ec75686370d5e0b0c13b80ed018a006c79980a6827701d40388c59021e01cc65d8ead0c5e18c432a863d01da00f4032813b091e1f0c66b83e7013631145eb8cc11dc632c43c4907c827305b412a803d00ea01cc0388f83180a04e412b80bb038607146308c7918ca105c0558ead04ee31c463d862f0c623a2c32a87c3091e04ec009811304be4244259880684af09540b6807500e601c412b8d4518f235fc7568d711bc9095e12a816d01d600f403a8073082e02ac0fd867f0c6601ec7c682571d5a150469d425780ea15046ba4139a15a095c0558255082e04e4602816d01d6019432981c30cae0ec40fd867f0cbe1d9c193835a8157142c0554657827213740b6825504ae105c09c86570ca6043c0e180eb00ea0194014801b0b360fcc6da8dcf059e0cac21e84db0c3a02ac3c5465780ea01cc014801b21fa34ea329c07500e200a400d90fd18e1095e6028f8304aa05b412b807300ea35142cd8de905a23b3212bc0751bc904e61748c051f0609540b6812d00ea01cc038806f00ca05fc82182571a8a31e465390510386043c075803d0cd6199c31986570cbe3bbc09c8fc50ece0c3432942578f0209540b680eb007a019420b90f70a1612cc89887970f321e7c0e3843b08ee173c0fd85e30cfe19ec3a986330cbe1ca4387807b09621d9c12b9134a0871e0412a816d01d601948218417226a44cc87b850b2262071c21d8f72a26b01d40398c4f1a7544ce03a82cf22660d842cd9012a26701d46278db4a08701d40398d451d9a0b3c1648dbd1e130d846b24ecd80e201d463c80731a8a03ac01e801b004e35c47778d0f04a20a6415982ad18023b346b24d718386043c075803d0c6218d432a8681027607ec247850b096930167c1825502da03ac062807500e601c400d819f034e06846028d4518f2300465381c3014e0a646b88eab055e343c6b28eef0446)) (q (ReplayFast.packedGroup 6 0x320278cc36b06ca077c0ce4af3861a2bca789ce930bc5274e44989ff03ea274a786c13f1e8138de2888e370bc51f9e03287e68fc701943f147cf80ca1f3a780c37518f53bf62e785e49df71c5480f4eef8bae0dd42fd461187321842763c77d0bf132062f6852f0b9a2c22308c5df0c211d067f98e828e73174c2ba8cdf0e721cdc1b78c808e7311e42f6852f0ba6337c39a87390e821c641858ec71fd53ba60ee8121033931462f187550d661c1c6284cd399a6178a773c24107ca150a772caf30bd13b3680e836693a70dbc1cc89d30d6b1ad48504ecb870a43a2764c7550bd130d639e87490eaa391461a85e29d8f061c1b34a9d89da2a72752c1f5035d29de27384e914ed3a4e7cf87549d0711e485b4e7788f242dc2e58ff2911304d44444e698aea1d1272aca1b151a317453e4a9b89da2a6a562cab7158a28f455383fd09c637aa71fc36f0ee538f627387729c4b17041ae860c9c0318342dc83669baf03d43234cb999720eba66cc47719b137468318b729b3b1c4c3904d9788ae16826b8c1190305340e2f6830d1c0533f671b851499f70ff42a44cdf8a5e15d42b14cdd845e150a06ac0d5006d336609a8cc699a73b247294cc78b9e409265ccfef0da1328e0fa8c7a986730cc6fd4c938e1a1aec8504c818ef617ea63dd00b1bf531d6127854298d739141904c438b8617144bd415180d205423d2c5cb0aea14bc3d28562987f0d641a64c1f987e307c2868c42835307d40d4469784b61a5a633c11b028d318e32685a098c3075410f4c5d8aea3932629cc2718a6143462a4c51892a16c41904c4f8bd6172c2f24c4d9d8e17a2623c5eb0bda266a622c0ef21c530f622190d0980b03947c5468983961a22196c0e506592ff607790ec97e3021c8694bef83a238925f1c2c11df52f6e21e8ea48c4303bc31044b18b9e12c2022c045188d2f360e690ce880b111c2024b9d81d2026a5ccc2d920d52e260748fa685070b2c1414b8381e639a25b1c0f11ca91dd621f87748edf0b343b7476d80da1db23b4c03b0ed11ede11b87b68e3f10dc38f465583c219525adc1e101ad029e07d80a6900b010c4024b5781da41ca5a1c3750e852c9e0f38f128ecf01a43b3474d81c61d32590c04f21852c7e0f08fca9637015c7bb45658aca38fa589c02100462c1e14b80dd08592b9e2a3861495cb117417080de958f2b1c5a1827719f92b1e139827516c5201e22c840a8fff16e41b247f9845a09c23f9c313069d1fc67f98df48f930e3c86a47c385ae09ba3dbc33704d91ec6116826c8f5710ac7c247a59ff6178a08cc11903091e7e07e80ac8f3b0a6c7ad46159e5a18523ccc45d03ce181c2824797844e43123c5c05d028d12c623b84b087cf0f9c5ed8c928f1317642e785d515891e1e1b582ad1c591a6601d86988f0b03dc78c478181d210f475b43fb8b960fea38fc3c708411bc611a8e3c8d33038c77e4657a22a09dc67d465588aa1334282461783c60e8a277c28f056d0f3e2da85bb1cc605b616b826a814f0abc02d80a68273151c8724065879e019409c816d00e201cc2778c63082631d42a08c5d04461054640859f18ce0b0c13b8ead0c2e18ba277c07100de2c6a1e7c065079e04e48788c4f09dd194e13b82c30cd9193e317807a879f148c1e746179d1643fc13043cf827201941e784ef80e23134209841518e512ce2088b96895711e4249441b88f2106a1fdce010bf10cb602187c884af088c83b41958c4e17a2032c195189e0192129c1fb22521a0a09dc51d1f81035e266819c80cb0654895806481a7070c0788e96815709442a140658272035c12b806f01a643bc1618195027605e488d80f1038605b4087806501562e0c1e2804b07f612ac196825303f2311430b819f034e2d6c111911f1d962d12255c06f011602243c38b5b164a0d841de43fb84ae0b0c078806f074e2df4866806f1706012c1e281c304ae043c03282530c7a311430b8b5b04462d144028ee3223d094e32e82530c9102ae09c80d704ae01bc06990ef0586065409d8179223603c40e1816d021e031400d8411015612ac1d38b7907f607ec0cf81a71d1e447a255c2c301e2070c0378065040219fc196865f011602247e28b5716420d845bc43fb8386043c0378065065a022c0448b5706c22c82196c67f0cf6197c394825387f6053a069c13900de035c0b6813b032a167c2cd832d088e095c2a381792236070c087801b04a62e0c07980d30116021c5ab907115f9034e16880d501a601bc032861d0ca20c9c19586cb16f20df62c283b10fe5094e09c806f01ae04ec0ca859f0b360cb412b817922360ba4208837d04a61e921bec06f0036022c0438b5b20e22c02129c16d0272035c03282530ff10cb65cc84111711094e1688547088e043c1e2804b04a61cfc2c28ebf0eb63b0c13f82230c36388c12a8fc50ee5095e039806f225e2d2a06bc0d704ae04e42098195027605e4039832d222232e2196c2570b3e095c0ca911101ae04e4209816d032a04ec0bc810f198e3ab413b82c30c5e196c37887b104aa3f143b98cdd19a61edc3038cdf088e3c3206bc2570272104c0b6819501ae031403284ab065a11cc075810f0052006c285851d09660df41f981c3021e193c32f867f03f6069c2cf8bf086fb142c0e180eb018a006c1be84ef0c9f095462844ab838603ac12b81390826) (ReplayFast.packedGroup 6 0x67c04b8eb10862037406d844b1107115c01983e107a6400441e887b8a860ab46cb485186260dac799819c907b06747ad836890772ed42548bbc906f425c24b483589d217e2417c24511b91ffe1fe85e30eb61cc42a447a9861a176c31147a58a5e15d467d477f992640d239dc5c520591cd65798dfa8d83061c1b645e79c823fe22b1ce91120506ae2ba8990812f025c0d58fa10abf08f42b141ab8356291c0d58097083a17b452585e70b8e24842b8873d0e9e1d5439b855f1d7e2a322f3c5ed0af225dc62185e68ab7016405741ab89ae156c43780970356135c2ad88710bda1714264836906de1b042b8873d0eaa313c73088908d8320ac73488248af70c3418f455b8af6156a1efc3df218d1ae684385f28af7025c2bd85c5083a07bc35ac5ed125a29d453685710bcf1d3c39b855e8ac7158c216457b8b8a06ac04b857b09920da41b78901133a1b044ca457b8af217146278972847b00d4011823c8ac7037406585628abf14bc2ba855e8af315c447e44c782120c220d5c097098e06aa2b1c3091b2d131e0188033160d06ae58981ab006a08f61f083d3015506ae2168e21047a08bc0d4c3f30a85025e04b84d7098e06a43ff8f8d1f420dbc2698a4913ba21945218ca3135106a626b809710ca135c04b84c70af229244ee84d30352292c52189a903ea3c020d4c31306ca0dbc5258a4303561dfc2fe8a3e812f131c26b81a909a6025c264836b061616e42de8fb9085a0f4c2a1824110663b9443840978352131c3ff839d1f423e3426b857b012a025c1ad84c906d616e418d8fb90c1210b401480231e3a051c15c85991fc6256409a8c1f13c5025e3ff839d06de3e342e2809509920dac18585b90b7a3ee4216802907a63c742a182b90482025c2b1813506461ae435d86770ebe06bc0fa89af0bce299a2b1c97112d607d463d89508ab725bc09a81f714e107be09a81f6835306a426b81ef09a621aa0f7c4d303dd07de84c8c5083df06a44b58a67026a33f453441a989ae131c2bc81a903de20dc449889510a220542e585e30eaa1d4c3af86b30d7a1b540fb8e35108507de44985cb0bc61d4c6ff831306ca0dbc2fe888283df135c2bc81ef12b627fc500813519f907be53881f50ac6266c780895309923e6a0d4c4c709ae15e40d481ef10aa214c41785cb0bc61d4c6ff81f7107a0d6c186855b109515ee06480dd05fa10b415c80231d1d156e6ff85cb0bda171423b84e90c462b242ad8d608af30c0c6cb82b70572016474780c901fa165c80041f786260d941b785fd109507be43886b510e61e542e585e30eaa1d4c3598dff0e6a210418683751e023bbc19090910bfa07bc0fb857b0af204c474b473590e6172c2f187531bfe0c4c1b2836f0bfa219a35ac83b0b96178c3a98dff0e6a20b41ba86b48e6b0c4c1b2836f0d6b17f441a41a9898e06a44f483ad92b204d467e89ea83530eb44b8813503ea29d435a81a913691ad61ba86b4835304d4189836b0356061c38681a9092a19d42d88c6a875b158c39a41ab8cf21b540fa836b06ca061c1b781ab075a025c17482b88e6b25cc2e5901703ea1c9c28884e912cd158e61482e90f52090415b44c789ae134c39a8fa1098e1324700836f0ac6290c4ee88651492394c36887571cc229122b1ce010ac61cec4cc8893157a04d44e945639f1a0a0420e873b12e221c409a89e914ce29b44da81f50a5e428435b86b30e6e1b3c2b183ab0ae60dbc307473b9f1a37dc39d835b10222104436825b096a34ba39dcf8d0f4a04d439d82e912f2279443d899e92f304d46148a63135e21ee2e68c9a8f4b1cec174896b12b225b42e68fc08e773e341448d97085a00a401983e11c4a16e41b384b506b60e74301905b02b21684083810303051cd626984d70e6a13243d2897915222a3c43d8a851516172c60c89f106063b2c39d89bb03d60c342f18c6311b9306654885cb03ea1cec1748cb88e771cec54847a58502292420e8a4b0f4a291239ac73514e21cd44b784d309ae132460c886e98c70ef43a9825b06de1af41974c1998c60c0c60c4c63826a30641748c63140233f62e58c5098c704d46148abf0b96178c3aa875f0d661b54766836f075130a609a90991f8130666cb842d07c20f4c2a182410f5304d484c8f128e77365c631846119fa3afa39ac4d309ae3ef426384c90e6a0c0c6cb842d18c600cc01183e107a6051c2a1864d04820ac42398107077a0dbc1ae85c10b921cec43888731cd221b239dc13518320c9435d875f0bc630a239ac281083a1ea41748fc505021cd44f48a7514ce29b40fa8cdf1e561cea39ac73514c6279453785cb1f811cd609a82810b9a3f2c2ba8cdf0e6a1cdc722877b214217ec1b790e9133e3f044d74fcb94d23f044f547a9850210746cb842d18c600cc01183e107a611840a385430c9a0ac423981070f523f167e288708f5304d460c87a9185329d42ba8a6c8f5304d47e5857514c61ea44f24c19983230a40d18bbe9f9704d453487a913d53f1643987a510d93f060fa8cb89f7b0a047de4d978896365a7dec41d12e625c43d2896c9f4f0d641dc4fa1871618342648f9f8b7238a27cec44b08593e361cc8f8b8bbe18327c1c5c70bc93dde2749125206922a6274904c914f229c45688a90aea41b277acef50efd3d6e0ce8f9c8fff1ffc3064f3386260e5c1b24f2d88f2)))) (q (q (q (ReplayFast.packedGroup 6 0x3a0c2e3831314ce371c6b0884d004200d414883f3112535867de876b0e3235826e3ce830b8e3ef43b5871906260dac6b0c18714be2a0c53a4c4d804200d41f940ab815630a667e818f07323e3486a841b8b1e1402055c0ab07ca30a42e3882f08363a4c626441b989e3afc6c9841b0ea930a626e83131496171c5218c4f1482139c2e585e30ea61d5c38b8dff0bf21554523482f8bda3582055c313015620bc010884d030e30a22f2cfa10d760c7c2d685a90bc930a62e38dc71d2630a45394dc7989e3afc3aa8715121e2a0c6c9ca5d0ae22492541c479211d243e5328571124d20be26e8021109a061c52585cb0b8e3afc62787550ea61d5c52086b30e2a37fc52184e70e2e12f42fc85b10aaa0c7c41789368fd3139c48740ab8626364c05585370a6a3fbc3ebc0650fad02ae1898d930fd213740558543006a09042189021044200d419384ff096a103475185c906920cf42f187550e0e3b946368dab1b62368c6cc85b1062201a40e8808d078e12a424a8153026e3dea3f4c4dd150614dc29a87e91fdd2a0e26e854320420dbc5418dc7148238f47494dc7a072171c626470b8e1a1c2c35d875d1b8d40e62f785ed150140b62e885cd13714086770825106320d9262ec30d0ba20cba542c5bd0a6e2132541cc5d15122a0c2ba8a849cab0bbc1d44c5d8e8a2a2254fca3315822af454f8c5d15712a3e25a8a931caa2a3a80fc45f01bd3a8e018848d1d4540767e683649b270244016884c93a331b46978b731ade33446348d929337172c2e885cd13a1262e4cd84e713153bee76b84e31df536762f785ed131512fe2878d9d097d405e805898f09c62612805c4e909ce25fa803c5c318993fee1b3836901263f327fcc09101260da27f9c0fb1eb93fbe7e68037032221327f3c50d1b0d3f3618c831b006d3f2e65983a719fd3d6e1b48367012616e47ad4e4f8b8e393a7cfcf9f1e013f161c583ba9f7b17bc2f68ab29f431d7c8034f7f85aa0a5a7adc38b1c8e0da4795c2e10c153c0e1b285650b813c061c5860c9d9b0f4c2164ea3863214dc2e04e9394e615c44974e9180d23a8a2b0c52f0aea15848364e8394e215c44964215842a0ef2734c4e913e938e6185831e9c6b440c2fd4e25848a0c7a710c4ed1591380627483fa9bab08cc1284d618bd617bc55a4cfd86260e641b34cfb86260e641b24cdf848a15ea635c5d11f0526662f789988be71b3c1d741af83ea17cc0d74c1f85420c924a9c3d30861212e42585a30b5a429a35ac09709b21ad45388c6b1d62115c225895320021ad45328cdf1f72183c2e4836f183e279a66fc6b518d6297435a8a7318d63ac422b844b0d6a107480089e709ce3afc3b9875706ea1c5c18989b2972f37546f38413172d337674985e892a731ac4a945f38b8e19d433c8e450be616b41904ca3849e093401b487b88fa12ea399c3750bf91ad66358eb10d6a3ee42dc809709ba10c475883d307c200cc22b844b01b60674399887b06d51cce01a884c8d6b1ccc4b8809709ba31ac758845708961ad480080db086200cc06e883d07a60f8443d46b58e6610742e386b4986b13b42738a9e90f7150c428c2ad0b41213e189885102360daa426c36b06ce0b7c14b473398d6220c399484b8b8630d2399cc6b012e21ec758873309b23ee422b860f06de172426e841d183e213c42687f110951cce43d809709ba212420e887310da1ccc7304c938b861792545c0db033921ee0cf8c6b1d6210c406d803307c20f4c0ce8c9310f63ee46cb85b9151521ee0cf80db01ba00cc41e83d307c221ea649c4310066067c75880db033a00d406e829719263ee42dc836a992710c401a8eb101ba0a5c01980db107931ee2de836498d7135404b47338aea1d543a987331bfe337c8368eef05020dbc81c884098c7172c628c5cd14dd30a62f68c4c93e30c4c1ca83648e2f139c38b877920361ce672f81872041025e04b88830e71224e4f8829691073ac4218844b08ae400411e473991061ce44ee488391063e344498739012e3ac421884571f720f841e9860f0b92150c1b782411b2e0ba47bf89bd183f365c60cc2e90c4f189c2f14883812e1ce4449841d08620f841e9823d0a86220c1208a4914963afc3aa86b30e2a0c7c2d88a41216e290a589c57316130ba42d04b0785d2365a579ce391d7d2a36189836c94fb11f453e489392ca1ce639c809711263ac421884db01b63ee46cb803307c20f4c2dc819d15171e1c2a14a0189b626524ffc477153126560ce836a91271ce4449809707163c0c30748938e723e3404b8eb10862157c06d8d970066008c1f083d30a8605641ad8085096a0ab40c08f8d01b63ee40ac85b9028e060c0d9836a8e73224c39c899509b621ba4f8c53719b9265604b8739083a29cc52e8a651cee29c239cc0970e72254c441c42f09b63ac421880dd01b6220a3a0c36f03d6417239cc9950e821ce45338097083a297c74184e70e321df453689d38aea174c2fc473993e2025c20e8a5908f2171453187390aea274c64049f1812e107473b843107c20f4c2a182411d7e1d543998a5b1dca15d466f89d38e8a0c2c81e47418e8226564ca8a74933311e439d499594d2265420e8a6f1cc21d5438a8df514ad265604b8a6092f30c34584495b9b2e3ac23a0c097083a25c44b585cb0e8225a2449c0971126254e11e84309127) (ReplayFast.packedGroup 6 0x1cd47f589b6939f0f4c01b49c787a6365c21541bb842206ea1e0c4310a6a0f4c2a141bb814606e40dd83bb0782135c05585330c56150c14a83610b36417c0de823d00be06a24e0c021006a06a20ddc0a3037202ac299854306b206ec1de8fc90b36408c11e83f300be06f425a8c708e97043c0a741bb8156135c31585330a86028c1b0835d037a017c0dd81a88c5714cc2b5856f0b160f5611e842a83730c0c15e40a3939e06e4051912107823fcc64240a3955a273c0db8ecb0372356426e80a30a66150c02d902f07e615bc1ea833186ba2392052c4411be1028e4e781b71d9606e45568d590762137426d80ab014a0adc1ae80a307e606ee2f083d68147273c0dc81b7155a356426d80ab014606ec26e84d71642023c2a1852d0a6a12d441780ab1d960ec41c3826f06de2e7c1d2819f02fe05242068c2f138e4004230862b1572266c2f187530eba1af43938a6912e6143c1988c368c5720bc5cf862b153e2a8454788d519f2264c88689710eee1d2c18e8b108c5720bc0cf8773133606ac75f8a770ea630dc18e862b0c4611e423b89c0986f312461b8c2718762c4402681c704e63b724e3c4ff02920dbc5cf85731ec6271c55c8a6714be314c61a8d89173632ac6768f671a9d30be64b8c2e938f13fc3a2899b0bc61d4c35e8a6918a625cc64b8331863a188c19889c708fa272a64bcb4719fe33d46598f67192d35661b383bd0b7a0c0c07d8f5d0a852ab64e781b71d9606e40dd84dd09b62c84771836b06d20e24869831b02b1273e26e89ce953330d454c84e91559354e6ac8b550826356a67cce510bfa30d454c4cef93d20dd44da49cf8372136c25a81b703762c8467c835b02fe0c4c19d836693132b1446349579ca21d0c4e748a78bd2266c3aa87530d6637fc35e8323114e06ac4ab8e4b132d06ae3a2877309ae26240d54c8589b602ac299854300b209440db8e2e988707940bf4b9f8b8e310a550c78915412d9617385969223116420449039b1633bc6a98b9f0eb232123c6c4a90f1922ee07d90f08fd322ec12287e9122122b645682ef120529f66768dc5074e36224ffcb651aee104c6bf499394fa27fa0d5c1ab132543fe2a38fd2957313fc55c5017892629da4c5d01712d526264c584e70aea262280fc35b062612d41eb834302fd18ae2e5862b1d7d07a60c78397040a055e0ab81e899f306ec0dc8184917b0d6c19e90e909fe063c80f48bb917a139c45d4b3d807a01f2562cac5167a33e467850f789d2139c52650f585de0aa213dc24504f543c664085a0a1db12d40c24f2d8b863cb218ac31521d943be0f28182a0b705540bf4c818192032c2cb494d8b8632024a3c94d128e138c4a14ac5958a416a876c317006d4396227847294f301ac87a4a7794ee29e2871cd2f1a0a09d45b949fda20a26d24fdc9fd0aea27ea836c4730b412b1613c8273169122ce23e84ed1cb122c645884e7116523a65fc8d6f1b5636b4073843711d12ae65628ac08bff17fc8368aaf09ce2ae253fcb730d322fe24e7c5d3139d29e653c84ed14fd416e68f8cf916b91de61fd89e88d7f1afc3bc411f823a047c2e0420f841e383a474c42320e6027a472c5e10b8123662738a5e8bf3236447488e508f213b42fc4f3391e6096c55c4c738bc63afc628461789ae31cc299828f0ad615bc22b842b1e6616242cd858d06b60ae40db81b903762c841b4861702f93cce014828f06263ccc1b2839520b6166c05182b8a1af0dd43a250d3896a05fa639c4d7051e14cc2b7856b08ae02542158029051e31cc7cc8369031e163406f4f99870e3e62639c0a306020ae2638ce9902fd2c566398b15082a31c2550c5d31541434606480c70745433e206845ea19b11bc238905aa18f0e6486a50c58bd617b454850c386ea0ea24fac47908ee27d285bcecf08d53aee1778cfe8bf3175475d85f894fb11e453e4f2b87363cac1b24efd8b863bf2856c735135d4266276893ea12f13b439c4ebb9d7612ba341c7050d051ce63aa87530e2a37fc39c84bca1230d841ab508f9d9e119a83bc0f508d141ce36b863a92f317444bc4e399c720d9a837c30b06cd41ae2748a4c9e9b139c7a64e6989ce39a2831c25b0a95416622a8500a0a33a1c2044ff58b9e3fd2822c0db08e5410e06e82e12151313e2e18c4ea07b115475848e3848a238a810c925135a15ec12288cca0330ce41b24fef806200d42464ea3806a3a8a7adc0cb0a0d02ae26b80aa9dcf1cf43bb85f89c7b0e2c7ad4e0588aa10b2701c30d1c9d371e1178f7e9b273b5c52b4d6189c21832635c5b90c1502ae635897118d613740558d9d188615e482c895098d702ac7028c6b1f7a297c23c8e830b8e29c44da830d1c0629b2635cd611b2629744d685ed18d535862f78e3d1ac217446e34e3d8bde171c39e8c6b0eaa39844d84a858ba22a12702c4dd14920a4481c8c6b1351371e23c85c7061a178c3aa86b30e0e1d2c18f84ab0a5a3b9a6b0c9b30ae2241a542d01909552666330861a8523291c2b88920815702ac26e8c43052233f40c38f8d09c225944b485791b3a38146b0429189ba02ac148896b188615e46ce83130ed61c644b485791b8e26640c383e5150a38b42a145798af225ba6e3ca8312e50a4626e8964815702ac26e8a491f7a3a0c2e3829119fa061c3b587191f1a138452f8d6188f212f2148c4dd1492)) (q (ReplayFast.packedGroup 6 0x150c04990850c2e025c2cf859b0b7a16d429a89e9035605043f9835303223eba0d5ca7514ce297c27389fc80531504014419189fe433a014c18f0c2e135c04b80a30576136c8428e3100361f8c14c81bb033e14f47e484b5005224bc45e413d84ee1a62050c5371381006e00d84db09ae063c14c80a3033e185c09e8097096a13fc5fc8dab1b3236c402380a1078e1104631863b0bc61b5c3aa84210e2a12e464e81b319a2071c60290f71b25025e81e8096827b063c00d84db0146067c25a854105320aec15e90851f9200a65b98d0514fe09d4697401b803606ec1ad832709b6135c0c78299014600a409e85350a86090425a897309fe314452b85e91dca29a43a9875d0b623c4c387872714c2138c2888c091fb612ba09ec1bb005227ac3f3835b0626006c0c780a3028225d41208191027a25cc1b38741037900a60c7861703760d6c18988ad0036136c26b8b9f0532028c39c862700520f0c29a8543048212d427f8c730d6a07a43aa88510e0e11d42db83db0f9e0ae40d5812d036a12541b38a771c7d06ae26b84db09fe31cc3aa870711d242143ae87270ea6172c4178313033e08ac49e81ab03660d8453e831309b6135c0d9836106ae05240b28b57130e17dc1d385f9197e09dc59b49878e8a2dfc69b8dbf089243fa49ed0f70ee60e9c28848e9a02e3762115c4ff1af236245f98d23187629dc043804700d608ac050863f0c3204c44c547cf8b3e166c22f8f1c8c4f1ce42e5818f0c2e06ec1ad83130036136c26b80a30c4e090425a87cf0a7e17042468e19032206ae1b381bd06de07ac82e81aa8f9f0c4c1a1833d06ce06d40d9819102fe01bc4ba462786260aec15e85430282421417485b500e2442c3134739831e185c0dd835b0626006c26d84d70532028c3e78ebf0eba1c9c49e89750a6a150c25a84ff0d6a214423a83db0e72278c73488e907f637ac60487730a1e0714169806d008e1e02428c3130b820f8c19e840f08b61134428836492eb0c4c4568ca3028124f675f875d0e4e0c4c0c8813d06ce06f41b781eb0e8a23a44fd4141862622b415d8543051a42142dd85b5028200dc0c8813d1e810506189814100c605d40b290910379006e71881bb09ae063c30b801b125f0d6c18984db00460f5c19e8367036a06cc80f87651c1e0c14878401b87e610c400d824f09ae14f445ec48d117923a67348510917b063c05182bd060a0aec14481bb06b60c4c45684db09ae17042cf859b081a22f239cc7550e0e124c4f789ed09ce1ce2471c4e91db523662738926916315c44f348ad8122024c1b547e987aa16823bccd5f1ade0a745fc4719812a273a38bc1e706cd17fe2ff8d5717e60a7c67f462b83d606f22ffc5ff05360a845f645ff97be0a7467b45fb8186033c18443d581ba1c5a107c2d505b615aa0c7c20f031e06cc0dd84db09ae1c6405581eb0bf629d41aa85a10ae627a41ea836f21d233ba1eacef50bfd083e26d80ab0a66063c0d984db09ae06ec31582931c9217ec1ea90230ae617a43af86d503d642143bc820f04821fa41d783ab115a0dbc8378ee48fd317a43af86d507f6435c3a2836f06ce0c2c1898ee511623b5447d420f8bd21d7c36a81eb0a86083c3f488d71daa24ba3f4c3fb21ae1d141b7836706260d6c56288b0841f015410747798bd21d5435989eb0ef225643a287e906de38e23bec0c72089063e38c84db015617ec26b80a30c560f5414990230b32063c38c84db0156135c2fd83d50a66150c26e83e52046166431584ff0ae6238c2a881bb0146067c46c8361037a017c0d483c3096a23a46828bf9054235ba0c7c77d127a01740c781bc91c7136c05584d70e3217ec1ea90230b321c6426d80ab09ae18ac14989750bf6028c27f81e911c624f631580930efa006c029810b01bd238e4ba83130e32136c05584d70c56168427f8573037614cc26e80a30a860f9446c833d06c20f5c0de81410351236625a88d913d6235c4b9892f048a3aea46cc8e313d2299c46c8a7c91c73afc1fd87450eaa29dc38384ab092627d423b8fcb12fe238c49e497583760d6a4abcfe71999229e06c8e7e8efb3b8431547198376135c26d80ab0e3218ac16a830901963b84011842b0e47166c81147198a66150c2cd90230ad60f4c16a842b0e2f032c18441bb89b613740dd4709808e2e720ddc211037517ee2c58d97204512fe06480dd20d90dee0188fe0837706ec051837b0606448415c83bd04d20d840de816f025a05cc1c2836f0376185c12084bf14ea266c2f187550e0e229c2d8849512fa0c344df44bf81460e141c4836f09ae185c0dd8241033e12fc1b7854114ce17ec3cc859911b219f66048b9b1bb22e246f945fb8606400433e85fb0a0919f646a867d09ce2e6c6a782771b1119f65598aaf139215d412d8d508bf711345508a8f13262a7c24a870919f112fe2e58ebf0eaa1d4c3838dff0bf606ac45385b1061a12544dc857513750dee055853309ae06ec12080a3033e18ac770822f00ba06f40c3836106c60eec1de83590b3e166c82f841d0caa0dec53a899b0bc61d5438a84bf131e1cd44e544bf9fd6292a1bdc359074a1c5c5338a5f09ce406c25f89b50e321c543be872312ae14441bd80f303f219f431e84b518a62014604471786b23afc3aa87570d661c544ba8717204225a24bac9b712ea3fac4c349b7a042) (ReplayFast.packedGroup 6 0x39b604581c3059209d47d98e6d1bb60c9c21d843d175e2ec45de8bbf1fc30ec45934fdd89523b4a7ebc1d1038e2e845d2815f1ba62bba77cc43b1df12d4e0f3860716a614227e8c59f17593e6e037810101bd3dee0e282c50e513dd604582cb1d513d9e21c84371ec72ed47aece1d176d3c9616182c9175a3c945d54f5988a2181c28e85069cf3097c73c80809e7b09d45d7833f17513cae1eb90409e5301cc55a807b174e00e41168041006e0f5c5d94f0d8b362efa6c9cd931741374e75d806d175a03d413c803f00fe18bc7458f0d17520b0c1118e3904be2efc193845d08ae2ef45db907503a207346e98ba09e1b3aec5d680f504f200fc03f86370d5e18bc7448ee5177e117422b8bbd176e273c2548ba11deb058c5dd4ee5975a09e407a82c7210a0bd4771c29b17553b7607f905715de3aec13c803f1d993b6e1d88bae9da705645d04ecd81de01fa762c0f508d93aee20a8ea79d6a2bba354c29b1eb11a8619f8bae844b1574160808b044a0a6c3508ea70d961aa43248c1b06f20bda75cc2cd218137b619c8bae9b8b022c6f6460597560d845d1423380c206fc0e381c5038607045de8bb117422e8c227851d00e2024409085070a023a6430284cb068a08cc6e24eb582ea2eba740c27304ee2e9c5778e7f9cd23d945dc4e699c7239465778e4b977638fe0bd8bae9c7303d416882771c33105457346938d262e826f9cdd5175d37ae8428baa9bb32ebc0b48bba9bab05845d281c11ba73a645d14dc587ae00da6c9c165175d303e2a383c5088e101a5c2cc0f170a10546e94c0f8822104c5ca4bc5978a303a4e0c0ef1e7a27ea11cc2391381362e22d8f45006a10226bcc10f0c392f460458bd09ab31124394405780ae051a234cd5908d135864fd855d1ab31bf437984229aaf017c0a34d51a09e01f269bcecf08d1321e84290830575306e166904a802b00542004c1386d6077c1b24c0d8a4e0d52605c47d09592ff62618abe87cf0f9c6064b4398262d0a5e8c2cb0c392f3e84e8c0a97932f3c64381a518352cee071908c95f3024c0488f9a95ef06945e84af597922ff214fcaf7053e2bd414d8af8853f0a7414f8b3a96a7134c2834b39812602441cc8a8c8edb1db47948bcc95ef2bdc59c82a116a533e667b828d203933de01b819b1ff533be2998033051e0c6c8048f8506d6115c0cd842a9997024c04a8f8498eb0fc463a44ef851e13bc655c2bb194703ec7474321862204bc19043cfa10a0f3c2b54c9d899a385264bc6ab05f108a61118229063d0fa61f48630991b40040554c8b851e40ea543c0ef0e8122364468135150d3216379842098f7176c831427b9d8a09ea638c1db03aa3e7a62dc363163e3c0a629c30d0bb6096c712854b0e5a1ac20ddc45d03751c5e0f0871698a307240e081cd18b531260338c48966b03b407880f516693126034806d162d07fe28681fe987703bc0758cca986f019c07682c101810bce55a827905e530be241831303363c32564c4e71591307e2e784e31c752fce26984db033904f6027813c978b307c5f98bc4984f024c17083da983f069c5e24bc3834e06845e14ae7888e2b9a60ec0e300fd305e226840e836b06d43064c13a20242d25eac5c50e792f1e5e381a503422f525e3cbc7034e32325fecbfd17692f4e5e98ba8981b2eec60b81a3184d301660881a318412ff661181a318252f4e60681a318392f165e981a117892fce0d28c8a97db014c6ea4ab5807e2ad25cec03f00f91ab634086ac96af09bc13583411cc52c4608b818a957f115486c42f38d560bca55cc2c51d012ad613c807a955b00ec03e4aa188963b3236fc1c31da6053200bc6df0c89004600880171ce52a7e1e790830a85143e224843d0a1d2a3e034806b066527d619989f500d23dea53fc2e504dd27f627185108c5318a461549798b8e25e24fdc43708d127d61978333039e053a4f7c45508551dee6cb858b0ad1186e398877a809b0f1c026861a8c97019c32549ed9cc609b23dbc7b70812414401a834104d9278e04982dd01bd273e21f83cb0801272e08881c1031526fe0e88f748ecf20147ee8766936f1474872499381fa112c74780230855263e299856a930f16242b5497584b6153a376c7070dd924f61b78d608903043c24084ae84bb09742a5492f8ace10b2474c13521410dfe363837e917b03ac0fc8eb500f921462de85b506a51fce5a4854716d91f9e2c490228fc740241478c7a814b1384052404581ce011230ec0690c391f3e0e28fd68ec3070c3a54741882e010403e473997fa10547118761002a00147e8469980a6395a33ec4db0155189e31385f38be20a9484085f28c4f1cf43a486cf1c8a307c1d743018a1e40cc72842fb86020bec06f45f987160ef41808e3c87e7017c1f943db820e3ae2115c60b05c23cac1b48127033907a62c7900e83770b6c83341b587260e4406f41ab843a0ef20c8c1f50a21063e6d884a91b45060e19e85c082832a9455f84e3156904f607b8eae81ab033c06a40a38cd218c204bc44b08e5006e26e801a805312d40c1401b89b6135c0c780a300520af412782b9210a006c14c819f0c2e29d425a84ff153236246a78c09027a2e6c7078f6521e100a626d801b09ae025c53a80850052028c0cf859f096a13fc54c867c812f06ec26d84d70052063c17e830505d2006c3f180a30576))) (q (q (ReplayFast.packedGroup 6 0xf6c5d48bef175e0cac5d88b53176a111c0e480b7011201a475e871d0cde151c013837c97df2d4c7cb8bb48cdf2d4c5da844707b62ea42a38dd91742072404480b7021a0c9c30e8b53176a37645d0810d004a00ac01380e10b3a037c5dc844f08962ef45f78bb687b700c41ed816d8d4205b45d643db830e0f6c018866f1ed10f6e5a98bb51bb22e84012802b0062009c21a8447088a10e45df8bbd17720b941ed8f3b04e2037c18b810302562bbc24583811cb941063038e5c9f2f111c7b4cdd9174202240e4810d016e1872792c2d905be2eb45d586a104ee371273fcdd91742009401580271f2e04245d88f1b06562ea2728c0411382382c5db4bcd86c22eaa5a9c033081901fe03f800704bd19be193826c850719bc364869f0cd61a3c113832b0506097c1778f6895cf167482842578d42151c12b8e7f174d1e1e75d8ae715dd19c622a8bb68c330094015802701c2167406f84511771109620a8e50816f02dc15f80b9806209aa05bc2bf004a00ac018802717520b0c1648bad175602dc05c8f1d052d02e65d482cf176202dc1688bbf01722d4c5de40b997520b245d582d1177e159c5db8551059e2ec41b08ba3017e043401984b9179a19c437c8425079643745da40b797520b445df8457176e116c5da83cb08ba2ef40128f2517720b245d582c3175a0b3c5d880bf017202dc0868033003e00ac7e68361174612e45e6866b0ce21be4212871f0aa22ecc3c38ba70446186401f8fc915dd3c961688bbf004e114479250218c1216d42b44dd583a6375419d8bb0a03718cc3a05017806a10327c9c1c71df13d8e2ae8baa9e7b0e8c2c2c5f50b091a4616884a90a8e1a4277fc43d088e110c5dc8bb5176e02543b143818bea2e940e1832701c2030c5d682e5004e01dc0858baf06722ec481083a707021b143198ea7a0fe41026c5c1cf00d216747538eff0c5e18cc32d814d001a3a345df8d8b176a10e46f5cf751bd53bfe2ce874117660f5c03e84151deb10345da4ea7807e420c5d34e8d887a0b4c7544e7b9762073c5d081c502c22e926c9c54708052d8e5b18d5983a2071c5d08ef517492d8e20a859d088e01b4166808b01821ca43288e230c5e1bac5b185471752420c3e18ba7064e00fc03f901b174212a400a89be96c7022c166844700da167432886eb0e5218bc20a8eff0ea10a6e045829b1cdd2ad673a87968d4f3c345d6459d81de03cc2ce4027804e2ed406d840e83b3102c5d940278d4e2ee40138ba900d606fc0ec8ba103c607740f281d717622e8c5de8ba5059e02240798ab515de105477c4ab583b2364a3b8c4111f2507663538bb90872009c5d481bf03b22e94079877109522ef40f381e117622e8c82382cf065641723b8c6a7177207645d2843901e61ce472841d98d4e2ee421c802717523ad40ea81db03b22bbc5d18bbd176203bc25487708f6f11143db8bb48d4f39440138ba900d606fc3538bb103b2077c0f38ba517462ef40758089156a2ed43db859f0a062eb45d982c304ee010433647b7889211045df87b7176d2ad63538bb103be2e8c04481e7177a078c5d08027175206fc22284a914f23f42353c6a71fa11ede1ec90dc8d4f1edc5d081d7174a03ac0ee8ba3011207945de8027175209dc0138ba9059e01ac0df859916c62efc6ac86a68f6f009c5d487b704ee3f423dbc027175206fc6ed80ed1fa11e7631780808d4303c4076859d9d4e2e9211bc0ed1569009e7288e8d004e075c5d280eb00ce07945de81e317621edc0df80d900f618dc31986af046e09c46fb822d17562e9c3ce8f75175a112421d8bbf0b3a2ee211bc6a1004d053e83f8ba6804f392c5d0802701b209ac5d281d903aa08dc11a836c804f2bbc3db80eb1cf62efc840822d046a2e9c5d5803f00f618bc31b865b0d5e009c5d8879d202d009e0df81df004e411c0a74e7b95de3d8c73d8e8d807e41145d34e7b8f6e418c07581bf1d1a01ec0068e7a9d1b019c3db81bf01d6418c746866d17460b4c0ef8bb08f6f392c0df80d915de41fc842826f174e41bc5d5832704f23cf45df808b059a2eb45d08baf0672167c3db8bb9174a3d9c07781d5208e1872840c0d904d541be5d38279202d3d8e22384431ec5418e19380d904dd1ede06c87b7064e09ba828c59f17711ede57780eb1762036c8228ba704f22eb45d7859b177e41443db8bb4a0a306fc169844720a212a45de81e11746411c82ec0890c3941460a8904b811637aa822c0d920fd410655a8ba6a06737dc0458baa9eb316745d64e6d9ce6193e39480070c9d38fe71f8aee804f08d45d5822d174e00d4016802721ba2ed42548bbd1776117470d860703ce39b47a88f59021540be0f18158a0430b141698bad177e04242288f1aa03f05345dd81c302f22e9280dc2d7210609bc79e8ba69e8704147a150178b362eb2132c3a70401004e0e780690656405c7548eb30d1e004c1325017801a003c883500f85c639a45d4469184ca1a4486542b5856a0a6c13c889a9fe73af436483271fb10d1e0e181c517420d1c5d84ef38a160802736c10917723d9c070810115de04245dc8105174a39b45d480c91de62ed47f9826a9de704145d2810115de070c045806702122ee407080cb018e105439c84a9173a2ef431786390c661ca43828f75059a2ec45df86071de6141a7f9c035019610227f3ce1d1769) (ReplayFast.packedGroup 6 0x117409c8ba30066273c09dc13b176d02e60088bbf01722ea40588bbd004a00ac0098ba51d6a06ec57782771759004e0a98011177e095c0588bbd0252052c6ec8ba1016e04340e18e96802302c45de81530252052c09c8ba316a62ed46ec8ba1016e0434012802b004e064c5d68f49177200445d281c30e722bbc7cd8455176e023474b40118022054c0588bbd004a04e45d18193175a3d245dc814b1bb22e8405c8ba9025202dc5a98bb50a8e004c5d8802b1d6a419c1da8ebb15de11541ea840504ea2edc3748ba70e3a0ab47b185808023054c0588bbd004a04e45d18193175a3d245dc8b53176a02e45d485470252052c6ec8ba1016e00440e18ba51d6a1e1a0c9cb53176a02e45d4854701622ef40a98129029637645d080b7004a00ac740801103862e9475a8f3915de38e45dc4153829602e45d48b53176a37645d080b70326054c1be8bbf0a8e004c5d882d905be2eb45d58e81201e20245dc86950dd641e46078bb71c0e2eca0a9c0dd029602e45d480b1177a2d4c5da8dd917420434059859d0d422ee45d68e7f05b60b540a98bbf1756198c2a38ab486fb052c05c8ba91bb22e8405b810d05ce0b845d88bab039e0cac7974193829602e45d480b1177a04e45d18dd9174202dc08684cd176e02340c9837d177e0b9c5d881cf1e210df60c98139174602c45de84cd176e12dc0a580b917522d4c5da8dd9174202dc2a380131e422ec42ae82df1755064e06e814b01622ef46ec8ba1021a02cc2ce86a117722eb473f82db05aa054c5df8bab0cba1bcc30c414b81722ea40588bbd16a62ed40138bbb02961674350812917722eb406e851d1cfe0b6c16a8501177e2eac2a387970d0e18620a5cb53176a37645d08bbb01722ea40588bbd02722e8c086802500560f6c0e181cf02962e945d88eb50a3e0df45778283177e2edc2a383cb03263ce45dc87510dce388c80f8bae8327147c06480dd1ea238541c8819318c10f6e05c8ba916a62ed43348bb107b60b6416f82e7175a2eac5df808b044e151c74090ea87b70f6c12b8433177d0f6e6ec8ba101722ea43278baf064e19a45d88b53176a2eec0588bbd00d202dc0138ea90ca218cc365866f0d1a0f6c5d68fe107623cf45df43db84ee0f6a346c0b9175204e45d180b71b8a2f32337c25b07fa020471f464f9bb22e8405b810d0c9d19a66ec8ba101722ea405b810d0656193e3278bbf04ae1872327cdd9174202dc086861d08672d4c5da80b91752151c3fa40b981622ef405c82dd17560b945df808b016e0b5c5d686a11bb22e8403482e31762073c32886f90c321ca433d80dd004e10cc5d283a7039e3bcc280461982722e8c5a98bb5096e13343ba8bb6886702e416e8bab011602dc16b8bad0d4237645d0806905c62ec40e786510df20b945df80dd01622ef409c8ba316a62ed45dd851f050638545db84b70ee90df622e86071ea10a0e22a8c9c82db115409dc4cd085504a6012802b004e03842ce80df089e2ee2058c0b1175204a417180b8825302c45d4803102da2ec40948b53176a04346ec8ba1027626fc32f80b11752074425481391746049c03480b700623acc7ba8bab05ba095c1388bbf06a2177c2fb880282532d4c5da810d1bb22e8409d89bf0cbe02c45d481d100d237ac09c8ba302521a845d682d716ad04ee0588ba9064e00c413640b196a62ed41be8bbf0a8e37645d084a902722e8c05b813b011602c45d5801306c22ec209dc283175a2b9c09d437d85062eb46ec8ba103a22d4c5da84a9016e043416d86191d2e095e09c8ba30066095a141cdd9174207445a98bb5095202dc08686a105062bbc75a8ba51d2e022c5d5813917462d4c5da8dd9174204341b08bb1065626fc7a98fd885071a846ec8ba103a22d4c5da84a902722e8c05b803304ee00442a38bbf0276095e045808d17562edc22b8567033610ca09dcdd9174202dc0e88b53176a12a40868e9680233fa4008840682732d4c5da8dd9174202dc044837d175a1a8409c8bbd088a1e3209cc139177e2d4c5da813b087206362cc8bb8827704e45df82571762181c015837d175a04ec01280270d420a0c06f8dd9174207240448069016e04343248669031a12dc72e43db82f62bba12bc37d175a0f6c5d48dd917420cac12b437d82722efc1ed8ba91bb22e840e4808916a62ed405b810d004a00ac01382db0c320a0c06f8109177210e45d7878d0c3a2ef4193832b1fc22ec2141c139177e37645d081c901122d4c5da8069016e10d422b845d08a219445db8bbd17721bac1e584a9084a100212bc13b0d420f6c5d48f6916a62ed46ec8ba1004a00ac01384350872037c5dc810320ae2bbc6348ba482771a8409c8bbf07b62ea46ec8ba103922d4c5da80b7021a00cc01380dd05ce0b845d88bab06560a0c7b4818d088a10fc25b8bbd176e10cc2ca850882730f6c5d48dd9174207240448b53176a02dc2a38447027204ec5d686a104ae2fbc577832b1e4a2ec209dc13901ba2d4c5da83db175237645d081c9021a009c16a82d917562ec4113832b0d221dbc5f78bbd17761a342ce8669177204ec0c6413996a62ed41ed8ba90a8e37645d0810d004a00ac013813901c2167406f8bb9089e112c5de876d176d04e65a98bb5088e0f6c5d48dd9174207240448069016e3af473a837d175a3a0412b81390c9e2bba1becdd91742)) (q (ReplayFast.packedGroup 6 0xb0c13b86a100ce01cc058c7290f3901ce7258aef082a02fc01c8ba9058609dc3508e79039e0b5201cc0bf00e60b9458480391e4e2ed201cc07305ba0b9401c80b1176e263c55040b180e60b745d582e5177e00e422382e3176202fc3508e4b15de019c2a08225174d00e67258aef1766104c03982dd175602fc17480390f620ad45d340399c962bbc03982dd17560b8c5d88039174a2ebc0bc8bba80e701cc05f8e4b15de009c0588bb91d362edc09c814f84f2053a09cc0b1177201cc013841d02722ef422789e301be2eac2cc8bbf0aba16642b687ae827302c45dc80bf0b322eec5df8235058e1a847258aef00ce3f943178ea6816302c45da80bf05d2392c577802720fe2e9c01f8279032618dc3578ee504d604e485e40bf975a02fc0a88ba905ae02c20a8cfd117722eb405f8075004e0ce40a8843d086e2efc5db82db012a037a0a8cbad1e1a2eb40a8825717560b247e88bb90b3a392c5778067067e022c754868f0f2e0c9c19c80bf00ea004401382f3176e025406f82d905362ec2179cbad02a2095c5d582c91fa22ee42ce8e4b15de019c179833f8672095c5d58227175e2eb405f807502a2009c05e8e7b05b20ec406f859b061202545df8299176e157475c433984ae2eac1648e4b15de2ebc7e88bb90b3a2eb405f815100ce10d422c845308b62ef45db8bbf05e637540e88ba085e71574045909e84af392c57782f3175e09d45d38fd1177216745d680bf00ea019c0138f1f04ae150422c845308b60edc1d88bb3177a2edc5df8ba51762105c04682d1038a3be2179cfd1177216745d680bf00ea05440138baf06723c7c179843508b2114c22d8ba7177a2edc5df8223011a439c1688e75067e39ca19ccbaf1fa22ee42ce8bad017e01d40a88e4b15de019c0138bab01160b24404868f1cea0ce43d680df086a116475e8bbd067f37548648ba086732eac045859d1c962bbc03382db05b22efc5d88e7b1d190bce7e88bb9175a02fc03a8e4b15de009c78f854108a62ecc5db804102a502fe2cf8bb502a2392c5778bb90b3a105421c80bf176e1b8478242d5864e37cc5d0429b86563b4a05fc0bf004e025478d8ba917722ed47258aef0b362efc168829b04ea2e9c16a83031ed6390216ac59b177e2ee47258aef05a20a6c13a8ba704ae2eac5b18bbd087216740a88bfd1fa62eca12bc2d521f502fe5da8151017e166c2cf8bbf1772095c6438ba884af0a6421a8e4b15de0b4414d8275174e0ab45d58b63044e095a14dce4b15de167470c40bf82a2166c5df8e4b15de167c5dc84150b3a0f5421a806705362ea48418ba7175e0edc1d88ba5176202fc0e28df717562e743198f748537392c5778415086a0b445d783b707622e945d881c50c422edc22a8bbd170617dc785870284af3ae45de855d0ce1064e20a8ecc82a7105c4e04151a0a2054c2cd8bbf02a22ea42a38bb51c3a2edc221808d00ea0b447258aef00ce009c2ce819305aa3c7c1848459055a2ef45d38275007e2eec3368235838e07445d281631741064e2ce859b177e05445d48547176a38745db8e4b15de2eac0c98e671765064e22183c70aba108c80d86f482a705445d4859b0b3e0bfc5df8bb905a2151c5da859d004e3bfc1d28e4b15de019c0a98e1d08b22edc5de808d1db62ec42fb81d306fe03020a9c07501be00bc2044151804e0b5c85e8151190e0f520a8c7c3210a40ea0a5ce6304d504ee1638ea880ff2ed45d4807f174e04ec7348bbe80ff0b0c036859d086a032c00880271cd22efc22b845d176e2ef404683cb084a356475e87291d5239d431786e508023f74193807f1d3e2bba09dc2c305d2115c5db845d177a1094046859d086a392c577803f1ba6192c0e38ba482730ba45df845d177a01b42ce8435045a08d45d38bab05823f5c14d4039975e00e45d682d70596022c1a380eb064e01cc013833f017e2e845dc813902a22f4482380911e921d8c41d41398212009c21a80651e3500e6165828101160d1c075832700e6019c00882e9027209e45d38ff3045a10d40a5803900fa04ec5d9806102a500e621a8073002200e40208bb302a71c642058bb7087e2ed20a5c62f0d863f6209dc4130f6e2ed47c38bbc82732eb46f68bb1027202445464139868e0c9c350801106263f6436286c90c663a84794834b174104a63e181091772034e5d780bf864e0cfc19c8341066e2e846c58bb0817309dc3508633010102de5d081cf0d2502d629985428163405c1354025838e41d2009cba515de004c0128f5880270194013801305b63cea032c011005a00740178095176e10fc86f8bb4804b02d405e802700e62ea43ac8c6904ee01941938bb101022c9c31a83a50d020804285802480272e945778bad002610d401380df01622ea405b80b907023fb421a80270a0d02e65d883a715de004c05a80bf0ff22e9c1798df71dc502de5d28aef086a009c00986070a0e009c7f640b18026009c6348bb11fda009630384350a0d004e17282e7175231a45d8401180662d4c5da81391746004421a8445087e04ec5de401182722e8c6ec8ba1016e0434012802b004e02c45de814b02a600445df825708ba037c0098bb920ae3d245d280d31759004e05c8013174902e605c815301622ef40948b53176a3ad475d8aef03261bac31c808083272d4c5da8ebb00222efc0588bbd0296) (ReplayFast.packedGroup 6 0x15d42a542dd81161a6a16dc52906a90b561bd878a847f0a5411f42b5887a375a14dc35106a60b8c0a542878b8a405212fc25f1e010a0e23b8cc684e3070c0fd426389ae136c3cc42618bb21c3c39685a484bf0eec1dc81bb0c15095e1ac908a846b16243e44233889610aa112c44120a907660338652831b0a3c67786171e31054e3268b6506c9054608d819c829b053453a414f9d0e10320a6c87309b2135453484a1093e298450984ff14ae173c271847d183e178c3aa87530eba1c5438787271dae12b44fe81a10822312a09dc45721b104e654c8ac0825304a409c8b2d04ea32d209cc27904e62caa094ccaf165209dc65640d3808e03940d18fb50315031614782ba817f16347c840bd80ba014c0c040b9812a115483240b7952a13a455440b183c2416203fce3117e501ce7a2856a80e30c0c1dc4065970a105c5c7403988fa425a013ce1f19bd004e147856e802310ec0e98728801f0b9c834400d81e204ea004c0f31f61001e02d8718800b00140038ba905860b443534007800a001c5d882c500210016013800500123d9c82b4009800a392c0078027021600245db800d1fcd00266ec8ba11c96110c2208008801f00140068bb5004e032c0848bb9086e40c45db400d9bb22e840138e4b0872111c2228bb920ae00265df80131779001600680051752001e6f68027019209ba002c005004e03840048bad00720e9464b8005004e03847258aef00f6003c0018006807300245d68005001a37645d080271c962bbc0388007039207440e18ba3177a2e9482b800f0c5e3a2c01c8bb51c722efc59383271ce22f3201cc0271bb22e840e18ba520ae07445de81c9174600140658e4b15de00e42058e51176500e60138dd91742070c5d2905703a22ef47258aef082e201c5d9400f804e37645d081c3174a415c0e88bbd01c2392c577874101022ecc75d88071769001e0048bad000a37645d0802701c2032c7258aef00ce1ca4754866d14f218bc3478007010209841fe840f17690026002800d00e237645d08027020a2e940e18109177203840658e4b15de019c394866d0c5e01040328080800b00346ec8ba1004e03840658e4b15de019c13b8bad021204145dc8ba5038601c43948ea90c5e1b943a0800f17660024002861d04b61d4401c407181160224302400f804e03840658e4b00e22bba006cdd91742009c07080cb1c962bbc0338bb1039e003c5d68109177201cc5d4832b1f6600345d34073801e00465d68e4b15de04a4013400f8022392c577800f04f209dc0588ba7045a2ea2007c02701c2392c5778dd917422ec40e7800f1bb62ea2007c0111c962bbc007803f174e08b401380c904e1003e6ec8ba11762073c7258aef00ce009c070866d00222ec46ec8ba1004e03240458003001e2eac0398ba7045e02c403f862f1d1602dc3fc8ba8816f0cac12f40b1804e03247258aef04ee09c45d4407f804e0384725807b15dd01ce0088dd917422ec47258aef04f201cc5d4832b0f4101ce8198011976201cc0088ba880eb147c1414011a0960c9c6ec8ba1039e009c07080c91c962bbc03387290c5e02c403a8011175a2ecc0a7807e8163009c0708e4b15de019c5dc905702122e943e78bac802337645d081cf1c962bbc033802701c21ca431780cb018a030c008846100ea2eb40858baf066e0d040588ba71dba00e2058c22d1e5501d672580d315dd01ce1938dd917422ec40e7802701c2032c7258aef00ce376c7d98277174e2eb40848bb9001b0034394861d0c5e0014038c74100fa01965d984150073102c5da400d804e04245dc8dd9174203847258aef001a05342a08e23176618d43a0402780e22ed4032802708b235645de402780e22ed47258aef017e00e45d4827700ca01cc5d081cf1762009c03a904917560b0c35080b10c6e1abc17a86a905322e9c732840880e701cc5dc8071176a02fc01c8ba90586392c57782770022009c0ac8327016218bc745825f000e38742058bb702a62eca058c073177201c45da8e4b15de02fc01c8ba904ee01fc0ec406580e62ee40328071176a02fc01c8ba90586392c57782770d4202c45d98041082e192c0468f5c816301c45da83d100e23bd203fc041082e3b32039c071182e2ed2032c071176a01945df84431eb901960398bbd017e00e45d482c30d42392c57782771bb202dc5d88071176a01d40328e1a80e702fc01c8ba905861a847258aef04ee376405b8bb100e22ed403a8027087611242208bb9177e2edc1738e9a80e301c405e807280e300440138071064e3b4c0a8807280e300e45d48071177201fc7258aef017e09dc16182630d2a1b2c03986a10b322efc30a841317662eec7d98ba704662e940b18ba103a22ef422785851ea101fe2a38599177d01ce05f803917520b0c7258aef04ee1a840338073177e151c22387f51cd901ce0c6807187ea02fc01c8ba90586392c57782770d42009c71c807f082a10e45df80731756024c17080df00e22e840a88783016101ce01c8ba91c962bbc05f82770586105471c8bbf07ea01fc113807317620b9c09c815117423ebc0488ba3039a2ef43038b650172154434e828682a3004401381c903a2070c5d18bbd174a06cc262819c827300e45d4808b0872392c5778415017e0b0c13b86a10163019c058407380722ea4113808b0872392c5778415017e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8560f4860a840f0e2c7fc83bd042a081c0f4841b2152183c2da844f0ef6323220dc38b08363c02512c60b0b721b0a3ebcb1f033a0c6c78140ad81f602b2365c7d70d951e0e3eb87828eeb1f5c3ba47878fae1e1a1bec7d706f906ee3eb81ba828b1f5c0a241838fae060a12fc7d704bd02e63eb80b8817f1f5c05f40078fae001a007c7d7001d288e3eb8cf8943f1f5c67b4a178fae40420dac7d7036928563eb8c2693b31f5c80e42fb8fae0bea0f4c7d703d11c663eb8718934b1f5c7cc48c58fae433218ac7d70629212e3eb8fcc8fc31f5c7fd47df8fae42e23abc7d71e3d1cee3eb90668e4b1f5c82446d18fae2e62315c7d71e39179e3eb8fe28b4f1f5c70d45a38fae390206fc7d701bd00de3eb80368b0f1f5c6fc41ed8b120a3c0f6441b8836182a0f6c1ed0c1114ee27a8f8c8a73138c1a345138e76169c6494257871e095a0f6cfa90a72261a0ccc1990bd6284a057c0af2166016405a4199833217b429d8513143225bc0f6813509ae217a29dc5330a2617b42d185eb0a7616244c39023096a38745768ae9088e421456e82d10a8e161c51b8a23142e1cfc2f186e50eaa364c38383c51c6514ee26981988a2713540cc439d8a66261a1cdc7d70a7507b62f685f112de212c51d41998bde17b451585e703da289c0cc89d90eae1b4439287df05d21684230839b06de0e9c2898f4e87371d5c36885ef03da289c0cc89d9075607d442d84dd073612d4571439b8fae17bc2f68a2b09ba28542f387570da21f7c17485a108c207b4513819913b2168c1cd839d145a270471d812d09c2182481085b51d3615ac07e862a8eaf17bc2d187570bc628b23efc5ef0bda28ac2f381ed033227641d4836f0fbb3ffc7a785b90b6a28941b345e78bde17b42c48a2a83db17bc2f68a2b0b12287c2dc85ef0bda28ac0f6839b05260d920f6c7d7145e17bc3f085e70c1e13e406f80e1143e103c2f68a2b0b6a28a42ef89a50a1606644ec87df0fba136c4c38fed0df2216c6fb9067118a096c56f8ad9159a2b5c56d844703da0b4c7ab45e78fae28bc2f7819913b228b43f085a30bcd28be2f785ed1456287c2da90090332032c184877a943f17bc2f68a2b145e287c27b8faa945f0e6c2ca860a943f17bc51687d70bde06644ec85ed14561f842d185891ffe179e1b7839d01be306437c45398a7227ba0ccc5ed0bde0e2c0cc85e709ea28ac7ff87d70332179c27a85ef0bda28ac27b84f907163fe42dc86c30526037c10e8e428bcf17bc2f385ed1456066450f85b90b6a18047148a25816215a250fc5ef0bce17b48018a2a8bcf06641c58ff909f613f42f387d71c8216241de83550b41179e3eb819909fa13ec270838b1ff217b42d18a311476179c71b4a0192ba278e502813510ad06661c589e31f3e06643eb838b0c1e3fe40f48307042e0ef24f1c5ed0bde3d3c515462b86de0d8431583aa8dc312a437049cb882634f24e0c5a30b5640924dfc477050d080e5978b750a1a2dc20fec203016607f24c6c41319c525d61c58eec916b045c45a440188721002497c4b7085522d625b818a911702cc03e46298c5238ca41ac8351a0120ee1ba9036906b151c683480984f22d42401c4831bf91ffe1b185c08ff317342e888b48f9f0e647ff47b78f6e2f3a3e5c7cb034a068c61247cb800a06845ec47b79792069c0d08bc0891b134c26c848c8f5f014c70780c920fd1eb63d68d85059a35523d6c2c1058e359a3d0c0891d211e7644b888b09da22123cbc43708ce3b3c04e478d8116021c0468bea8f0f051425347838b821dd62458489006d05260a481c318a2074464a4771874e3a523b7c439087a10dc6f1476d887a11b23b1c3fd1b7d1d463c58d570a851d06009845720111ce66fe85c08e5b086408546f988e21682353c3fd15e9028e2c280a30d4d1bb614782b88dd3115c49746e38336122c09546e18c0a1b8c7e146cb81262b92364c0891dd51b1627384e314491b0e1c583648d5311742d04183862a060a0ddc60b03761832353c03d01d601ea350c08b05823aa234ec08b010e2fa234dc0eb01c62f5a34cc28f131d106671986ed08311a5623e84e321e50c5e18b8f408c4b0b140228e9d0c491a4e07f8e9e8d2334146b782731a5d1a3e2978c7a8d1b115c21546878cde05fa338c2c301ea2a1c13b910e8cdf00cc01181468cd338c46ab429b8b7a0a6a2abc1f520990a162ab82848cc721cc0f78a4a859f27744ac81ef10910b2e16782cb1a350c8e84a83228ca7048c81744ad88fa13b425646518b9e11f427191188c9f2a6455b4145827e051401b464d9ff2391a172c5d305c9053626e814c8c97110c60d46378baa20d2310c08b186d186621e9076880b03642024615887e1f2a302c4390ee117960768c3a8bbb038c55645a586060ada2cec03b183916160d089ca8b0303f47ef422b873608aa037c06f0d31125e2e385e4889b170c7d044338b9e1ffa212c0f10f9d10161c8904287b7134c50043d1889a0b6a1dbca1f145e13a4513438181f23f7a1bfc5c30b8e2632058c4cd01610df602e8e5686a30b842b38ffc80cb2e140328dca8697449c6d0414f8b6a16f40a742e385c609ba1a3cec118550c06273830084fb096c13e433f83ea2d0a19cc5dd07fa25d217ac5d508ee12b43888ec680cb01946f242f3826a125a173c08700ce038c6c742e58a5e) (ReplayFast.packedGroup 6 0x15ac2b680950735256612d8a9a91d30bfc1d8829706c920264049113168e09dc67f48099a46202467a48e1968e346420a8d108d57150403242f996a2351c20a8d4c80f703b413b82f90d5601ea3e3cd6d1ad6104c5ae46c58f8e1b123bccfcf04ee34fc2098d468dc31de46368db117f2368c6d686e11b3121e662788e090b30ab46e347ed96822d142088b3e8d8b1fb45a743b794420edc3628a348fdb2d2c2088b4c8f8f1f1c20b84151a751f1e4e58d448f8b00f401d80048db32bf4580841115fd1b1e5af841116c1196607582008a73105c2098c7886970d2c29c865916e11a566d78da90aba357230fc5bd07c512fe25f8d988a7344742088b6a897f2dcc2098da28707104c65342f194121e9452d412f825e26cc1c184db05e1107e297857508650e0e1c1812f108225444d58cd913510e0e26c82f1825e0bc44d489af12a207bc0fb8841135604dc09885e90eaa1c543e287c708ee26c44a6830f09ae26b429c8ff51bea3d7c20f899885e304bc26e85e910821d743af899f135e1f1c3e287270daa07d40c88e53075e145421d88af03a60b1417880c10d8e13544d6902b070512464138135126d0fb666f8814825f04bc1f684bf0ba2178c3aa86b3092225ba25fc4d907da04bc4b785d10bc61d543598491097e04bc2e885e30eba1c9c1f6886f14ca294c0fa89fd09aa2972248c86f11d2291a1f6c12f0c3e0fb42f7869487db17442f187550e0e25bc39a824109220fb426b8a9687db11dc1f68e328d2b135c52e461f825e137452344bf825e279a248c479150a0fb64bc83e50a5a150a1e4c30d1e590dce12d89f48577024c04782ba86e32c845a443298ae2401a114c52f0aea31ea102c93b19be2382097c12f04520814097837103de17442f187530e1e1d6c398885710da0ca443343718ba2178c3ad8731148a281451f83710a5e12fa102c4db04090c6643a887907fa2162102c12f0452081409785d10bc61d5438386b30bda1cd48508241014212d41ad826d1a5e0dc40f78319156e219a1b8ca4504b6232218cc5431b3214b424889788493187c1244205825e0814114c5d10bc61d4c387875b0e6225944b3895d065225b2102c12f0ba2178c3aa86b30bda1cd485082410092135c1e084b50156028409685d10bc61d4c35e830d151e1d5435982291c620d6c102825d96423f2415e42298a860d6c136852d1b3236ac6978979079202341148491022a1b641f6412f89b209742e8812f0bc61d7439384dd106625ac4b3819109c613544b4425d89b204bc39a84dd0ba2178c3aa86b30ea61af41868a8f0ebe1b543ae87270eb61cc42f68f830ae20c644338a51149e1fb4503832104ba06447e08e5303ea0dc41b9851505e209cc21d8e9706650c662f685d1025e3e0c26e85e3061a1d4c2e184d506321a545318a590a5e11f43d446958ae217442f187530d7a0c3454787350eba1c9c3ad87310eaa19cc0c88fc11fee138c5048a5b06e214bc1fe82730a990c662f6885710d621b4434852f0d29050e0a188ad063205123e9c8a70bf60f547248f9b1ae11a162f68b28825f2cac4ac85d10bc61d6c39887550d661d4c2f6857b1926428402485ed0ae2275c3e989df13ca212429783fd0f5204bc2a6847f04b641f4114868504910c6618c828d165b0dac60981509657174426e85e30ea61c3c3ad873113ba275c4ef832913c912fe1fe854c89631f0c53f85a084df1f0c1378a7f097d0ca623b85d10a5e25341fe854d065212c2594c5710e790976297857704b928be1fe8650832f00ac0cb476d872e28ba07ac0f50ed90a161668284895b17542564239845a08e20ffc0f303fd194e1a286528c4f171c313466d80ce19b2593c4371ac1076607681d8856b0b1c15a422b81b208aa540c0f11ef500260e38008943f3fe450f47a98b8e1ea20ffc1c703fd0136046804c94473fe451149d99ff2276253dca7b00722a024e0d007138240e257bd09b20563d7c5414837861a20da56fcadf0b49065e019801f13b21f84144819701bd2a6e5e98bc315ee322205bc0b709ce2a6a371c31b0dc522562f585ed11292c7e2b888d2962707d476a4b0995be0ada41bc135106d1f5e07c82b888cb24542b88a0e88c707843eb43719bf61d7c36a875d0e4e174472981f506e20dcc65c851508ca118c73745ab848a1cd2289c5130b56124a577c57110dd0bee8428aee83570bec0d5439f873e164486a49979926313c4cb4aef84d60b5c15b446f88e211bc7d74073a10a01ca4cbc44d0b52173435d831f132d2bb65488ae783de2252572ce050d692b8e3be8e5a95bf3d2c15c4adb89d2064256cc0cb01b6087a514c5df074228a249ec191127a394a282c0c70196141256bc0c71eb5200e71680ab10052b3624185c0955705fc19d8184953b2a745554ab787ca38ca1a7cf3f069d229617988a48cc7198c4b94ab5873e037a556c2d3058e35ca554c395072e037a24ac5cb09ce38ea007c219001d0e3e1c283ba84bf0e3c12f432388ee04d41918494954307d42748346952b3bbc58990c294f310a42b44a21876e139c2768a2094630e2c7ff8f01083638540f08eed1c7928be18981e106cd28b677483568f930e2c2ef90bb145a1f223eec5890fb928b662d903a84bf177c1ac825e945703247084a2989f21832513c31506a508160c28181040a0562103c4d7040d)) (q (ReplayFast.packedGroup 6 0xe2c551413386de3bb2056c965095625a2024c1b1015a16946fb81b9164201241818ac509aa04cc26c880902f20ef40e789af134626c44d68a2f1355073e1b78df7158a20240bc81290bd21d4c35e87550d66317412d8a5114c6296c4368ff503424282099c951026613544ae896d12d228bc4b3413389b2012405681b112be06e42d2830313222c846fb825b1012127c4c0854307fa053c88b4049915e1fe42f187530d7a228c1868a8f0eaa1acc05681b109aa04cc14c90a10af6012440888d1119a0c840e7900108c2307c46541cf8f4e178c3a98dff0eb61cc42b98ac911ae1624469852f129a152c2a483cd04460922099c4d9119d02b61538907054e14542e885e30ea61af415282a7015a04cc26c87bb0f860be40e78465160214cc05a8c5d07de0fc42cd836f2046135424e884b154623920e7c5d10bc61d54359857b0486091c2f8830d0ea61af4547875d0e4e1d6c76182e90f7224a440f825b04fa0c8462e833300f20ce416981cf0a1e3a1474b847f0a6225e217cc5d10bc61d6c76182e912362524487825b04fa14cc05a8b0300ee167c17c42a7854a02b42d5824502660ba42f488ef0eb615c476189a3136609fc29980b5160601dc2cf849f11c102b644e88af02660a943fc85e30eaa02b480385ef09aa2332056c6b30af602b456582a7118614cc05a8b031f92167c24f8a08854b23f44a884d90bd21d540d882a50266228c2bc8533016a279c581895d12da3f242cf825b05f3127c17c413382660fe428ad0070bde135449243f9826623ac47784d9026606c42f48755054b170c3428c4f12de25cc0f9c38b0fb904ce47585e90eaa1acc57482a50aa624542f487550d660a943ae87270ea61af426c89270f7224a4483881f0b9a096c1868c9b0af60c840998c5d0666090c1b781cf09aa249419c8573155a143c2d084610a2a307c0f98e968673096c3a986bd0eb61cc42a7833907f227d22a9c553152a11922a9c8eb0bd21d543598ae9054a1d6c3988929120e173412d892306720ff42a68553152a24aa152c2450ae2337c4d980b5015e127c67f82a517bd2ba6475857913ce02bc47e8579016a25b44a8825b093e33d41538be691df091424b48eb8ff22ba46278c930bde17b457584d511d623bc5a5908895d702d426a88ea95d313644678acb016a2ba426a8b4a95d32b2c2d090890ae6235c70088ca95972c7c44e4a95893e02d2544c21d017d29ce62785ed14e522960cc8acb15d2105457544ef818a02d20d8c12f016a06c4062c4ef00b6031243cc199200d204e1058219017d16be2c48b5083af144c43c41b1836204bc05a835b1512028433481d71336178c3aa87071c620f94409858b0b5e0e6c02a84b5169d16be09780b507ca2a241ad80a10cd2075c4cd85e30eaa1c1c2c588130ebe1b543a98dff0eb61cc42b98599114a124c2d78b5f152a21b463d8840952b07bc1678a9512a12d7e43981ef12e5229643f89dd152a26a2409c4d30361162e4648e33114a204a125c59b16a106c609785331512028405a8b510b1643647c2859b06b619a40eb899b0bc61d543838e312166279c1f281b106c61c6456280771f8e03fc5e2885704960c6443a84928e33232425588cc83af38c42c4902316a21c6426984b500aa06160c2818103ae0562566c5e115992a2609780b507e20fbc665884b025e2d7c05a83f10a66332c544858711c92d7e09780b50b1213545a84a2d945a0d9a544c9e7047d06c62f081b093e7421480c487f93e624ec43f8b13151127fe4ff8291095624925aec49305212d5e7498c92948f238415182a7148e28241078ede96a3408c5a585a107aa43625a7cb731a0a09d413c8d2f1ade166c1e74b4b8b32381c81148559056395442a4b478b3201925a2ca170f052d0e65f8cb304e6166c6664b3f9e1e0ae2577caef103d2cc6228844f0c1d2b8632b8b4d04e62d82397cbd50e5d2b7640f8e5510912afe5708acb04ee2b720f6c28f157e07b243bc51702fd16564c7829301bd00661e580190c29164e2ca859301bd21d6598887508fa21da598c47908ee2202595c42b20452ca61fe8866956f05640bf49ff852215c42558a5c8d8f27fc55b86c6963b103c1f14005978e30140024abf8b6a261a0c9c03f032506c61eb81b0954710ac55f8aa294f302fc2b5439b8ada024c1cd8a79006d2c6664086f8962b2cc44c6cd9b082e2632587c0d9052e304a581ce1d1e6e15a255dcc77163a104c63e4a0994122c0a558cab11b7128768778d7087c716dc2da83e28c3f16fc30f464f8bd63b9a05bc0b70c9d1fde50d874514390ade65582b6891312241f147bb8fee1eea558cb7f082636fa551c5930c1d2a660e88c9e816f02dc55884e31545193e05b8aba82732a6409c864f09c62a9a585c4131a1d28265048c069603247412d89048f6f1edc5784a219602288420984171b792c066db8b79082a36d2542caf515e2104c5e38005150a068c6084afd9c3a43748114ab7882e10546ba4a9b96162c3a542cc210826308a1c1c4170705291e5b38d87082a360251ac5370a851ede3db8275153528865bd841116f9282620a8c0293cf37dc53f898e933326645a44539962a14e44f349fd94aa29d42768a5e93cf2c6458b49e5816a1c647c249cb9a8e34fc2088d4c933f368c6168b72933334a420a8d2c89672e1c2598b908adb) (ReplayFast.packedGroup 6 0x20e49288cd14b2020c43440ad93d600e44f0406393be018c4658867149e020e1778fc080c7250c410893f1e9a064200cc049003202841cf826b0bbe0c4c1cc8cfd1f1a1314516401998c6013404185e30eba1c9c00c82cf147e292c5218adb10c90066631804d0106178c3a987550e0e018c2e184ef015a17c4167812908ee38cc1f28543096a14b40a786230cc61d543838e3307ca150c29a828300961d74393804906262b9401c82830226056c0f7831d061e1e543c98d110032345a0adc96b15b620ca094c12912cd020e03180830a8616d42de852d009a134c02482cf01420bec516836f072e0e54462819505d216842b9874512e6292c0ad81ef112210cc431415b910e07bc4c240838092318c2f1875509a61c1c1f28083062629045258039147d020e2558e3312fe07bc440406382b6018c04184b5009a075c02485df0bd2401c226875d0bda2b4436a872712de24ac12288f1117e24f440a415b80c6012429d808303ae270480385ef0bda3674444903880c7020c031804d06de056c539900682b717a43af86d5052215e40f78acb059e395440f40ad9926313c2f68c4715ce4312031c0ad009202842a185bd0b6a092c031834f207e3d141358a9f019241b2031c04d010602b412580490a86053c63184b50a6a16d42de85bb039e092425f80650f3e2b8c3be8f9d1f7e1344048806302b627cc1ab406380c6416c50b424b98c6020c2698249905e2d5c62781d7852206fe2bc81ef15dd02b605683e5010601342f487550ebe1acc38386d50b16075c148857916ba0bcc2d88e25103d02b61f2808318c6134c2f187550e0e20bc4ff8c92810702b404180b507ca01341b785e90eaa1d7c38386d5037e162c56e824913ba39547298932815b01241368533014201cc041804d016a0f9425a8c630bc61d543af87070daa06fc2c5824913ba21fc056824b09fe29dc404869102ea29f2056c0b507ca020c0248533014201cc1898c630bc61d54383875f0daa12d471880ad1f8e3f243b2805501fe2b5c13e839a83af313c0eb851310fd09f62b9804d037e162c5a1824913ba21fc53e87451f960e9c122895712650926719812983de219a056c04d016a0f940418c630bc61d5438381bf096a14cc0508073160602b45158ae31c92229412488091926291c46140ad98c6020c2f187550e0e12d405a86690a660f94057804921da04a40bf859b068615a42e084cf08ea0f9c2498864810702d4026827d0092013405a8669189a0c4c0568395072e0e641b78e31015e14cc665877b04ae037c09486f9010615cc4f28fbb0e8a0d8419e85e9178a1d7c40c86d510a902b605a80ad009a09f6269824a815b0124056826d8b124352056c533016a31340398c630159095e1058ccb102608642ca412998c6178c3aa87070d6602d4626853300e62c0c1f281bf049202d41f280af009a162c09482451c4a0b3c19285b106220bbc24986ef17b9092640f82f3122e24c449a889f048f0ff4121c65715c22d020dfc9650c52259a056c049062602d4718850b07ca332c02684d306ce0d945a88bf30502204c06381bf1f8e01342f187550e0e02b435986a300920c4c38c8129048e207c12181ef1275091e1228325059e0cb487a4243903e07bc4988039148108d62dd829a840f40ec7659085040d088e1ac807083fb399c4a9845e809b01240268257003601320d8c11f0ea101360d88303009201340fe8359070a40ec76584d50de2081e774834c83fb06c418181b1009a012481d80a11efd07de2838fbf0d51073e2328878826f0d641c28070809b013405a849f026e012405a82350a66073c58181f71f920d645a584ff1b62368c6d68b73082a0eda0fbc049016a08d42998c63039e271c2b79085016a073c5a585a10ae6012411a804d026e0e1454a83bd077205d440485e30ea637fc46788d70c6e232a0e7c0b5009a0fbc02483f1070a40ec14a8a1e809b013409b85330092137c0d8859b0ad2132476541b1809206c41c283b8826f01241ac813683630d64024413784360e3a099c57515910126024813309b6185c0978303040e006a099c0490cfa02d4026801b09ae16ba098c3fd12cd013629980b50036135c2c48b4b0ad2400411e81ce8093012402689a9036204c40dc8785026e0124026902d0bc61d4c35e80a104da0c0c4648a4510122b1412d8c5d02f204ca098c137009201340984137809201344b24131919216ac490404d826201340fb8135108104c64a8804d8ba2178c3aa8707009a04c405a83e5026d04c62e881310bc61d6c398804d0092028413681b10af225bc18181b90f0a25b44518ac5101208a40bc897512e504c62e885e30eaa1c1c09880b507ca144a098c04d114606c402685d10bc61d54383875b0e6225bc098896d0d1e15cc09b83e50a8616d41c5860a826f38cc4b34131809a313c4b9404d8092028413681b1009a17442f187550d660c3485381351022337c40f830303721e14111404d8ba2178c3a986bd0eaa1c1c359830d214e04c409a81370092013405a83e51c66124c23d858b0af60c342e88cdf04860314436878f06e5013628585d1061a178c3a986bd151e1d54359857b0e0e429c09881350092028413681b1074a204466f8243103e0c0c0dc84d31642220c10d83bd025221d41b781fd09263174340804d158d088e25a8808839f))) (q (q (ReplayFast.packedGroup 6 0x284429f8241017a006c05a87550d660664232823d15ca0c94116808309aa278a232c541017a006c12684ab09a6075c8748004833302f405a87550036215c05e86b30b8e14fc12081990e7a0c7c192830b026a1944232822d01061354502465186ce401432a86b482af256c6cb809505720a2c0ab80de816b178c75f80b48c6f0dd4264885289670d2c1baca2100ca1b1c0bc8374886727e450189db13ee13b424e4375874e2c5205ac5cd1471020e002823d046610ac0418457019603742d083590611020e05e801b069a3ba48744005817a006c70e8095010602d412085410a7e0dd431b8e650ab608cc21889ef0856037406580db08ae3a7c53c8ee100ba0d9c18580051c3a0d2c58388c31346283434b8a12800b266c00d85a120f610cc00286511441001642b800509662bd457880ef078a448a328c6c500ca2a140b485e30a721d5419586b3101e389441644338ca2127454284328ca3241448e881d12b2226a31bc63706b61aa4328463786ea02d405e801b00e204bc31b8f4b0d4d1a462cd82ad131d18de1ba8071025e02f400d80c9018e032c2158033051f0a3c41e4375816a150405e8e1d0d22032c2158eb1047a0c1435483750b321f8a1bac0710532006c1ba87850d4d0dd61a589a7147a276c1ba86368d530d6c10b8eec8d2302d429f8541017a020c00d8e1d012a3a7c7a586911cca08cc218842b01ba036c22b8a791dc2017435485a120f6284420a86c5108a223c12d88168d530d2c5084691816a3a7c2a080bd1c3a19441ad86910696269c51e88c713b620ec51b4691817a006c7a5859f0dda10ba328c0bd0036220c13383031dda159c6cb8c0d0b4102d605e801b078202d406283c1016a02f400d90d901963f7c7e380dd07a6020c70e87e100be0fc46cb80190612137c10d86908107006c0eb83c10a6602d486c808301b637f42f087fe83af14fc32881d7006606740638f4b0d4e2d6c35a46a78d320a3c2cd82b883af075c21846519cca0dec545842a89eb093c12680368567043c15942dd8f8a01f208cc43b05b902f6328839d0d4e14cc2c4867d1ffe3d3c22a85df0b7202f4844811906b614640f94119a1123ffc1ce85df1bee3d3c08c851d0a42287208cc77d0a020d5426a84b50232274205ec22f055a0dec7328251089a27bc26a8b5b09fa13d425a8e2902b20d6c05e46a78ca214cc7a78bfd0a851a4634888f5118e205c35388e68d231edc422882910722214430888f048a0ff412d8cf28d07202446a467d8cc6150c3b28fc90b41198e7b280850b41194635a84c3207918de5b48d8d1b2235a43388d2488eb11d47764629946e28f42ba8a3a8c3712d426a84fe8bdf01b4046843f1d5115a655789c904b623b2226c4db0156113400d853f0b120e2c2b484d71cca08cc21583d52111113626d80ab089a162400d444d89ae136c055801b2046113430745d1a04e16f400945af8b8e1ae22d5c4371cf9005632d8e890952111400a82548b2b010403e8a8701d632f22c5ccdb19ca104c59b458787be15ee269842a8aa7389c872454f961e0674426454b81923e8a29dc587094d14de6018d110542360220acaf10966105457a452d97ee2bec2098bf48a2b019c0368b6c8a273e1c83086088a1f159c2cb4507982e103c83087e8846b16d411a42dd844e0b2416e44c9800a2bd420884b38f9612cc648438387062c92259c7cb17963052255d08504d62a7c0648b08893b12745cb43b5876a11d2179c4e705e512762598415082e373223fc537049a150a23dc5bb18ea161a23ac7d716110f3627483cc823f047c0a3446f914e0f542844239847209aa226c23d13dd10ce411882109da20aa1fcc24506450f362ea89d30c361e92116c22d00e50eb60298167144d052e1358fef02950c861168320873704d446f4395927204d4414438f89d217542f588a91fe218b21b9c5eb11c50d5e23b84e91cb10ce66848d0b082a1fb20cbcaa9032d0cce52a83fd14d90c867a290830b410a6e238829b08dd0c7606c80db0b2d0c461ad8184861b0c3454c8c56861b07240e68c6e85f3139c17c84bc85f73ba40c042f9834240aa179c4e9110108361068a8885e300cc0ce42cf90920eb44ee42a79452177c2c9860921aa13dc55a42a592de17b477e89668537036416f8a78850716fc40141ab818606aa13ec0f31f2509b61e38b2684cf0c0c56f424b8f923b2a124c1c90f41034e0e080d2847f166c30741d780261d04215415b8e2e141a09fc683170504a6018819c80c7109c35a40498b4626941dc4019809204a403180190277135c61441339c4e1b2a095c5df0f9d04a600d801880c7136c00c403981d21e5a00cc12b0072012400c83991f1a43543b6845d160900e600c80390256295c5348a6f14260ff432884d514c100e60318c63025600642f187530e1e37fc3ad873100920c4c26a8129026600e41784133949a29440998a4e825304a4507412b89b20062094ca6b14ba22cc52940ad91622432031c4ef00c5020e29980ac80c7012400c804d00c6332c05a83ef07e20c5429984d5010600c4243813f02aa01cc095834d06c202b62b7813b131d020e18a8037047e0a541338c131079018e02680490a66006466580b507de0fc418a8c630bc61d7439387550e2a13644f9823f0b0e00dc0a28c2f02aa04ac0c38063015a020c01c8ed714d1) (ReplayFast.packedGroup 6 0x18e43198705020634b407c8cb701f6347c21c806d0d1603844fd846d1a56142c0588c9901120704540800d0d42349469987191a3500267c3800181960004004840f1a51002669880091a56031c06480cb020634b42868cb70bce2f8404380ff1692019c0828d1f08761a2c005829905420a746788d1b06a23ff46998551058e0ad45ed84eb1eda1c0a005c0c70192032c0818d2d0a1a32dc2f38be101fe2d2421d868b01c234dc3a64009820634b42868cb7020a347c06380c90196179c5f080ff169210ec34583cb00121d3431f863b0dca1b5c4e784e3084100260818d2d0d160384064829905420a746788d1b1ffa15442344001820634b4698843b0d160004694800917c2004465b80ff020a2d2468f803b00d234ac005803905d63112034c0ff169200ec0828d1f07b2040c696843b0d1603842338c450dfa2b1431e874d05320a742234011810e01b40818d2d0d1609f41ec81031a5a10ec3a08b490202347c16282c11a4a346c00886fd0de618f404f8d2b07960894034409f81c203242b3804519e23ff414c83610f2e027a216c68b08590f6669983d91a3e04045a48105196e1a2c0818d2d17061bfc216c6330bb90f66043806d020634b434582c701ea09f437f8cb70c6603fc3a14009800234a469883d91a560f2c07b8b49020634b4698868b085a0024693442d808216ac37f83df8dba0faa004c0fb01ee040c6968009032715045a48ac5032633c2004c6390e0a00221ecc1031a5a10ec34580e107b211b2004c68b020634b421d800887b303e465b80f71692040c696868b01c2000c07d8d1f01960b1416382c11a4a34cc68d8567085a0f7c3018152800334c400086c91a560f643cf8be101f61ba23cfcd3100021b2469583d90e822d2408086e99a3e0b1c1608d330dd2346a3a0c1031a5a10ec34580e11f5a1d023cbc1a319311d0634585dc8d93040c696843b0d16004437f86fd0c661bcc3648d1f01f604043a18be08d93040c69682c5058e0b046928d331a361b2479b8d268d931c7c25c806986c23262008c68b020634b4004c0e108cd00060818d2d1a6210ec0008be101ee03ec07c8d1f00222d2465b81031a5a1a2c070800380ce1bfc37d86330012000c03e40118d16040c7628d2c8003040c6968d3108761a2c07080870002317c03481d11c19000604381031a5a34c421d80e1019603240618001196e03fc7a18b4900ce1e5c3648011193234945a4803b1a3e1a2c07085dd0c6218f43a0400b969200ec0338d1f010e040c696843b0d16038401c8467053a1bec68d86c9002232641b08d248003021c0818d2d1a6210ec34580c90f2e1b5c00480670002002c5a481011a3e3874695803908460a64150829d0aa233c47fe8d1a8f2f1a2c0818d2d01c23c8a345c68b1a5d1e3e61880d71a551a2e3c790610f1e032c699868b0817102c693468b8d1634c40818d2d087a038420b8b4901ee03fc5f08cb70dde143485b468b820634b421e878f01c2201c70e8d271a56105c0468b4902ee040407b8167196e347c5f08c5f0dde0b1c03481c30d151e3e0818d2d01c22664694810101ee03fc03684391a3e2f8465b80870dde18f43c78d33058e1e5a3c7c1011a3e01b40818d2d087203fc65b80f717c2021c377863b1502349432287050dae18f4070878f1a621e7c6958615096e1e642858e128f3f040468f80ff196e03dc5f080871502349407087191a360b043cbc64903861e4e0b38c5e8f1f03dc5f081031a5a03fc65b86ef0c8a1c1421c80e11e691c662b390da8ddf2014370c1711861040e08185991a65035e0cf81a31932046c06b444786a2346a0aec0150213057462f410382062d2407e8be100760384370878f216201f43c78d29088e1bbc69881091a3e0b1c0818b4900ce03f45f08087020e32dc070862f0e321ca40e08c988f1f1bbc7c38d308def3c2c37b46ef820e32dc0e380fd17c2040c5a4844901c2042468f82c70dc2349c0338bf10c661d0c85886ef1e623f5414c8e648e8717745a447198c6218f431781091a3e040c5a4806701fa2f8401d8087020e32dc0708719150234943a0c09d053a0d8468d4719888e110c6948e0b1a551b8669785031a52111c0848d1f058e040c07e8be101c21b842a086ef810e2d2401d8ac50cd91b860838cb7038e07140e081c31a62349464c8c5f0a3a3a641cc8ad68d9709341278b448d7f16f43ee835d130d0a2614482b88d7b0b0413e46b981d63dca2edc5db0ba627522ebcd4d1b0e09dc5ca415f89b613640af85d712ba28140f788568baf057c00c85410a56057c00c869320c22d1a2b2c845026a26f20afc97109b2136c2eb84d91492134c52f815f0aca1c3484d45d7949204d443845658482421a1ddc8091185057e26d852b0b3628440af83811e6e1a5c15e839591c20b2646a8971048a24b20afc52b09b6166c50885430a6a43740328785057a05d40af85650dc10a4e1e3822520e6026a103c08b1f49080e25b84fe83ab2d245978b6f16ea2dc41018b5500d602340e380f305923dca0d9c395120101261ac853320760a4c14a8313115a322c765838507720eec18381d5036602fc024905f0172018c10344ef8c2e13ba197c5d7065e1afc3a1427b84b6337c177827a8d531aa4038469781fe3f1a05ec0bd0cab006450840bd817a2572328c22912dd06661278a22817b)) (q (ReplayFast.packedGroup 6 0x18fc06380c90196179c5f080ff0e9a2d2200bc0c70192032c2f38be101fe10b45a44011818e032406585e717c203fc5a4803b000216e42df868b020634b4061811d00220114118837d078609442a082991a4e3f0c00b83ea808b031c06480cb0bce2f8407f8b490076041468f868b01c22b14678859d054218c431e809c8023041468f80c70192032c2f38be101fe2d2434581031a5a017402f8ac519e2349c2ce82a11db23f0a005c4b70016004464c804517c2068c0d28cb7186203fc0828d1f00a201745628cf1057a0a8444e4051800212dc0058011193201145f081a51862047426a8f6e808b000425b801109aa3264005819f01f232dc0d08c31023a015a008c1031a5a001c698843b00020d7c692836303a6346c0088be101ee03ec07c8b491a3e32dc310850d074e1a0432c401180020d7c69283631a36001c69881d3020634b421d80e10022347c0808b4900ce10b47ba401180020d8c68d835f1a4a0b2c0038d3103a6040c69680e1053a01145a480ff196e14340088264808b040c69680071a6210ec070806700763ada005c1031a5a001c698843b0d1603840058be1008a32dc07f81051692347c697805102c6317c04c8b1100d2326204cc03b00ce021c33586610c661904060859d05d60262034c1051a3e03fc5a4868b01a61da2028c0071a6200040e681d103a6326462f8d25068a3a62022c0071a62071c0818d2d0a1a03840fd8011800e34c40818d2d0d1604fa005c1031a5a001c698843b00021a2c07b80fb01f22d2468f8cb700ce002c3298d25074e07fc008867a8017040c69680071a6203e465b850d01ee2d2434580e10196317c138867f0cf618cc00a8595081634a2003c0010d16040c69680e100d232dc09180071a4e01445a48595008218bc31886350cce18f434080d71932002c38488bd03f62f8428580fb1c4e347c25b83a70316349408b809e8017001c693868b020601a40288b490b2a18e438286350d02000465b81231a5a03840228be101f6347c0058e270a1603d41008d33074e4104692400b808a2f840348cb701ae32640d08c310002047400584d500ad035e0038d270d16040c03480511692165431786d70016000469680c7024e06745ad80d6808b001c693868b020601a40288b490b2a18bc36b800b196e000469680c70346011464c8d2b024e067425b871e80a3002c0348cb70002031c07b8be10326068c0d38c991862049c0ce805109aa051a0c9c0071a4e040c69680f717c2040468f800100d232dc091868b0e1218ec32286670e0a186469981930ca60d7c8208c5f116a32620c9c101001601a434582248017001c6938069196e1a2c0818d2d033e002c08080f71a3e2f8438486450e0a186469982631a4a0efc1d389d68017002c64c819f000e349c0008069196e048c34581031a5a03845a4859500822e243178635117a2f84333868101f607ec68f850b074e389c69284b70ca6062c08b8c5e8017067c0038d27000201a465b81230b7a16e42df868b020634b407081931692019c2ca8b890c662f8407d800b1a3e1ffc7058d1b1a5610dc3504193833e001c6938069196e1a2c0818d2d01c2040407b8d1f17c21c2406986430c8a1abc38286191a66098c69283a71ea9001e0008069196e048c34581031a5a03840038b49020203dc02a8d1f17c2021c69788071a5201b421c8193047605c461881bd0086034c04c863b00221ca469282c704c634ca11dc069196e001c5a4805501ee2f8469781930202000434582250ca60d7c62f8c991e0e1bba112cd1f196e34941df88468327067c0d181a7193230c42518c66824707140e18d25013f194c62f4045834e0112003c069196e048c62f81c300ee019c00081031a5a03844038d290872027c07d8d1f032618cc3508d1b0476089404680891a5632640938006844b000403b8069196e201c694809f01f6347c033812318be070c0818d2d087203840c986330d42346c112835d1a49064e03b8103032634b2112c07700d232dc4038d29013e03ec68f81031a5a10e40338a810c5e064a091c001018e048c189815880d3089469380c30196032439d8d1f018e179c5f080ff00d1089606180cb01921cec68f80c70bce2f8407f8b49000216e42df868b020634b4070822519322e2459d81a5054230c4678811d06fa0f0c8914225818e032406585e717c2030c39d8d1f01fe2d2434580d31675035e25b80d681a700042de85b90b7e0a7406940d78e3e34aa069c7ff1a3500060008d2e80d32d243458b3b05421504678404581ae30c2004c1511931000600080091a5201a45f08225008a349c0818d2d01fe32dc0808d1f0d16034c69982b50c31034e03681031a5a10e41a88d2501a641021a8c0ff196e040468f80870d16040c69680e1058a071432340d3808e040c69683c50d1612dc0698c99099a34ac38f83df0de9034e07f8cb701a604443704045844a040468f806917c2040c69680091a5210e434580e10a8233c469b8044856b1bf431e86ee844b01a45f080091a522d240818d2d08721a2c070904f0bb9027e5f08b490076040c69684390d160384216863f0dea1bfc233850b1c4e12dc07080c7100a026c30a878e80d30004004800b1a4e03ec07b868b0a8200644c440398a822b12008c36f074e2a041df87d0801703dc5a48d290d160384020807d0c5e) (ReplayFast.packedGroup 6 0x30c42008057167a2d22025c00d001234b428680f3000634ac37f8e1280870044618810f002a349c00680091a5a143407980031a56110423586ff0cbe09547338d28802b00340058be1001234b428680031a56022c1b8400d9a5e00e400481c7000634ac0088c3100d200345f080e5100a0cb431f863b09c6197c0128761002900366978039001a00240e380031a56004461880811a52010c2f7804b0cbe016c858404b80720044618800d1a4e012c00481c7000634ac02185ef0dca18cc04d4069800634ac0068d27078e00446188009088202545f080811a523214034409b80fa273c02b8b48810300040404095878e2014839842081033cc40118f7909b63a3a034c039000634ac0048441038e023403680430c91016e0b380d301ed015e0698008809f059c69740398b3e1664040400d83d60044006876502f900360018d2b001211040e3808d002230c43b28b49007a03ac0068c9903ba013c01c866c809f024400082bf01be114469982c7013900365a480eb002230c4033800d000634ac0048441038e023425c80a30b0a198433380c10cf607e4176809c801b0044618819f034e16045f040099a5e34c47c38009009e002c0068998809f34c400089b6801b2c845f040099a6200044db8011186234c40278b49007a03ac03e862f0cce18cc0048f871a52002c5f0805b00ae317c0e1800d03c2027a02bcd310012002c5f0805b011e281c7c38d29000634ac21f83cb002230c40278b49007a03ac03e862f1d12100c2ec863300da02340008ad315aa079400681c10246071464c8d2502423a642d383491a660f5c2a280370442184c08981150b661202006c08f000634ac21f806d011a000439482bf001a037c68f845d1a66081c8388d1a809f03ec004400b802230c40d3800a80870394075837117c100260008009089e010c2394009800634ac7c38d290796349c00486fd1a5a03cc4fd40439a4e000c6958f871a5210fc0088c310a16147469680f30116119c5a486fd0e0218f4340880517c21e140cf816704e2317a004c0111862012c36d83ea8007000c5f08009196e004461881a700d2002a00ac06718be059c5a44003801232dc00a8d2700d234b4079800308a611546948d31013610440e3850d03f6067c3c280568007010c0018d2f0a2e02545a4813d05321e140cf804f00d234b421c806d0006002465b80f3002230c40588c99011204440e084d70a023ac40f38d250d12346c2b390711a66347c1698770812b01a469680151a4e000c0048cb7002230c4543862f0cce025428580b1013f3d7c64c409580d234b400a8d27150e18d4340843900da000c0048cb701e602540088c310002027c06f82bf01723264266816d0a123ac401183e10b26402475740b9811207040d086b88007002465b80691a5a03cc00a8d271a62071c286809b03f6067c3c28b49082e000a04dc043002a349c33f8633150e2d243728d3101a61812004cd2f01f234b40218d2f001210e4697809b002a349c03a8b49150e18bc32d863301de019c00082551a62147c05880b919320afc04481c91d51026e0088c31021e002203ac1771a5d010e70e8d28802b34bc0088c3100862f8470e8d2900d234b400580e9034e069465b8c9902ee2d244cc82dd0c5e058c62f801500ea34c2034c0d71a5d010e02d80011d1e0f4c87e400b9a5e01a469680e9002230c4021800b1a523874695843701361914382846b1a5a3e1c698850d02ee32da005cd2d002230c402184390202349c208800a820301a407dc0011f8d01a60088c3100862d240348d2d16922e246938e67133103e622582da81ef1d8462f40f589b61e1206bc44b0002148c23940d389521e4c697409f802230c40f281db03c2317c65b8c99034209c2045ca871dee16aa00bc11b0f150046697808b00223bc469340118022005c2918d2c813b167c68f409983460a4a00bc08b02e22d2404c8437002d022e0b88b491a52027469689990872026469380ef0116004428580011fbe2f847d685dc813b022c04e8d27094619a204ec0110a5232dc28e8d3102e22d240758d290826010403e815d0c5d0266008850b00a1022e26d8010810334cc1638d1e80d317740718f8080bf117406f40579692000e5c181c701e61bfc38080030c661a042ee8081173a19645f082ed19e23aac68f4051950e18e43828e7c801b000400682c51a66169c69240119a5e004425a40398b3e00e2008c0111a5d011670189b4802f387469540118946349c0088d2d091e005c69481711c3a2d24695841700822a1c1e383e8802f128c69380111a5a123c20883c502e22d2402083e9150d004600080111ef243946948d311a5e05c48588a0709520422008c4a31a5d002e0748d37013500260b18c5e800300245f080f7169203ec68f80071a62004465b81031a5a1a2c00580011a35002e033808b0d7900060048be101ee2d2403380fb1a3e001c6988011196e071c0818d2d0a1a10ec00085bd0b7216fc07087ff06ba32646928089074e2ae2004c0071a62004465b81c7020634b4286843b0d16038423387010d0207ec00b8c31002232dc00580c7033e068c0044017820634b40038d31002232dc286843b0d16038402181a7211e026a008c0071a62032c06380c90bce04145f08d1f002230c400b866b008a034c64c81cd034a04440c44045802e)))) (q (q (q (ReplayFast.packedGroup 6 0x1f6c3f287bf19b21e4202acb4702f20d2a027c06b1ead003e7988503009d003610d820b0432084c0028527001e146c02a85a10a4a134c00c8a6d001a0aec022862a80af29c453a89e90aea174c71a40458782117c0fe814f0a8500364b885a11c92015c16b804502ea19f4006814f059220d2022ce4905ae3edc02289f106b50116741882f008a3ba41b4404583020d34096804480ab149c05c404f87ba150a025c5d30bb22a9a007c5270436082c10c8005001e147c02a8f87009e182c86a85b5025e12c41ad867d14da267c001804b013e231a027c5270432082c00780550b4213dc02786d080ab07a4027c0190ff9003e00c804f0c1a18247dc87fd001d013e10d80190a4e082c10c82130b6a177c2a184b11cce0d6c1f28697009e166c0f48ac50f69013e1ad800314da012c41a8275102e136404e40158a6a150a009c0cf01a2165a002c4d30a66001404180230ef6332c2159023102614cc002805500c2008c041877b0856408c2cc8573015e005407a801b00a60164120840f1996042c05f80e309b2004c1a5835b15520dd41674013940e004c02740158a66001402a806101ea006c041805300ba0164011877b081e332c03980bd0b32042c05f84d301c628441a5835b155203dc00a863681ef10cc2598a10817b0014041853300461dec05e40f5800a008c29980830ef6162405ec57b204501ce29980830ef6095a02ac0830a661dec207800500320084039854300aa235412180b586662842057c005049e13ba002c00501ea1a9c04185330ef602bc04180051c1e382484480b509a6397205ac0050106383c07f8e0909b214cc844801b01ae1d44536867d0ae6031c07a815f17e605ec2698bc510fa221444b805b0f3a0bd2057c01909a603ea009c7891186004c42b404f923e0fec27684d31231004e05a875f0daa1d6c3988ec30faa275c50987d9141a0bbc72a8ed507f6013c13f837703e209f48918d76800b004c0028533015e02f42b78ee10ca902be009808301ee422400d80af0b420014299877b1996136406b875110261cb405f84d303be03ec00c80a1118e218403987b681ef004c2998599131e408c770823d01f1004e00280830a661dec66584db002611c42cc898f204602f43ef829b09a6136429186870855004e07b801301061684665820d1dda0dbc26c8655048215cc84484db140e063418587f702021d14430832312c10406431832312c5004e07b86550106422426d853300261bb40c684651d1e0c4c86840f78caa332c03a4005810613640028533014201cc00c877b081e23541998242800b020c00285230a4a145c26985330ef6103c2a086c7162a127459a81c701ee03ee7328ee10f5503de04185330ef6103c2a086c7045a1b14161850b053203ec1d280f681f70a640418533045a1dec20785410d8a1b1c285834b02e60d6c0b483270a721d6454d810f1fb61b7c36c837505620cf419a85871f0903de10086ad05ed001604180050a4e146c0af85a0800b020c299877b09b6134c07b80fb131e408c2d086f9210a271c4c9842b0a32001466580830a661dec2078101054e0d6c25f41018a66020c3bd8ccb15520d742f08586800b271c2a18e6503ae055c00240fb89b2134c26d80830a661dec20785890b32057c28481e501f605fa07bc4d909a6136c04185330ef60ef407b81010b121664284815e820314cc3bd898f0df21c9207dc6690cde2d1c59540f787260e340f185e1023e05fa072cb9108822e2a041c7230a660394181823d0b360f3c07b898f003e0124269848d01060e2c19840f78e460c0c11e853301ee03e626c81a881ef166c4c786911dc1039639185330b3640241ea84d30a6610ac86c823d0d22150a071c3890779035e00f803306f606a2069c3d50ef502e6292851b02bd02c60f3864c814729b447383fd118d027e13a8834813b22dc455883711bd026e635836c812b175427484770bd6171445489bf06e61dac327862d038a03cc388843d05a635e42574081899e37f203ac533002609341278cef085200da034c25b0005016e44283fd10c1015e1ea88a70ead013e1ff85310a91012e3f98b7680873bb410b820903d2183c800803d889e3032013c5c7004d00e62e685da802b07840b680bf2045002646a825b1369000e0018d2d0022002465b83d11a5d000e0018d2b002a349c1e3800d169203bc20b9122802b399c008c009196e00440b18d2e80230004006c00900ea32da005c45d0c0e2d92000cc5f1a52000c695801118622d2401e800b000200344e74001801600446188b49007a317c08780031a5634a41e5843f00da02344cc85991a66000469881d104aa3df432e866504421bcc3758423080e154485785771d2e03b40718d1f17c20abc7bf400b9692317c0018d2b1a5210fc0048cb7095234c469781db0a3e002c4cc83fd1c2e3efc25b85f50b3200e430a86f71a65002e0088c31007a000c6958d29087e000469680ef1aa100060048cb70002002a006c6e70dd6388c31c888b0e95002e29090e4801300340058be10012019c1b8400980120034696850d01e6000c6958441038e02347ab800d00162f8400a8d27001234b428680f3000634ac22081c70086317c025804f1e6e34cc16382cd1a3e346c053819f04a5013e0068d2900ae013c4cc4057800634ac1e586330dca003469680f30022) (ReplayFast.packedGroup 6 0x9dc161808d038e19b202dca87082e3eb2027cd4301163512026c047005e00642a080050a16166c42c9083009a404c6a18d45011634ea026c00d0032150401780470b36001442c8f950d36016c285800100fe071c026878d2106019c004804f0e521b1469d862f0b2901fe6e68de10116379a02dc98d19c2335c6608ce904da338a027c001008e166c026800d005e00647ca869b000a21643c680670a82142c39486fb009e26342368ce2809f003401780191f2a1a6c0338047000a21643c680010b360134394867b0a1619641d2802f00ce142c02380191f2a001442c878d0002166c026800d0d361ca433d865905d2013c0ca88a701e9013e033878d009a1ca433d86591d7a1a7c1208299032a0dbc307882f132e3d5c6f48d65044e0a12026c76f014a379a023c001000a1ad2017c0190a820024000800d000a2ccc5c88b81038e00bc217895b08623ac45c6859b10b23e548418035004603740658b9316b22bfc5a68ed106120b34023806b05321e02017c00d00122ccc0008b91038e0064002850b17160394046802f0b3e166c42c8f9521062e345c98b5915fe2d3407482cd009d00be000800901ca2e2c00c8b91001a2ccc2858b6101e200bc5c685a11e8e11ac5a686fb00d60b0c012402f803200245c5800d166603c4291802e802f071c7878016805f00340048b3300022e440e3854117021364285852b08e2136c7a5801795fe011c1968099161a005c591402197ee367c28a8ccf1b4a356c6b68d950882071c82940098002003400280090a823a7c7b28663010a1ebc0618b190a56256c0bd816720c242ac01085df06a6187c1d64021825e001e0038a6c801300242cc80010cfa16d4304801b1c1216f400f80210b3e2c8400282bd0a9d002600c8a6d1642000400684d90a56136c0b8817b00123f1c12e8e311cce031c5f98bc5102e20e402d8829048a3402004c001001a14ac0bd8167003229b42a185bb0b6a08d44f680078012000a000c00709f2001418e8001013d004667483a71b85000600384f9001a001418e81e503c203647c38011000240f42cf80bf14da235452a84d9047228441fe8ce91bd2352c6548c7f0ede03cc12c825b0491001e7c380110002001c78a804d017e29b452a85171c9a2842003c02f002213dc31585190b4207a430381ab000d01be2a0861f09e9001e00285a1000e181c300859109b613640a5805680b325bc50c81ef10bd015e1898a2c800f04bc1ad8a7f000e0024536402f805e0164270805713d201bc3038a5f14da001452a85d91d063ef423e88d512e229c449682c90b8e14bc17784db10e201fc192813509b2292203fc6b70d621a943898623055612f418582810d8101be02c8a550002016402b8a6d00de14bc46a8971125a314c86389b480df015c7c38005000201640178a6d14760ff46d390c706b5015e002802f08de015a026cf151e2e1682017c001005e013403781e71e2e16841d885171b6501be002802f003600341de82ff0c9a07840ce808300623dfa026c02f000a0132017c011005d0166008806f00b200be05c802e80df001400084e1025e0fec037882f18c62d5a037c01909b6156c28c8011001a13dc27c839f0bbe037c1bd8e65091a01bc05f810a80b3001405e8057813e013618e8f14805f00340028519077a002c2d0401d8036030c0498267003a00b4128804d0ff9004606880cd0186024c04880050a12004426d82671c79004600e802d002217ec12880568023429406884db005e102400e809309b2146415b851701ee0162000c011019e00b406880cd0a1209ac01785730812030c00e8e0f0056024c048800501362ce4817838b06b604bc3e680011016096c3da4057819e00b4135802f01a21024061801d1c1e006440588010f6a091c3f2401180ae02bc05f8f8714da136428b80fb0022151c6d1405780fe02bc05f835b14da0ba400280b106de0e6402b40b1815e15cc058800d00fe02fc26c80fb06b629b4002850b21aa145c07c40fb85ae08e207cc6290ae640f47c38a5507fa1d8c6f28ce51a8e377c0e282d30ede03cc035808d1ead02c62cf80ae80ff14647c380050ae602bc05f80b90c520c0c17f807f03c202c203fc4d906060bfc00280f90106193403f889281f30c1c18182ff000a0ec426c8517070a17847518297133e383c33e801f0b7a0f6a07bc0850d5502fe002801910b2003404280bd0606136c28c85170a8203dc0f280bf02fd03de28b830300320214002885905d218ac27b845900ca318c2f1875f0daa275c1d480f586de020a05fc84f025d02f600c84db010a3e54006859f0a82136428b82d51886006473289110a2e019426c82d506f606741f38856817313dc27c85a2815f15cc04fc5190b41027675f87550d660c942bc8c4e801f003c7328f3080e726e446d897719be24d202ec56512a900360068693000a136c26985270a4a146c0af85a110b2086c02e86090b72177c1ad836b165a0bea02ec21b001a149c292851b02be1684002885909b6134c29f805d06b6082c0398335067a1ce41b54073800a003429385250a36057c2d0820b10b2020a02ec21b001a149c292851b02be1684002885905d2082c02e8a6d00e6020e1b2836906362fca039c36f00ad0176002800d0d26136c26985270a4a146c0af85a104362164097884f06260bec1b54059940e)) (q (ReplayFast.packedGroup 6 0x8e79989cc803b007453340218a823f7c0dc401d92d6006412090ac80231ec46fb85a4801b0bf4144400980ea13ba002c58f03d213f40da400189a6001426c802109b60024017800100320904097896f062617a466e8aed14f604d443740018012001401784d90042006426d824100460c0c58c800d000a136401080190482136c0048011005e008c776836f0606220c00e83f50002099c1ae82df01c600d4462845f0ae61d14552805907fa2b0a011c86f12de008c0f78a908047313c04e813505210026010801109b200bc00485e90ea61c3c01181ef149629145208a05116628fa01ac9a5155204ba017c0210002003400280259f1a04bc87c838b047d008e4ae813112d9002626d886d0042008c26d84d900220c642f68009004a14bc419801107fa008426d85cd0bc622043a984790f522102012c85b10ba20c41e4883e8013136c01080190a8200440048001001a3e2c2ef8e6b0c12166c2cc885700da0fd428586c7162a0d2c24e86c5166a0b0c19d8445038e14e47b984a90f35008e00d801110ae2ca44364021816a004600680010022005c2cf84db09b203ec8308e1d00120014206840f0066008c06d8435008a328c0ce824110b219bc0108bc510ca21bc419887503aa21c442b86950e16105c24940218022000400b859f081a136c0029061081e011401a80231da2037442c80db00660d6c308883c802f418460b85a0802300040028011086a3ac401d85991be2029421b8de68023008453684d90012000400680110b361664017852b002e023450888d5004a1b1c01f849d06961b1403e816902e609dc161825b162e35e4586403f9e8e02847a240258a8231347a28242802f003400480110b3600bc002895b0b320084000850b1afa2e2c6708de11bba01f402d80411b92350c2a08277058634343d9803f0cd9004601084d900020034002850b0022168407d8017004a013c02680b300fa37846f3895300b63732027cd451a8603bc02d89531a750136027804d0a82254c6868ce104ea00fc07587b30cd90136285804d19c6014466b404f85a2404c6f188590781013607580670a16013402d8ddd078210c475888591f2a00cc06d8c010d3a2fcc7b981a3194d01362858dc9078210c475888591f2a00cc06d8bfb0d3a2fcc7b981a31941009600b84d90022168407d800900020034002850b16662e445c98b8b171a2d3403e83c101e601ac16888591f2a1a747ab401789b200442d080fb001a0004004850b011a005c5998b9117262e345a6807d01e601ac1688f56802f008446a8a1109b200442d080fb0012000400b849d1a92150413a8d12802f003400884d90b4203ec00280211422235402680250002136c53680090a1601f400b404d931a32ec2a08275196100966a58de904ea105c68a85411b9d005e46a8a1100f221c42d080fb002e0b4416982cd0d8a34d468e85410a7a38c405383610ea21eda00bc06714aa02340128ebd01821bec38e871b009a12e4276864b149227f423584190c1e3c241c14011804229b40048001001a0014217859f005e005c03380111afa360c6c2808d1422235403e804f210a348432b825b05a215046b68ea91f9e05a432f817318ca0acc61c404f9b0a35542ae8a708023005c033800d0012167c0178005085e0084000801119c2339c674808d11aa01f4163827904ee3af46588cbb0e3a39ac8428cd5198217dc3254011802e0084000801111aa09e413b8d131a92369473587b106b237041d389e88023005c00680090b3e00bc002842f09b20084285807d002201046a1804784ee2352020c067210a358c31086a10d0218cc32c8237074e34347358dba8023019c536850b011a235413c827700220b1c0208ebd15661c7402340119a2a352c6d38e6b0f620d6400889e8808302340338fbd058e15d475e80c10e3a1c6c026804109e50136559857509e1011e7de8a550083176427685830ab215542a6872f1491005e00680090b3e00bc002842f00421364000850b16662e445c98b8b16c201f4163808d14e223542ae8b59210a090c5a6854100d62e047b9819f002d00be0208b3301e22d82010c001001a00bc023804d0b32167c01d8021008303b40758cc8807700ec22084491bc500ee6f084431bdd008600c8047009a01fc2cf802f00ce0004006850b007600846738d491b0639ac6e081c5074e2a0433d865880770064023804d00fe00bc285800d000215042cc859f00760104002804f017601f46738d83038a070c03d8da51b8231f41d2833b025d01fe043808d01122ffc65281b71e1d013e0ec804f05a2361203ec00d038e07340e88c8f18b2136c774404f80ce1ca40ec862f0cf6332403e86591ada3f3c1d2817302d204bc61c8c65064e35e2010c50b001a000400c8541005e011c02685990b3e00ec29f8009009e421483f87b11cd61eb406c839f00363c3c0108337068217046fe8366809f01040338d43197634846a5808d038e0b1c7f286b90cda19ec0cf86591e1e0bbc7ea8be48077019c6e48dcd1aea335c6e7808d088203c40e382c71fca1ae433d819f0cb23c3c1d38bfb1b6a365401d826903b234ea026c047005e019c00c85410002003428584db00fe013405285a10bca3d1c0278dc91aea34ec66b808d04ee0b0c0e382e71cde2fec14c855a809f17940528041009e016c6bf8ddd19c6) (ReplayFast.packedGroup 6 0x1b1c02a806b02d22cd41618eed0a720d843cc8149093a029406a4041807a0c0c0218011005e166400d807122420d841ae85d102a6320422d802106961a4c59081b8807b010c000801d0016281c1db803d1dda07ac1a38a10807b010c2f080110036002c851835d051a195429f85c108f6019a017c2e11b2e143a008c001003a002c0218303074a0a642d282b91642004400d85411e9611d41da8f0f01c2141445d836f0b423e140c68573083a3874185802f1186268c50383b7007a29b451e825b065d00f61fd804114c100be2b986c70d8a2c5424e82c300d604e40e380d50e8a1394530400b89ae010c181800b0572099c03480091175002e26b803d005e4484037800b037216ec1c08542805f0d6401783b3007a135c26a800100de06e40058b210b76122c2a1902f012901be01e90a3049e09343ba800b808600bc1b08303001613446cb856716c9002e004800a807b0024021800120021df418181f709aa12d401e84d7005e04dc05e83610bc213442dd81250cfa06c40bf403d8002400401784d709aa010c1d98107007a025c1b0838509a2178425a85bb091619f40d88184805f01c41ac84d701363bb418190a30d5200bc10485330ef60a2c06f402f89ae026c6fb8eed00e2135402183032146000425a86a900420584104817502d617840179001182e025c371806f00321a0a037c06f0d9500be26b809b1dda010c18182e1142a165c830802f007e066429f84888087428c1c5804280d30c0c59f85a480cf000426f405192de23fc2b882a4808b393c2d88286805f020c03283ba805b00042ef80d30156092c59c8f8d07321db486a81e90b1e389c01580d30002144c25a802d08e6014427e860d0742078c097835b18da29b40c780e2805b034c064802d0a7e15041bd907f1ffa00bc0228e8311aa00ac00084b5173e144c06980ab0362019c1cc831080cf182c306859b168e138455f89db1466155c430404581a604bc1898f8d073217042658a8c805f3994029808d062a0e641a7402d818e03240158001096a144c06980a1003209ac14b88d5005a04f47cd85ff125900b674184b51012438c033859f0b360d6c452860b067605fc0968395143626fc503401587de0052015c08900d201140698001005600b426a802f0b420c842c8889319f60236097809c805b011428380d30abe00ac078808900d2000400c8543146a137401684d5005e28442d08f45011a059c0bd88510139023604c86c700aa1b1458a8273011500b62dd84a70ffa0512015c0450a0e02241f883ef0a820064015808d005a1374859402d8a0e150400c8a1114da24b452a83fd0a6d00ae5368541005a024c015808f01861f943da87bd100202cc7e383fd0cae0a7a046c0690a7a126c2e083ef07e2212a044c069008a00042cd83d5114e2c14304406989aa034c02285b50a0e177c1ad812f0002022453685df0c0229fc508806900060ff40468da48113141c1ad812f0cfa02243d8809c811329b452a8a1111aa0ff46808b6d04ea09e400187c31ad9011600080450b6e16fc2418088808b037429e83f107de03bc2e0804507162762077c00109aa036407780dd09ba034c2dc85df01ea38f43618e99093e0a5c0bf80310412067207ac53d0cfa1a5c7e48603077903be25280dd89aa000406c80d301ba163c44980ee81e312147b040ef8d8616e451840dd81a6000406c889307162892069c00103e603743f3823d0a66034c26a842a81bb14cc06e80ef0a8503763f3823d07e60372077c44d05aa0376077800103e60372077c001096903761ce812b1bee1f9c70e85890a6615442fa835b1882000c6d18db30a8e0b442bf873f0c66037410787d281bb16242998d6f0cfa3ab45b940d981b203741c88591215103b641381ef126d03ae18b84f4812b355c8694087810e0252074c0870c39039604384248183021c06040d5810e3a52059c0d504d5016e00080b300b5038e171806881a3139c27689c2819f067405acff9016a0ef411f84fb09fa168a05ac5b9016a0d9a05fc39b115502d610b82091ff207a4262860e811b29b42b4802309c601a64e2806911cd0016002860a81133c0438b841a810f1fec0438755017d021e3e080870e2a1acc044808d016a090418f85b109aa13043f740878fd6023404487151fd619cc04387ef0f8206b426b8794817f39843fa40bd89861ad2026c001009a006a05dc01901730e1481d88591f4d02d600c87fa816733f42628f8c81633afc27487530e1e38043b982d3095a010445980af87ee30f2053c87113d207d4533409f93b20bc41b4409d86b6001a04dc30308e9026619c87ed082e2c2a048c56b0d1a15ba045c8c1102e07d4479408384d641fc51a405f83b6017a03fc5eb004d01f65c38d4104ee35ea03dc25b1a9101e660b8dd080eb368c7c38db080db096c00182e30f860ee2033c6d10375018e87084a70b7e121c45684f50a9e0a0c1178c1280b7177c67e839919f63e340f081330c1501662e1805b1d7e1d5402c8063189e15c454e4063a132251202dc82f128e0ca40a0405989d2139c7a68685152d01460f480df0c160b642d0404f9f9e2d9a026c1f30155012e0fa8135206a1c3436a86790d760ebc1d58ea50c4a0c92004cccb00110116049884a8083173c3f8403f88aa018a01dc5cd009500d615082a3035d00be2cc85530c11))) (q (q (ReplayFast.packedGroup 6 0xe201fc12f000e00ac00d80010186032406383071902168408380191cca0dec2a08ffd09aa00944ca85bf06fa0ef4253836f029a01643b940258b722652002c00514be00fc0128a60807f00142fa801a800b000401f800513c100fe52c8a5f007e007c5308ebf0eba1c9c43481f52052293201fca5d0bd21d541bf8685007d0016002800114b1001652f800514c241ac021804114be0014530877306de088a021c50b0082297c0028a61008601643b9836f1d9640ec77486f1187d010e024804194be25a400c82410e6a26b201fc007124900f63a289eb10e6334c5344033942200cc00381ce8067284401985e90ebe1b5401e801f0002006c46188571416012458989d6807b007c00d8001142200cc003891b123e2074024890b1542281a019ca1113460064120873512b900c600f805b005100be2f487550b861cf42f885ed092e25ba012c025000204ea014c005025d0096002801f025d008e0058fc4803f001c069400b871631c47fc8217042a0e2c05a838b1ff2085c108821b18e2007c01185b90d8638a4202819d01be00c4598800b052d008e1c58ff91e02182c115805e803f004406940058022001200bc96f0ae222644b780510d1e23ea002c04d0032005c00f838b0c163c0400284631c521afc71e4017803e0e2c30580171e023fe412f800509b613e4115846301be38a4717821d0b7e0c6c3a38bed02b221da00fc00101a6001406c85b901560e2c71e86c3052e00c40678c710e2e009200bc60d08ba182a005c1e920010016005838b1ff202d430684c5000a085c2fc400b8016034a009c3a506b6004c26b800109ba23b447988e7096a028c2718074802722dc00088f3102e004c47c88ab002e237c02588e6802f001c0154013803e0cfa003c011000e0024006805b0f620232006c009000e150429f824d049e0004006801315f20c4c3c1802f00460cf4511836507c60ab400b40238002001c004800d00260c4c29f8af9049e0934017877500461e0c00d80110a8200cc7c3815b07c62b640cc84d51f1200a2019c007049e09343ba85410002135426884b518ce066c62084f5140201e41f1402f807e056c35a40239eca02148788e9e8027001c00480110a82093400d84ab011900360038541049a006c25580090022023400680c70192030c00d8011000e14fc12783130026008c15880a916422cb41b5883d1dd237f4019818302f9008e009800d0196001c061840f00123ac400083050a82006c15c83610046137c003824d0a8211ec078878680470c4c12684b508f603c40a180ea802700340658007049a103c19380010a0a0c1407080c70026150400d84ab0022002412090e900ae061c7748151033a1724086802308c23d941aa905b09be05340178a6d027234e44f4890306ee0de4314857d01d22aea011c00d060a008a01cc86b05e621ca010cc5519da30247ed8c82801b001c2a0824d003612ac0048011001a033406d8eb1011a0e5c0cb8057163a13d2006c00700363d2c0068e9f0a82093425580090022093c000821f00720d6c09783a30006027c01082ad165e011c6624039800e006c7a5800d00260024008800115f2037c27f86b500720ab42cf883d16a6117a01cc0070012000457c824d09fe1ad4008801b043e150401184611ef2137c23d80f109ea1e1c003853f06262be412680010036137c23d85c10b9213fc1938e9f002615042558009048205342508155062e061c0178a6d0272240c2ba8a5515663bec55e402f8bd21d543598715005e16c418f896b20162bca017c02f076e00e2017c02f007338ec25e8a58805f02dc0178a65083e293a017c49520d5008e2d08013803600240008c810026137a004c0070022185c00486990d4e33bc0f6858d1e96031c14740218042022a003c0070046016c00d4023803200045338019142200640038023005e29547c584e121aa15cc0008a6d00220ff41308721014e1442017c01914ea000400c8a67003229b45088a55079a13bc53840238002004400c89e9014e000400c836f00460eac5338a550d9a37fc2fe8a7480470e64003c01106b6001a010ca6d0046096c4d081f51089001e000826f0032001a00fc4e911cd004e0088013025e0d6c53f800680271354830831d0022166c00081f70036087c2cc895b0026006409c8a11003e2c8415e401f893a3f7c15e4013a0c2004c00d859b049a3a7c2a080f109ea05140aa801f02f9004e6658012803f0a6400085411e8e3a7c00f859909fe418425a8b4711860edc2eb807d1736353c3388d88803f00442cc8e9f0a8214fc8528573064e0934000847b20c20c4c0c685c1063a256c0a983e306860cf410f84350f0e31240a6801f076e0fec508401f962a1b1c00ec0e51441004609b802120020074127802f08fe010c00d80010016428c00880711dda05e40b5803c80230044005804300360084800801d0a7e00bc23f800121460d7426f847b11c900760109001005e1184021801b0002007400581b90a8603f42dd85bd16363a3c26f80190efa007c2538a6d033a053401c836706de0c0452f402f8086006c2a0858103710086017854103721664021801b0042031445d402f8082010c00d800b2146000423f802f02f605bc59081b9049e00f629d84de805f010401e8303008600440178599210a0004005906106060e9414c86c5168e) (ReplayFast.packedGroup 6 0x17ac39e81f5001d00d62f58038800725ac00580350bd6007c001804480ff002c01f80870049007e00d8067000e0004034806f00ee021400f804900ca1dfc0354073826a0222025ce0300e500c62b080788013012c018807f00110216045806e80eb01d40184037806e0a542b6856f08ae24ba03ac02f026a00b202dc08500bd015e02a804b048a0022021c44b125d00ce03a803509c600e2007c6cf001d00ae1fe80328037002c00d400f9daa003a00fc06700c201640318083003e00aa011c72b0daa3b54014401f8bd6002c01e401380ae07d4021400b800e002c000801f0155002e009805b0016001c031806700f201a413d806a8027004c00588b88027016c009400b800e00040f9838b1c7a008c00590f90b36182c30784c50b72078409488e8811704d402c408983ea00aa001c0031119004e001801280bb000c02e4085800602fa041c003014d020600181b280fb000c2b24079800629b203bc0031d0501d60018c3480e7000c4e240718006260a037c003149101ae00189b480d3000c4964067800625c2032c00314a9018e00189e880c3000c533405f8006205a02cc00310e1015e001882880ab000c4bd4051800626f2027c00311e5013600188f88097000c49c40478006252a021c003122500fe001894e807b000c53a403980062a9a01ac003158100c60018a92805f000c4ce402d8006225a014c00311a9009600189408043000c473401d8006240200cc0031071003e00188aa801b000c44240098006237a002ca71000700c400d8003001200b2001c02d0066000c00f800118e61d4c387896b12e600144b6896506ae259a002c003000225ac019802d0aa2135400280b112cd000e014800d048a00842f4875b1d86000c00c8e65005a007c01482cf05de09fc03b803300022bf47c784b5009e167c00b400389aa0064732802d15fa00cc2998003045a156c00f8001001a00a412285e90eaa1acc192812d063e16c438a86a3064e024427f82811dc2018402980250696005c362849d02d205e403580390a72132458a800f0ece0d84220801d055100360068021805a0124001400d800200641208735005a007c63987550eb61acc761831f064a16a4187802f025a0064732802d006600347c78afd096a24340108ee100a6005c2a584c715c6013c555858b074e2ac2010c90d096a00b400c8e651f1e2bf4019812d003e14cc11682410ab61544014898f0ae616642cd8b4713961de43498e9f00d609fc0708ad7006a0594010803d201a330c67581d3023100f61d3803c806b357c5fc8be319a100be0168e6515fa1354019801f1cca14cc048803509fe3b841f88053004a1272016c003017600fc0178007037e001c01f802f0bd200c400080ad052200cc26a8e93121e1d743938059000a06440168866807f00c400d402f80320904017402d8ea637fc3aa8715007e13b443d85551c4100a600380470052001c02380430b8623dc45086851d9100a60168028808f010c00f88d68087010c0258ebf0eaa1d4c3ae87070e2a37fc3938047000a139c57b8a831cee1254564902b0ee619840e5844305a603cc3d180c0808f011c26b88108097011c40884dd1191011e2e58043003209042f487550eba1acc38a88a30e4e07bc789831f119216c426a82f90009010e00088ce80831354002403f8ea61c3c6ff87550e2a3884276803f05a6397a01fc47d095a3964057887a806b001446c8946805700ac31381ae805717cc75286750cee39143698325006a0eba00bc0650065000e00180310036003400385e90eb61cc4015896f188e401c2b88016805700c42f4875b0e621d54359803f03de00ac86288dd0652227a01fc031112a401c01f884307da03b201fc571007e2032015c1ef005500fe41588250452206a00bc00712de158c00b402b8eb61cc43aa86b30062170c039803f005619444be403f93761a14484402b8eb61cc43aa86b30062096c1028c3319be0b94248400d8032150400180310036000426f80190a66000c018800d1cca2bf406b801b05aa000425a802b000600c42f08001096a00640068e6515fa006c0198b4700a6383c5f68ee1018e16fc7c2808106d500ae019898f20463b84213805300ca1df41aa8ab6800700cc003802b0036000c29980191cca2bf401f90bf0e8e3b841188acd012100fe2ad85411cca14cc015800109aa02447708053004a01941a581790bc213fc24c849d0ffe105401c40258b3208cc811400f800a12ec260898b030e0c9454281a502f214b2001c001000e04bc00c85411cca00fc74f8033000621647158ffd001e0ef41dc854b02f20192001c12f0002001c015801b003213542a087b106f6399401f8e9f004a0da41c38002804b00140198ee9033a078406d877d0712102451080650d8a14e424e814d06560342001c12f0002001c015801b0032135444185411cca424c01f853f06d23dc41c489a5217e000c031859b0b3e103430d845e8007001c00c9093007e037c21a802b00360dec09784d5033a15043d88e651d3e156c000802500060104007c00f21ba1682020c12f006612fc1d9836880070e94019817902c6000c20681f700d6354c29687c7061a0b0414e80e701a90096003802b003600641bd812f09aa067401f8e9f0ab615047329093000200cc01289950b7e0df41de84a7029a0dbc2068773150a)) (q (ReplayFast.packedGroup 4 0x184041805900462b6a001c01100060104001800b0002080c0198005002a103403c802900120d6403c826f00ca01ac015807a801301940158da4800b002c001800100f20904732909306f6150429f840d0082001402480370bc2014c00680170012019a006c5990086408a004c003006600ec24c85c106160c7c358870f00ca00ac60540058006010403b800500f202e4032806700d611f42e38d028007006c001800d001e0d6400180110016007c00c801300aa00240284019806a012c0384013a06a1c344df86bb0bd616b4017803f1c4a0132007c00300220034005808100ea0d6402e805b0bd6007c0138066801b000c007800d003202e4009401980060124009c06b00da01e2007c0030002003c4b5800b005e2e7c00f838f00e1003e000800d00060044005801f001e091402b803f008e17ac00d80811c0601fa007c01b000600440068acf173e002c00f87490e7a1d3c2d78e450eee1cdc040807519be389403e830b009200c4002400d80020084001800b009a2e7c00f838f009d000e031801b173e002c00f800700de0004001800f0026003400c85af0112091402f40198bd616b401a804d07f200b2006cb9f0016007c03a85eb0e7a1ddc0064013801600fc04080131eee0092006c073001a00b43998086801f002c0178019003a) (ReplayFast.packedGroup 0 0x70006018c000800b007a01a400d800300ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29563 : (runProg 6 (evenMask 217) (s29563,get4 s29563 0) p29563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h38 h44 h64 h76 h84 h90 h93 h94 h102 h107 h114 h116 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u114 Z2693 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2703 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2704 114) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u114 Z2809 114) 120) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u46 := (R u110 Z2348 110)
  have good : Claims4 f s29563 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4616 u107 107) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z783 u12 12),Z5649,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1787,Z7017,Z1787,Z1787⟩,Z3254⟩,⟨⟨(R Z166 u12 12),(R Z5021 u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1023,Z5764,Z1023,Z1023⟩,⟨(R u57 Z2099 57),(R Z7283 u44 44),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3472⟩,⟨⟨(R u71 Z366 71),(R (R Z5206 u90 90) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1222,Z6726,Z1222,Z1222⟩,⟨(R Z2449 u107 107),(R Z7524 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3692⟩,⟨⟨(R u76 Z596 76),(R (R Z5383 u90 90) u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1578,Z6856,Z1578,Z1578⟩,⟨(R Z2848 u56 56),(R Z7714 u44 44),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3899⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4928 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,(R (R Z5673 u100 100) u107 107),Z811,Z811⟩,⟨(R Z1893 u38 38),Z7074,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3326⟩,⟨⟨(R Z272 u38 38),(R Z5072 u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1088,(R (R (R Z5809 u107 107) u115 115) u124 124),Z1088,Z1088⟩,⟨(R u110 Z2175 110),Z7370,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3525⟩,⟨⟨(R u65 Z424 65),(R (R Z5258 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6771,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2489,Z7581,Z2489,Z2489⟩,Z3758⟩,⟨⟨Z653,(R Z5441 u124 124),Z653,Z653⟩,⟨Z1598,Z6884,Z1598,Z1598⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7749 u28 28),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4955 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,(R (R Z5709 u38 38) u102 102),Z864,Z864⟩,⟨(R u7 Z1992 7),(R (R Z7133 u28 28) u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3376⟩,⟨⟨(R u7 Z317 7),(R (R Z5125 u84 84) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5852 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2320 u46 46),Z7427,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3579⟩,⟨⟨(R u76 Z477 76),(R (R Z5283 u107 107) u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1376,Z6799,Z1376,Z1376⟩,⟨(R u116 (R u114 Z2602 114) 116),Z7609,(R u116 (R u114 Z2602 114) 116),(R u116 (R u114 Z2602 114) 116)⟩,Z3823⟩,⟨⟨(R u7 Z707 7),(R Z5473 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6918,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7779,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R (R Z4271 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5000 u100 100) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z940,(R (R Z5731 u38 38) u102 102),Z940,Z940⟩,⟨Z2030,Z7220,Z2030,Z2030⟩,Z3427⟩,⟨⟨Z334,(R Z5156 u84 84),Z334,Z334⟩,⟨(R u71 Z1171 71),(R Z6519 u44 44),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2401,Z7468,Z2401,Z2401⟩,Z3642⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5361 u90 90) u100 100) u124 124),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u93 Z1487 93),Z6832,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2741,(R Z7649 u28 28),Z2741,Z2741⟩,Z3866⟩,⟨⟨(R u71 Z746 71),(R (R Z5600 u38 38) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z6961 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z3069 u107 107) u115 115) u124 124),Z7820,(R (R (R Z3069 u107 107) u115 115) u124 124),(R (R (R Z3069 u107 107) u115 115) u124 124)⟩,(R Z4484 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4702 u115 115) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z790 76),(R (R (R Z5655 u38 38) u100 100) u102 102),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7031 u44 44),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5032,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1051 93),Z5773,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2126 121),Z7294,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3495⟩,⟨⟨(R u71 Z370 71),Z5212,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1229 u84 84),(R Z6738 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2453 u107 107),Z7539,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3710⟩,⟨⟨(R Z620 u29 29),(R (R Z5392 u90 90) u115 115),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1582 93),Z6862,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u120 Z2853 120),(R Z7727 u44 44),(R u120 Z2853 120),(R u120 Z2853 120)⟩,(R (R Z3931 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4935 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z825 1),(R (R Z5682 u100 100) u115 115),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1914,Z7081,Z1914,Z1914⟩,Z3337⟩,⟨⟨(R Z295 u102 102),(R (R Z5084 u84 84) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1097 u30 30),(R Z5818 u115 115),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2207,Z7382,Z2207,Z2207⟩,Z3546⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5263 u38 38) u102 102) u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,Z6779,Z1355,Z1355⟩,⟨Z2498,(R Z7590 u28 28),Z2498,Z2498⟩,Z3763⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5454 u38 38) u102 102),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6888,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2941 57),(R Z7754 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4980 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z887 u50 50),(R (R (R Z5715 u38 38) u102 102) u124 124),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u7 Z1997 7),(R Z7148 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3384⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z6003,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u110 Z2330 110),Z7437,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3611⟩,⟨⟨Z493,(R Z5293 u115 115),Z493,Z493⟩,⟨Z1386,(R Z6808 u28 28),Z1386,Z1386⟩,⟨(R Z2634 u52 52),Z7615,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3833⟩,⟨⟨(R u7 Z716 7),(R Z5486 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1668 1),Z6925,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z3018,Z7797,Z3018,Z3018⟩,Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5004 u38 38) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z5737 u38 38) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7249 u28 28),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3443⟩,⟨⟨(R u7 Z338 7),(R Z5165 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z6639 u44 44),Z1182,Z1182⟩,⟨Z2407,Z7473,Z2407,Z2407⟩,Z3649⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5365 u38 38) u90 90) u102 102),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6839 u28 28),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7688 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3875⟩,⟨⟨Z754,(R (R (R Z5606 u38 38) u102 102) u124 124),Z754,Z754⟩,⟨(R Z1734 u38 38),Z6975,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7826,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,(R (R Z4514 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z796 76),(R (R (R (R Z5661 u38 38) u100 100) u102 102) u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1819,Z7060,Z1819,Z1819⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5050 u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1060 93),Z5785,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2145,Z7302,Z2145,Z2145⟩,Z3503⟩,⟨⟨(R u1 Z392 1),Z5240,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),(R Z6744 u44 44),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7548 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3722⟩,⟨⟨(R u93 Z631 93),(R (R Z5398 u90 90) u115 115),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1588,Z6866,Z1588,Z1588⟩,⟨(R u120 Z2860 120),(R Z7736 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4940 u90 90) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z5689 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1922 u102 102),(R Z7097 u28 28),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3352⟩,⟨⟨(R u7 Z302 7),(R Z5094 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1108,(R Z5831 u115 115),Z1108,Z1108⟩,⟨(R Z2213 u44 44),Z7404,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3563⟩,⟨⟨Z450,(R Z5268 u107 107),Z450,Z450⟩,⟨(R Z1364 u28 28),Z6785,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2521 57),(R Z7594 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3789⟩,⟨⟨Z680,(R (R (R Z5459 u38 38) u102 102) u115 115),Z680,Z680⟩,⟨Z1637,Z6892,Z1637,Z1637⟩,⟨(R u57 Z2947 57),(R (R Z7763 u28 28) u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4182 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4987,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z5720 u38 38) u102 102) u107 107) u115 115),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),Z7155,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3390⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z5143 u38 38) u84 84) u102 102) u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z6387 u44 44),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2347 u125 125),(R (R Z7449 u28 28) u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3616⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5316 u38 38) u90 90) u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1390,(R Z6814 u44 44),Z1390,Z1390⟩,⟨Z2719,(R Z7629 u44 44),Z2719,Z2719⟩,Z3854⟩,⟨⟨(R u7 Z723 7),(R Z5502 u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z6933,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z3022 57),Z7803,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4423 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5010 u38 38) u102 102) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z969 u115 115),(R (R (R Z5748 u38 38) u102 102) u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u120 Z2076 120),Z7265,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3449⟩,⟨⟨(R u7 Z342 7),(R Z5174 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1199,Z6715,Z1199,Z1199⟩,⟨Z2425,(R Z7491 u28 28),Z2425,Z2425⟩,Z3661⟩,⟨⟨(R u76 Z587 76),(R (R (R (R Z5371 u38 38) u90 90) u102 102) u124 124),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1558,(R Z6843 u28 28),Z1558,Z1558⟩,⟨(R u62 Z2781 62),Z7698,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3879⟩,⟨⟨Z772,Z5613,Z772,Z772⟩,⟨(R u114 Z1758 114),Z6984,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u62 Z3181 62),Z7834,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4526 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4920 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z802 76),(R Z5668 u100 100),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1839 u44 44) u52 52),Z7067,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3321⟩,⟨⟨Z268,(R (R Z5057 u84 84) u90 90),Z268,Z268⟩,⟨Z1076,(R (R Z5794 u107 107) u124 124),Z1076,Z1076⟩,⟨(R u110 Z2163 110),(R Z7322 u28 28),(R u110 Z2163 110),(R u110 Z2163 110)⟩,Z3517⟩,⟨⟨(R u65 Z415 65),(R Z5250 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6759,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u110 Z2482 110),(R Z7557 u44 44),(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3739⟩,⟨⟨(R u93 Z641 93),(R (R Z5413 u90 90) u124 124),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1592 93),Z6877,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R Z7744 u28 28) u44 44),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨Z35,(R (R Z4950 u90 90) u124 124),Z35,Z35⟩,⟨(R u65 Z853 65),(R (R Z5701 u100 100) u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1984 7),Z7121,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3359⟩,⟨⟨(R u7 Z312 7),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5845 u115 115) u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2310,Z7415,Z2310,Z2310⟩,Z3569⟩,⟨⟨(R Z461 u12 12),(R Z5275 u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1372,Z6794,Z1372,Z1372⟩,⟨(R u121 Z2550 121),Z7602,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3808⟩,⟨⟨(R u110 Z693 110),(R Z5468 u115 115),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6896,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2957 121),(R Z7772 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4211 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4992 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z924,(R (R Z5725 u38 38) u102 102),Z924,Z924⟩,⟨(R u71 Z2021 71),Z7195,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3417⟩,⟨⟨(R u71 Z330 71),(R Z5150 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),Z6423,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z7463,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3632⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5341 u38 38) u90 90) u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u76 Z1426 76),Z6822,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2731,(R Z7644 u28 28),Z2731,Z2731⟩,Z3861⟩,⟨⟨(R u71 Z739 71),(R Z5590 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),Z6941,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z3032 57),(R Z7812 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4471 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨Z160,(R Z5016 u115 115),Z160,Z160⟩,⟨Z982,(R Z5754 u107 107),Z982,Z982⟩,⟨(R u57 Z2089 57),Z7273,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3458⟩,⟨⟨(R u71 Z362 71),(R (R Z5192 u84 84) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u56 56),Z6720,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2437,(R Z7512 u28 28),Z2437,Z2437⟩,Z3670⟩,⟨⟨(R u76 Z591 76),(R Z5378 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1563,Z6848,Z1563,Z1563⟩,⟨Z2839,(R Z7708 u44 44),Z2839,Z2839⟩,Z3883⟩,⟨⟨(R Z779 u12 12),(R Z5630 u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1768,(R (R Z6997 u28 28) u44 44),Z1768,Z1768⟩,(R Z3232 u64 64),(R (R (R Z4546 u38 38) u102 102) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4619 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z784 u12 12),(R Z5652 u124 124),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1788,(R Z7018 u44 44),Z1788,Z1788⟩,Z3255⟩,⟨⟨(R u76 Z178 76),(R Z5025 u107 107),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1044 u29 29),(R Z5769 u115 115),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2115 121),(R Z7287 u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3475⟩,⟨⟨(R u71 Z367 71),(R Z5207 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u120 Z1223 120),(R Z6727 u44 44),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2450 u107 107),(R Z7526 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3694⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1579 u29 29),Z6858,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2849 u56 56),Z7715,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4929,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5675 u100 100) u107 107) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1894 u38 38),Z7075,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3327⟩,⟨⟨Z287,(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),Z287,Z287⟩,⟨Z1089,(R (R Z5810 u107 107) u115 115),Z1089,Z1089⟩,⟨Z2177,Z7372,Z2177,Z2177⟩,Z3528⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5259 u38 38) u102 102) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1312 u28 28),Z6772,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u110 Z2491 110),(R Z7584 u44 44),(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3759⟩,⟨⟨Z654,(R (R (R Z5443 u38 38) u100 100) u102 102),Z654,Z654⟩,⟨Z1604,Z6885,Z1604,Z1604⟩,⟨(R u57 Z2938 57),(R (R Z7750 u28 28) u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z4145 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4962,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z866,(R (R Z5710 u38 38) u102 102),Z866,Z866⟩,⟨(R u7 Z1993 7),(R Z7134 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3378⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z5127 u38 38) u84 84) u100 100) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5865 u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u110 Z2323 110),(R Z7430 u44 44),(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3606⟩,⟨⟨(R u76 Z479 76),(R Z5284 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1377,Z6800,Z1377,Z1377⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z7612,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,Z3824⟩,⟨⟨(R u7 Z710 7),(R Z5474 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,Z6919,Z1659,Z1659⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7781,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨Z87,(R Z5001 u100 100),Z87,Z87⟩,⟨Z942,(R (R (R Z5733 u38 38) u102 102) u115 115),Z942,Z942⟩,⟨Z2035,(R Z7223 u44 44),Z2035,Z2035⟩,Z3428⟩,⟨⟨(R u7 Z335 7),(R (R Z5157 u84 84) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z6587 u44 44),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2402,Z7469,Z2402,Z2402⟩,Z3644⟩,⟨⟨(R u76 Z579 76),(R (R Z5362 u90 90) u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u93 Z1490 93),Z6833,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2745,Z7667,Z2745,Z2745⟩,Z3868⟩,⟨⟨(R u71 Z748 71),(R (R Z5601 u38 38) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,Z6963,Z1706,Z1706⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7822,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,(R (R Z4506 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4704 u115 115) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u76 Z791 76),(R (R (R Z5656 u38 38) u100 100) u102 102),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1814 u100 100) u115 115),Z7054,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5034 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1053,(R Z5779 u115 115),Z1053,Z1053⟩,⟨(R u121 Z2128 121),(R Z7297 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3498⟩,⟨⟨Z386,(R Z5235 u100 100),Z386,Z386⟩,⟨Z1235,Z6740,Z1235,Z1235⟩,⟨Z2454,Z7541,Z2454,Z2454⟩,Z3713⟩,⟨⟨Z621,(R Z5393 u90 90),Z621,Z621⟩,⟨(R u93 Z1583 93),Z6863,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u120 Z2854 120),Z7731,(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4936,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z827 1),(R Z5683 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1919 u102 102),Z7088,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3339⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5086 u84 84) u90 90) u124 124),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1098 u30 30),Z5819,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2209,(R Z7392 u44 44),Z2209,Z2209⟩,Z3547⟩,⟨⟨Z436,(R (R Z5264 u38 38) u102 102),Z436,Z436⟩,⟨Z1358,Z6780,Z1358,Z1358⟩,⟨(R Z2505 u128 128),(R Z7591 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3764⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5455 u38 38) u102 102) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6889,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2943 57),(R (R Z7755 u28 28) u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4982 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z888 u50 50),(R (R Z5716 u38 38) u102 102),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u71 Z2007 71),Z7149,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3385⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z6015 u44 44),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2334,Z7439,Z2334,Z2334⟩,Z3613⟩,⟨⟨Z512,(R Z5296 u124 124),Z512,Z512⟩,⟨Z1387,Z6810,Z1387,Z1387⟩,⟨(R Z2635 u52 52),Z7617,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3835⟩,⟨⟨(R u7 Z719 7),Z5487,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z6927,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z3019 57),(R Z7799 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4350 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5005 u38 38) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R (R Z5743 u38 38) u102 102) u115 115),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z7250 u28 28),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,Z3445⟩,⟨⟨(R u7 Z339 7),(R Z5168 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1183,(R Z6675 u44 44),Z1183,Z1183⟩,⟨Z2411,(R Z7479 u44 44),Z2411,Z2411⟩,Z3651⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5366 u38 38) u90 90) u102 102),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z6840 u28 28),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7689 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3876⟩,⟨⟨Z758,(R (R Z5607 u38 38) u102 102),Z758,Z758⟩,⟨(R (R Z1735 u38 38) u50 50),Z6976,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7827 u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4515 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4912 u84 84) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z797 76),(R (R (R Z5662 u38 38) u100 100) u102 102),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1822,Z7061,Z1822,Z1822⟩,Z3317⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5052 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1064 93),(R Z5788 u124 124),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7303 u44 44),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3505⟩,⟨⟨(R u1 Z395 1),(R Z5245 u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6745,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7549,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3733⟩,⟨⟨Z632,(R Z5399 u90 90),Z632,Z632⟩,⟨Z1589,Z6868,Z1589,Z1589⟩,⟨Z2865,(R (R Z7737 u28 28) u44 44),Z2865,Z2865⟩,(R (R Z4077 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4941 u38 38) u90 90) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R (R Z5691 u100 100) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1923,Z7100,Z1923,Z1923⟩,Z3353⟩,⟨⟨(R u7 Z304 7),(R Z5095 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R Z5833 u124 124),Z1114,Z1114⟩,⟨(R u76 Z2281 76),(R Z7407 u44 44),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3564⟩,⟨⟨Z457,Z5270,Z457,Z457⟩,⟨(R Z1365 u28 28),Z6786,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z7596 u28 28),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3803⟩,⟨⟨(R u110 Z682 110),(R (R Z5460 u38 38) u102 102),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1638,Z6893,Z1638,Z1638⟩,⟨(R u57 Z2948 57),(R (R Z7765 u28 28) u44 44),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4183 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4989 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z919,(R (R (R Z5721 u38 38) u102 102) u107 107),Z919,Z919⟩,⟨(R u71 Z2016 71),(R Z7163 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3412⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5144 u38 38) u84 84) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R Z6409 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7453,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3618⟩,⟨⟨Z519,(R Z5323 u90 90),Z519,Z519⟩,⟨Z1391,Z6818,Z1391,Z1391⟩,⟨Z2720,Z7631,Z2720,Z2720⟩,Z3858⟩,⟨⟨(R u7 Z725 7),(R Z5504 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z6936 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z3029 57),(R Z7808 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4427 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5011 u38 38) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,(R (R Z5749 u38 38) u102 102),Z971,Z971⟩,⟨(R (R Z2078 u100 100) u102 102),Z7267,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3452⟩,⟨⟨(R u7 Z343 7),(R (R Z5176 u84 84) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1203,Z6716,Z1203,Z1203⟩,⟨Z2426,Z7494,Z2426,Z2426⟩,Z3663⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5372 u38 38) u90 90) u102 102),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1559,(R (R Z6844 u28 28) u44 44),Z1559,Z1559⟩,⟨Z2825,(R Z7701 u44 44),Z2825,Z2825⟩,Z3880⟩,⟨⟨Z773,Z5616,Z773,Z773⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6988 u44 44),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7843 u44 44),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R (R (R Z4534 u38 38) u102 102) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4922,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z803 76),(R (R Z5670 u100 100) u124 124),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1842 u44 44) u52 52),Z7068,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3323⟩,⟨⟨(R Z269 u38 38),(R (R Z5061 u84 84) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1077,(R (R Z5797 u107 107) u115 115),Z1077,Z1077⟩,⟨Z2164,(R Z7355 u28 28),Z2164,Z2164⟩,Z3519⟩,⟨⟨(R u65 Z418 65),(R Z5251 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6760 u44 44),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u110 Z2484 110),(R Z7568 u28 28),(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3754⟩,⟨⟨(R u93 Z644 93),(R Z5414 u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1594 93),(R Z6878 u44 44),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7745 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4951 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R (R Z5703 u100 100) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1986 7),(R Z7124 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3372⟩,⟨⟨(R u7 Z314 7),(R Z5119 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5846 u115 115),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2316 u46 46),Z7416,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3570⟩,⟨⟨(R Z462 u12 12),Z5276,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1373,Z6795,Z1373,Z1373⟩,⟨(R u121 Z2551 121),Z7605,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3809⟩,⟨⟨(R u110 Z696 110),Z5469,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6897 u44 44),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2961 121),Z7776,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4212 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4994 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,(R (R (R Z5727 u38 38) u102 102) u115 115),Z926,Z926⟩,⟨(R u71 Z2022 71),Z7199,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3422⟩,⟨⟨(R u71 Z331 71),(R (R Z5152 u84 84) u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),Z6431,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z7464 u44 44),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3633⟩,⟨⟨(R u76 Z575 76),(R Z5348 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z6824,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2732,(R Z7645 u28 28),Z2732,Z2732⟩,Z3862⟩,⟨⟨(R u71 Z740 71),(R (R Z5596 u100 100) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),(R Z6942 u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z3033 57),(R Z7814 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5017,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5757 u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2091 57),(R Z7274 u44 44),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3469⟩,⟨⟨(R u71 Z363 71),(R Z5193 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,(R Z6721 u28 28),Z1210,Z1210⟩,⟨Z2441,Z7515,Z2441,Z2441⟩,Z3689⟩,⟨⟨(R u76 Z592 76),(R (R Z5380 u90 90) u124 124),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1572,Z6849,Z1572,Z1572⟩,⟨Z2840,Z7709,Z2840,Z2840⟩,Z3884⟩,⟨⟨(R Z780 u12 12),(R Z5633 u115 115),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1770,Z7009,Z1770,Z1770⟩,(R Z3233 u64 64),(R (R (R Z4547 u38 38) u102 102) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4654 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z785 76),(R (R (R Z5653 u38 38) u100 100) u102 102),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1790,Z7019,Z1790,Z1790⟩,Z3256⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5027 u107 107) u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1046,Z5770,Z1046,Z1046⟩,⟨(R u121 Z2117 121),Z7291,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3488⟩,⟨⟨(R u71 Z368 71),(R Z5210 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z1224 120),Z6732,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2451,(R (R Z7527 u28 28) u44 44),Z2451,Z2451⟩,Z3696⟩,⟨⟨(R u76 Z598 76),(R (R Z5389 u90 90) u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u93 Z1580 93),(R Z6859 u44 44),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2850 u56 56),Z7717,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4932 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R (R Z5679 u100 100) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,Z7077,Z1897,Z1897⟩,Z3328⟩,⟨⟨Z290,(R (R (R Z5079 u84 84) u90 90) u107 107),Z290,Z290⟩,⟨Z1092,(R Z5813 u107 107),Z1092,Z1092⟩,⟨(R u110 Z2180 110),Z7377,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3531⟩,⟨⟨(R u65 Z428 65),(R (R Z5260 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6774,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u110 Z2493 110),(R Z7588 u28 28),(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3760⟩,⟨⟨Z657,(R Z5446 u100 100),Z657,Z657⟩,⟨Z1606,Z6886,Z1606,Z1606⟩,⟨(R u57 Z2939 57),(R Z7751 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4146 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4964 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z875,(R (R (R Z5712 u38 38) u102 102) u115 115),Z875,Z875⟩,⟨(R u7 Z1995 7),Z7145,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3380⟩,⟨⟨(R u71 Z319 71),(R (R Z5130 u84 84) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R Z5868 u115 115) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u110 Z2325 110),(R Z7434 u28 28),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3609⟩,⟨⟨(R u76 Z481 76),Z5285,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1379,Z6801,Z1379,Z1379⟩,⟨Z2625,Z7613,Z2625,Z2625⟩,Z3825⟩,⟨⟨(R u7 Z713 7),(R (R Z5479 u107 107) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),(R Z6922 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7791 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4325 u38 38) u102 102)⟩⟩,⟨⟨⟨Z88,(R (R Z5002 u38 38) u102 102),Z88,Z88⟩,⟨Z943,(R (R Z5734 u38 38) u102 102),Z943,Z943⟩,⟨Z2048,Z7241,Z2048,Z2048⟩,Z3430⟩,⟨⟨(R u7 Z336 7),(R (R Z5158 u84 84) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),Z6609,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2403,(R Z7470 u44 44),Z2403,Z2403⟩,Z3645⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5363 u38 38) u90 90) u102 102),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6834,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2758,Z7668,Z2758,Z2758⟩,Z3873⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5603 u38 38) u102 102) u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z6964,Z1712,Z1712⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7823 u44 44),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4508 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4904 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z794,(R (R (R (R Z5658 u38 38) u100 100) u102 102) u115 115),Z794,Z794⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z7055,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5040 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1054 93),(R (R Z5781 u115 115) u124 124),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2131 u107 107),Z7299,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3500⟩,⟨⟨Z387,(R (R Z5236 u38 38) u102 102),Z387,Z387⟩,⟨(R u57 Z1239 57),Z6741,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2463,Z7546,Z2463,Z2463⟩,Z3715⟩,⟨⟨(R Z625 u29 29),(R (R Z5395 u90 90) u124 124),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1585,Z6864,Z1585,Z1585⟩,⟨(R u120 Z2855 120),(R Z7733 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4937 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),(R (R Z5685 u100 100) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1920 u102 102),Z7090,(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3341⟩,⟨⟨(R Z297 u102 102),(R (R Z5087 u84 84) u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1103,(R Z5821 u124 124),Z1103,Z1103⟩,⟨(R Z2210 u44 44),Z7398,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3548⟩,⟨⟨Z440,(R (R (R Z5266 u38 38) u102 102) u124 124),Z440,Z440⟩,⟨Z1361,Z6782,Z1361,Z1361⟩,⟨Z2507,(R Z7592 u28 28),Z2507,Z2507⟩,Z3784⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5456 u38 38) u102 102),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6890,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2944 57),(R (R Z7759 u28 28) u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4172 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4983,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u114 Z897 114),(R (R (R Z5717 u38 38) u102 102) u107 107),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u71 Z2010 71),Z7153,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3386⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),Z6299,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2336,(R Z7440 u44 44),Z2336,Z2336⟩,Z3614⟩,⟨⟨(R Z514 u12 12),Z5297,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1388,Z6811,Z1388,Z1388⟩,⟨(R Z2637 u52 52),(R Z7623 u44 44),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3837⟩,⟨⟨(R u7 Z720 7),(R Z5492 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1674 1),(R Z6928 u44 44),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z3020 57),Z7800,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5007 u38 38) u102 102) u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z967 u84 84) u115 115),(R (R (R (R Z5745 u38 38) u102 102) u115 115) u124 124),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R Z2055 u56 56),(R (R Z7253 u28 28) u44 44),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3446⟩,⟨⟨(R u7 Z340 7),(R (R Z5170 u84 84) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1187,(R Z6699 u44 44),Z1187,Z1187⟩,⟨Z2413,(R Z7483 u44 44),Z2413,Z2413⟩,Z3653⟩,⟨⟨(R u76 Z585 76),(R (R (R (R Z5368 u38 38) u90 90) u102 102) u115 115),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6841 u28 28),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7690 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3877⟩,⟨⟨Z761,Z5609,Z761,Z761⟩,⟨(R (R Z1737 u38 38) u50 50),(R Z6978 u44 44),(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7829 u44 44),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R (R Z4519 u38 38) u102 102) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4917 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z798,(R Z5664 u100 100),Z798,Z798⟩,⟨Z1825,Z7063,Z1825,Z1825⟩,Z3318⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5053,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1067 93),(R (R Z5791 u107 107) u115 115),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z2159 u44 44) u46 46),Z7304,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3506⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5247 u38 38) u100 100) u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1276 121),Z6756,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7551,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3735⟩,⟨⟨(R u93 Z635 93),(R (R (R Z5410 u90 90) u115 115) u124 124),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1590 93),(R Z6874 u44 44),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2866,(R Z7741 u28 28),Z2866,Z2866⟩,(R (R Z4079 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4943 u90 90) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R Z5692 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,Z7102,Z1977,Z1977⟩,Z3355⟩,⟨⟨(R u7 Z306 7),(R (R Z5097 u84 84) u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1123 u94 94),Z5834,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z7412,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,Z3566⟩,⟨⟨Z459,(R Z5272 u115 115),Z459,Z459⟩,⟨Z1368,Z6788,Z1368,Z1368⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7598,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3805⟩,⟨⟨(R u110 Z685 110),(R (R (R Z5462 u38 38) u102 102) u124 124),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1640,Z6894,Z1640,Z1640⟩,⟨(R u121 Z2955 121),Z7769,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4184 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4990,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z921,(R (R (R (R Z5723 u38 38) u102 102) u107 107) u124 124),Z921,Z921⟩,⟨(R u71 Z2018 71),(R Z7167 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3413⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z5146 u38 38) u84 84) u102 102) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z6411 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7454,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3619⟩,⟨⟨(R u76 Z522 76),(R (R Z5325 u90 90) u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1392,(R Z6819 u28 28),Z1392,Z1392⟩,⟨Z2722,Z7636,Z2722,Z2722⟩,Z3859⟩,⟨⟨(R u71 Z733 71),(R Z5508 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z6938,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z3030 57),Z7809,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R Z4469 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5012 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,(R (R (R Z5752 u38 38) u102 102) u124 124),Z973,Z973⟩,⟨Z2083,(R Z7268 u44 44),Z2083,Z2083⟩,Z3454⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5185 u84 84) u115 115) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u56 56),Z6717,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2430,(R Z7497 u44 44),Z2430,Z2430⟩,Z3665⟩,⟨⟨(R u76 Z589 76),(R Z5375 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1560,(R Z6845 u28 28),Z1560,Z1560⟩,⟨Z2836,Z7705,Z2836,Z2836⟩,Z3881⟩,⟨⟨Z774,(R Z5617 u107 107),Z774,Z774⟩,⟨Z1765,(R Z6993 u28 28),Z1765,Z1765⟩,Z3211,(R (R (R Z4535 u38 38) u102 102) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4925 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z804,(R Z5671 u100 100),Z804,Z804⟩,⟨Z1871,Z7069,Z1871,Z1871⟩,Z3324⟩,⟨⟨(R Z270 u38 38),(R (R (R Z5062 u38 38) u84 84) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1079,(R Z5798 u107 107),Z1079,Z1079⟩,⟨(R u110 Z2167 110),(R (R Z7358 u28 28) u44 44),(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3521⟩,⟨⟨(R u65 Z421 65),(R (R Z5253 u100 100) u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1296,Z6761,Z1296,Z1296⟩,⟨Z2485,Z7571,Z2485,Z2485⟩,Z3756⟩,⟨⟨Z647,(R (R Z5417 u90 90) u124 124),Z647,Z647⟩,⟨(R u93 Z1595 93),(R Z6880 u44 44),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u120 Z2914 120),(R Z7747 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4094⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4953,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R (R Z5707 u100 100) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),(R Z7130 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3373⟩,⟨⟨(R u7 Z315 7),(R Z5120 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5848 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2318 u46 46),Z7418,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3572⟩,⟨⟨(R u76 Z467 76),(R Z5277 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1374,(R Z6796 u28 28),Z1374,Z1374⟩,⟨(R u116 (R u114 Z2589 114) 116),Z7607,(R u116 (R u114 Z2589 114) 116),(R u116 (R u114 Z2589 114) 116)⟩,Z3818⟩,⟨⟨(R Z699 u94 94),(R Z5471 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6898,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2962 121),Z7777,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4997 u100 100) u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z935,(R (R Z5728 u38 38) u102 102),Z935,Z935⟩,⟨(R u71 Z2023 71),(R Z7211 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3424⟩,⟨⟨(R u71 Z332 71),(R Z5153 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z6435 u44 44),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7465,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3635⟩,⟨⟨(R u76 Z576 76),(R (R (R (R Z5352 u38 38) u90 90) u100 100) u102 102),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u93 Z1484 93),(R Z6829 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2735,(R Z7647 u28 28),Z2735,Z2735⟩,Z3863⟩,⟨⟨(R u71 Z742 71),(R (R Z5598 u38 38) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z6948,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z3034 57),Z7818,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4481 u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5019 u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5759 u107 107) u124 124),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u57 Z2095 57),Z7275,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3470⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5197 u38 38) u90 90) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1212 120),Z6723,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2443,Z7516,Z2443,Z2443⟩,Z3690⟩,⟨⟨(R u76 Z593 76),(R Z5381 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1574 u29 29),Z6851,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2842,Z7712,Z2842,Z2842⟩,Z3885⟩,⟨⟨(R Z781 u12 12),Z5634,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1773,Z7011,Z1773,Z1773⟩,(R Z3234 u64 64),(R (R (R Z4548 u38 38) u102 102) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4666 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z787,(R (R (R (R Z5654 u38 38) u100 100) u102 102) u107 107),Z787,Z787⟩,⟨Z1791,(R Z7027 u44 44),Z1791,Z1791⟩,Z3257⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5028 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5772 u124 124),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2119 121),Z7293,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3489⟩,⟨⟨(R u71 Z369 71),(R (R Z5211 u38 38) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z1228 120),Z6733,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2452 u107 107),(R Z7530 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3708⟩,⟨⟨Z599,(R Z5390 u90 90),Z599,Z599⟩,⟨(R u93 Z1581 93),Z6860,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2851,(R Z7723 u44 44),Z2851,Z2851⟩,Z3923⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4933,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R Z5680 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1911,(R Z7078 u44 44),Z1911,Z1911⟩,Z3333⟩,⟨⟨Z294,(R (R (R Z5083 u84 84) u90 90) u115 115),Z294,Z294⟩,⟨Z1095,(R (R Z5816 u107 107) u124 124),Z1095,Z1095⟩,⟨(R Z2186 u122 122),Z7378,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3545⟩,⟨⟨(R u65 Z430 65),(R (R Z5261 u38 38) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R Z6775 u44 44),Z1341,Z1341⟩,⟨(R u110 Z2495 110),(R Z7589 u28 28),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3762⟩,⟨⟨Z663,(R (R Z5452 u100 100) u124 124),Z663,Z663⟩,⟨Z1614,Z6887,Z1614,Z1614⟩,⟨(R u57 Z2940 57),(R Z7753 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4147 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4979 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z878,(R (R Z5713 u38 38) u102 102),Z878,Z878⟩,⟨(R u7 Z1996 7),Z7147,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3382⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5136 u84 84) u100 100) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),Z6001,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u110 Z2326 110),Z7436,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3610⟩,⟨⟨(R Z491 u90 90),Z5291,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1384,(R Z6802 u44 44),Z1384,Z1384⟩,⟨Z2632,(R Z7614 u44 44),Z2632,Z2632⟩,Z3830⟩,⟨⟨(R u7 Z714 7),(R Z5480 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),Z6924,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7795,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4327 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5003 u38 38) u102 102) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z954,(R (R (R Z5736 u38 38) u102 102) u124 124),Z954,Z954⟩,⟨(R Z2052 u38 38),(R Z7244 u44 44),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3441⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),Z6611,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2404,Z7471,Z2404,Z2404⟩,Z3647⟩,⟨⟨(R u76 Z581 76),(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z6835 u44 44),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2761,Z7672,Z2761,Z2761⟩,Z3874⟩,⟨⟨(R u71 Z751 71),(R (R Z5604 u38 38) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1714,(R Z6967 u44 44),Z1714,Z1714⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7824,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R Z4510 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4906 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z795 76),(R (R (R Z5659 u38 38) u100 100) u102 102),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),(R Z7058 u28 28),(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5049 u115 115) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1058 93),(R Z5784 u124 124),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2136,Z7300,Z2136,Z2136⟩,Z3501⟩,⟨⟨(R u1 Z389 1),Z5239,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),Z6743,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7547,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3716⟩,⟨⟨(R u93 Z628 93),(R Z5396 u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1586,(R Z6865 u44 44),Z1586,Z1586⟩,⟨(R u120 Z2859 120),(R Z7734 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4939 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R Z5686 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1921 u102 102),(R Z7091 u44 44),(R Z1921 u102 102),(R Z1921 u102 102)⟩,Z3351⟩,⟨⟨(R Z298 u102 102),(R (R (R Z5091 u38 38) u84 84) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1105,(R (R Z5830 u115 115) u124 124),Z1105,Z1105⟩,⟨(R Z2212 u44 44),Z7400,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3550⟩,⟨⟨Z446,(R (R Z5267 u38 38) u102 102),Z446,Z446⟩,⟨(R Z1363 u28 28),(R Z6783 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2518 57),(R (R Z7593 u28 28) u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3786⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5457 u38 38) u102 102),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6891 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2945 57),(R Z7762 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4984,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u114 Z909 114),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u71 Z2012 71),(R Z7154 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3388⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z6363 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2339,(R Z7446 u28 28),Z2339,Z2339⟩,Z3615⟩,⟨⟨(R Z515 u12 12),(R Z5312 u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1389,Z6813,Z1389,Z1389⟩,⟨(R Z2638 u52 52),(R Z7627 u44 44),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3840⟩,⟨⟨(R u7 Z722 7),(R (R Z5501 u115 115) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),Z6932,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z3021 57),Z7802,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5008 u38 38) u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z968 u84 84) u115 115),(R (R (R Z5746 u38 38) u102 102) u115 115),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u120 Z2064 120),(R Z7254 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3447⟩,⟨⟨(R u7 Z341 7),(R Z5171 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1193,Z6713,Z1193,Z1193⟩,⟨Z2423,Z7487,Z2423,Z2423⟩,Z3658⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5369 u38 38) u90 90) u102 102),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1553,(R Z6842 u28 28),Z1553,Z1553⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7693 u28 28) u44 44),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3878⟩,⟨⟨Z768,Z5610,Z768,Z768⟩,⟨(R u114 Z1746 114),(R Z6982 u28 28),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7831,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4523 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4919 u84 84) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z801 76),(R (R Z5667 u100 100) u115 115),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1831,(R Z7064 u44 44),Z1831,Z1831⟩,Z3319⟩,⟨⟨Z247,(R Z5056 u124 124),Z247,Z247⟩,⟨Z1072,(R Z5792 u107 107),Z1072,Z1072⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7316 u44 44),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3512⟩,⟨⟨(R u1 Z398 1),(R Z5248 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),Z6757,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u110 Z2481 110),(R Z7553 u44 44),(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3737⟩,⟨⟨(R u93 Z637 93),(R (R Z5411 u90 90) u115 115),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1591 93),Z6875,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2877 u115 115),(R Z7743 u28 28),(R Z2877 u115 115),(R Z2877 u115 115)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4948 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1981 7),(R Z7103 u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3357⟩,⟨⟨(R u7 Z309 7),(R (R Z5100 u84 84) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5837 u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2295,(R Z7413 u28 28),Z2295,Z2295⟩,Z3568⟩,⟨⟨Z460,Z5273,Z460,Z460⟩,⟨Z1369,(R Z6789 u44 44),Z1369,Z1369⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7601 u44 44),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3806⟩,⟨⟨(R u110 Z687 110),Z5466,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1649,Z6895,Z1649,Z1649⟩,⟨(R u121 Z2956 121),Z7771,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4186 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4991 u38 38) u100 100) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z922,(R (R (R Z5724 u38 38) u102 102) u107 107),Z922,Z922⟩,⟨(R u71 Z2019 71),(R Z7178 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3415⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5147 u38 38) u84 84) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z6415,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7461,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3620⟩,⟨⟨(R u76 Z525 76),(R Z5326 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1393,Z6821,Z1393,Z1393⟩,⟨Z2723,(R Z7639 u44 44),Z2723,Z2723⟩,Z3860⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5587 u38 38) u100 100) u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),Z6939,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z3031 57),Z7811,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4470 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨Z141,Z5013,Z141,Z141⟩,⟨Z976,(R Z5753 u107 107),Z976,Z976⟩,⟨(R u57 Z2086 57),Z7269,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3456⟩,⟨⟨(R u71 Z361 71),(R Z5189 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1206 u56 56),Z6719,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2435,(R Z7508 u44 44),Z2435,Z2435⟩,Z3668⟩,⟨⟨(R u76 Z590 76),(R (R Z5377 u90 90) u115 115),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1562,(R Z6847 u28 28),Z1562,Z1562⟩,⟨Z2838,Z7707,Z2838,Z2838⟩,Z3882⟩,⟨⟨Z778,(R (R Z5623 u107 107) u124 124),Z778,Z778⟩,⟨Z1767,(R Z6994 u28 28),Z1767,Z1767⟩,Z3231,(R (R Z4540 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4926 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z808,(R (R Z5672 u100 100) u107 107),Z808,Z808⟩,⟨Z1888,(R Z7072 u28 28),Z1888,Z1888⟩,Z3325⟩,⟨⟨(R Z271 u38 38),(R Z5063 u84 84),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1082,(R (R Z5800 u107 107) u124 124),Z1082,Z1082⟩,⟨(R u110 Z2173 110),(R Z7359 u28 28),(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3524⟩,⟨⟨(R u65 Z422 65),(R Z5257 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6764,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2487,(R Z7578 u28 28),Z2487,Z2487⟩,Z3757⟩,⟨⟨Z652,(R (R Z5432 u38 38) u102 102),Z652,Z652⟩,⟨Z1597,Z6882,Z1597,Z1597⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7748 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4954 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,(R (R (R Z5708 u38 38) u102 102) u107 107),Z859,Z859⟩,⟨(R u7 Z1990 7),(R Z7132 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3375⟩,⟨⟨(R u7 Z316 7),(R Z5123 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,Z5849,Z1129,Z1129⟩,⟨(R Z2319 u46 46),(R Z7419 u44 44),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3575⟩,⟨⟨(R u76 Z470 76),(R Z5278 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1375,Z6798,Z1375,Z1375⟩,⟨(R u116 (R u114 Z2590 114) 116),(R Z7608 u44 44),(R u116 (R u114 Z2590 114) 116),(R u116 (R u114 Z2590 114) 116)⟩,Z3821⟩,⟨⟨Z705,Z5472,Z705,Z705⟩,⟨(R Z1657 u128 128),Z6900,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2963 121),(R Z7778 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4268 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4998 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z938,(R (R (R Z5730 u38 38) u102 102) u124 124),Z938,Z938⟩,⟨Z2024,(R Z7217 u28 28),Z2024,Z2024⟩,Z3425⟩,⟨⟨(R u71 Z333 71),(R (R Z5155 u84 84) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),Z6447,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u110 (R Z2396 u102 102) 110),Z7467,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,Z3641⟩,⟨⟨(R u76 Z577 76),(R (R Z5356 u90 90) u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u93 Z1485 93),Z6831,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2740,(R (R Z7648 u28 28) u44 44),Z2740,Z2740⟩,Z3864⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z6955 u44 44),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z3057 121),(R Z7819 u44 44),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4483 u100 100)⟩⟩,⟨⟨⟨Z164,Z5020,Z164,Z164⟩,⟨(R (R Z996 u28 28) u52 52),Z5761,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z2097 57),Z7277,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3471⟩,⟨⟨(R u71 Z365 71),(R (R Z5203 u90 90) u115 115),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 Z1217 120),Z6724,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2448 u107 107),(R Z7518 u44 44),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3691⟩,⟨⟨(R u76 Z594 76),(R (R Z5382 u90 90) u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1577 u29 29),(R Z6852 u44 44),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2847 u56 56),Z7713,(R Z2847 u56 56),(R Z2847 u56 56)⟩,Z3886⟩,⟨⟨Z782,(R Z5648 u124 124),Z782,Z782⟩,⟨Z1779,Z7016,Z1779,Z1779⟩,(R Z3235 u64 64),(R Z4594 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29563 ok29563)
