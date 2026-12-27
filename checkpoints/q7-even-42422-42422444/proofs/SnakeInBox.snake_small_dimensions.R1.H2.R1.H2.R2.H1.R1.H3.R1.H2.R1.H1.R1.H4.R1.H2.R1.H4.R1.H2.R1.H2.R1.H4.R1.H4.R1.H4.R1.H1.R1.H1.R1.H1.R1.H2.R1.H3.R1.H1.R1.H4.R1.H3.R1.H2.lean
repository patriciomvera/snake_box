import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s24672 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117019159478976536) (lf 90117) (lf 90117)) (node (lf 16040583343) (lf 8486457146985404858440) (lf 16040583343) (lf 16040583343)) (node (lf 12691900407449987383320) (lf 101164465848332) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3211553)) (node (node (lf 9887797105876965343236) (lf 139651399532616) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11732417495893935505438) (lf 1103469879031496716) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15369789603) (lf 792721502327144480) (lf 15369789603) (lf 15369789603)) (lf 3473749)) (node (node (lf 12483518602) (lf 109958276907048) (lf 12483518602) (lf 12483518602)) (node (lf 125908377247941) (lf 891809491497566256) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676909) (lf 8191246172719034187814) (lf 15906676909) (lf 15906676909)) (lf 139646432641035)) (node (node (lf 57727649128487) (lf 9371972904725949218860) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989323) (lf 7305658325498614562824) (lf 6375989323) (lf 6375989323)) (node (lf 2007277) (lf 7969903271426765963326) (lf 2007277) (lf 2007277)) (lf 1144037459110920203))) (node (node (node (lf 106663500660868) (lf 11543150636) (lf 106663500660868) (lf 106663500660868)) (node (lf 1466419) (lf 1008918473831350348) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 7231844334202947633172) (lf 1810525) (lf 1810525)) (lf 3260715)) (node (node (lf 1433745) (lf 15033253984) (lf 1433745) (lf 1433745)) (node (lf 175926223028272) (lf 1103472079396962336) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099008066820014244) (lf 999887085186564128) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3424613)) (node (node (lf 123158188531856) (lf 1117015860944044072) (lf 123158188531856) (lf 123158188531856)) (node (lf 15503794375) (lf 1103500668712976446) (lf 15503794375) (lf 15503794375)) (node (lf 1958065) (lf 101166479114282) (lf 1958065) (lf 1958065)) (lf 14228217940)) (node (node (lf 102816082649251) (lf 109958276907060) (lf 102816082649251) (lf 102816082649251)) (node (lf 15101190345) (lf 7305766411889671651336) (lf 15101190345) (lf 15101190345)) (node (lf 1153061708313116862) (lf 8781623065464292442182) (lf 1153061708313116862) (lf 1153061708313116862)) (lf 15301640216))) (node (node (node (lf 13221601413) (lf 14227767348) (lf 13221601413) (lf 13221601413)) (node (lf 1564857) (lf 1035944469642133588) (lf 1564857) (lf 1564857)) (node (lf 1843423) (lf 972878684514615316) (lf 1843423) (lf 1843423)) (lf 3506485)) (node (node (lf 1187981) (lf 900814488306286632) (lf 1187981) (lf 1187981)) (node (lf 4765294659) (lf 855774097408770084) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 972878685588357156) (lf 66527500755045) (lf 66527500755045)) (lf 3482023)) (node (node (lf 1351717) (lf 837764095804915756) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 1103512765085892696) (lf 13490512069) (lf 13490512069)) (node (lf 2007219) (lf 7969876242132420296752) (lf 2007219) (lf 2007219)) (lf 125353654517800)) (node (node (lf 103915728511147) (lf 123152416636980) (lf 103915728511147) (lf 103915728511147)) (node (lf 102762974726248130400632900) (lf 6272559594774731063308) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3326211) (lf 1035922479140667416))) (node (node (node (lf 9664798852) (lf 109964048269376) (lf 9664798852) (lf 9664798852)) (node (lf 105015911276715) (lf 1144050653250650218) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321437) (lf 972878684917268506) (lf 15101321437) (lf 15101321437)) (lf 3195205)) (node (node (lf 1220740) (lf 864793387331960872) (lf 1220740) (lf 1220740)) (node (lf 55531042054213) (lf 1103478677137915946) (lf 55531042054213) (lf 55531042054213)) (node (lf 109412288176133265261609034) (lf 7969786164642314584102) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3416479)) (node (node (lf 125355399856260) (lf 918828889097732140) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 6125039683181291503624) (lf 42336231399437) (lf 42336231399437)) (node (lf 1693419988264583272) (lf 1071964475802632260) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 102261695397899)) (node (node (lf 7449485359) (lf 1116994970223198266) (lf 7449485359) (lf 7449485359)) (node (lf 1777863) (lf 7453223273088327909388) (lf 1777863) (lf 1777863)) (lf 3244303) (lf 954875276826345496)))) (node (node (node (node (lf 286731) (lf 426024) (lf 286731) (lf 286731)) (node (lf 35737416605737) (lf 8412724213885960978504) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711950553) (lf 7453376395475658784780) (lf 16711950553) (lf 16711950553)) (lf 3227941)) (node (node (lf 112711552835717) (lf 126457528238156) (lf 112711552835717) (lf 112711552835717)) (node (lf 106115691405487) (lf 134702523580428) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876069) (lf 999900283084193824) (lf 1876069) (lf 1876069)) (lf 3342685)) (node (node (lf 4228112411) (lf 1026932871938015272) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167502018) (lf 134701986414640) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826438324303) (lf 972868785957175334) (lf 69826438324303) (lf 69826438324303)) (lf 11543085067)) (node (node (lf 57727112224777) (lf 1008908577555300404) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449862223) (lf 828755799051681800) (lf 7449862223) (lf 7449862223)) (node (lf 1941693) (lf 7969885260326791331908) (lf 1941693) (lf 1941693)) (lf 126453166194790))) (node (node (node (lf 2483101701) (lf 112161729380396) (lf 2483101701) (lf 2483101701)) (node (lf 1532083) (lf 9150611993433217990732) (lf 1532083) (lf 1532083)) (node (lf 1567305453124878412) (lf 7969732111551181389844) (lf 1567305453124878412) (lf 1567305453124878412)) (lf 3440941)) (node (node (lf 1695919) (lf 15301689444) (lf 1695919) (lf 1695919)) (node (lf 106115691389105) (lf 1103489671583268896) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273252903) (lf 747687705076613156) (lf 57731273252903) (lf 57731273252903)) (lf 3178857)) (node (node (lf 2885984291) (lf 1144039658134208552) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 1103490773510832196) (lf 1646665) (lf 1646665)) (node (lf 1007735) (lf 7969885246033140170794) (lf 1007735) (lf 1007735)) (lf 15301640203)) (node (node (lf 837764100167843978) (lf 1026932871938015284) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1843405) (lf 7969876220142187741192) (lf 1843405) (lf 1843405)) (node (lf 17249067201) (lf 8191327257303536304202) (lf 17249067201) (lf 17249067201)) (lf 17046683672))) (node (node (node (lf 73735) (lf 868404) (lf 73735) (lf 73735)) (node (lf 1564839) (lf 9372062998708729348180) (lf 1564839) (lf 1564839)) (node (lf 1827023) (lf 882786897804951572) (lf 1827023) (lf 1827023)) (lf 3440955)) (node (node (lf 11879587985) (lf 1026915279751708712) (lf 11879587985) (lf 11879587985)) (node (lf 13624713411) (lf 1103503965503078436) (lf 13624713411) (lf 13624713411)) (node (lf 66527500754985) (lf 7969885242734605287460) (lf 66527500754985) (lf 66527500754985)) (lf 3252619)) (node (node (lf 29140078370853) (lf 9150449846254446313516) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270277) (lf 6051162634893771505672) (lf 14564270277) (lf 14564270277)) (node (lf 958565) (lf 8781541988576371720240) (lf 958565) (lf 958565)) (lf 918828887084204043)) (node (node (lf 130304007577741) (lf 125351439925300) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400518164) (lf 7231790286609372577804) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3178761) (lf 109955995041816))) (node (node (node (lf 13422952585) (lf 125357211287616) (lf 13422952585) (lf 13422952585)) (node (lf 855787295844221098) (lf 1103472077786349576) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101304993) (lf 972862188887408666) (lf 15101304993) (lf 15101304993)) (lf 3211591)) (node (node (lf 14228299908) (lf 1116994970222805032) (lf 14228299908) (lf 14228299908)) (node (lf 97926681115941660810297348) (lf 1103489672254357546) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 109412288176132714901618730) (lf 855785095410728998) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3539325)) (node (node (lf 10846892702916925472774) (lf 8412670155297269645356) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13758980293) (lf 7305631303900850290696) (lf 13758980293) (lf 13758980293)) (node (lf 140754200461496) (lf 1071965575314260038) (lf 140754200461496) (lf 140754200461496)) (lf 1144024264971190283)) (node (node (lf 4228243495) (lf 8412634137495366893632) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332425) (lf 828753600296828940) (lf 53332287332425) (lf 53332287332425)) (lf 3195157) (lf 1026937269984591896)))) (node (node (node (node (lf 548899) (lf 13690830888) (lf 548899) (lf 548899)) (node (lf 106114751783085) (lf 8486529204579442917448) (lf 106114751783085) (lf 106114751783085)) (node (lf 1117015867454554312) (lf 7969903243938975268876) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3309863)) (node (node (lf 918828891648401546) (lf 123159530176596) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 140200686117039) (lf 1103472078591655956) (lf 140200686117039) (lf 140200686117039)) (node (lf 107598678058756990325784612) (lf 7305793446681575456800) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3318163)) (node (node (lf 53330676293657) (lf 1008922871206674472) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670172895966150788) (lf 134703463465030) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911055) (lf 1071947978162110502) (lf 16040911055) (lf 16040911055)) (lf 12482723851)) (node (node (lf 1400875) (lf 1035933474257109044) (lf 1400875) (lf 1400875)) (node (lf 1958095) (lf 7305703361494888349704) (lf 1958095) (lf 1958095)) (node (lf 69826438225983) (lf 8781623064364780814404) (lf 69826438225983) (lf 69826438225983)) (lf 11543085080))) (node (node (node (lf 2483200005) (lf 126455380754476) (lf 2483200005) (lf 2483200005)) (node (lf 1387172460461703204) (lf 1144026463994724428) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101305045) (lf 7010510426915794632724) (lf 15101305045) (lf 15101305045)) (lf 3178801)) (node (node (lf 2214731789) (lf 136354877866086) (lf 2214731789) (lf 2214731789)) (node (lf 106115557105825) (lf 134700912672800) (lf 106115557105825) (lf 106115557105825)) (node (lf 108202919607636519910162470) (lf 7969759141945038684196) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3391851)) (node (node (lf 12013838499) (lf 954857684640104492) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745223) (lf 1103492972668338246) (lf 57730333745223) (lf 57730333745223)) (node (lf 1007715) (lf 972870984980430890) (lf 1007715) (lf 1007715)) (lf 16643981323)) (node (node (lf 26941055131661) (lf 1008922871206674484) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646737) (lf 8781541966586139164680) (lf 1646737) (lf 1646737)) (node (lf 2105569) (lf 1071978764487688286) (lf 2105569) (lf 2105569)) (lf 116553870016536))) (node (node (node (lf 22541666230281) (lf 109963645616186) (lf 22541666230281) (lf 22541666230281)) (node (lf 1531963) (lf 9150621011627589025888) (lf 1531963) (lf 1531963)) (node (lf 53332690051161) (lf 7969903248337021779988) (lf 53332690051161) (lf 53332690051161)) (lf 3244351)) (node (node (lf 3422724115) (lf 105557411659816) (lf 3422724115) (lf 3422724115)) (node (lf 15235375299) (lf 1103478676869480486) (lf 15235375299) (lf 15235375299)) (node (lf 57731139051561) (lf 8781623046772594769956) (lf 57731139051561) (lf 57731139051561)) (lf 3449251)) (node (node (lf 55528894275589) (lf 8486403088396713525292) (lf 55528894275589) (lf 55528894275589)) (node (lf 1663051) (lf 630578721601978376) (lf 1663051) (lf 1663051)) (node (lf 2007269) (lf 999895881279586352) (lf 2007269) (lf 2007269)) (lf 94565113888779)) (node (node (lf 8707655931444491223180) (lf 1117019159478976564) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510330671253) (lf 8191020978444014092300) (lf 121510330671253) (lf 121510330671253)) (lf 3293449) (lf 136347495333912))) (node (node (node (lf 352267) (lf 139650862661696) (lf 352267) (lf 352267)) (node (lf 855786745484361882) (lf 134702523547656) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859683) (lf 6494001599448057430048) (lf 1859683) (lf 1859683)) (lf 3342663)) (node (node (lf 48930482233353) (lf 1035933474257109032) (lf 48930482233353) (lf 48930482233353)) (node (lf 125907840311491) (lf 1071950178057830442) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315742765) (lf 972878685722574886) (lf 7315742765) (lf 7315742765)) (lf 3441023)) (node (node (lf 11745419427) (lf 8412724198492798189612) (lf 11745419427) (lf 11745419427)) (node (lf 15906480325) (lf 6493992579054663139336) (lf 15906480325) (lf 15906480325)) (node (lf 1007675) (lf 1071975470918910040) (lf 1007675) (lf 1007675)) (lf 1026937269984591883)) (node (node (lf 11879702695) (lf 8486529200181396406336) (lf 11879702695) (lf 11879702695)) (node (lf 48933972287513) (lf 7305676342096147333132) (lf 48933972287513) (lf 48933972287513)) (lf 3490073) (lf 1144030862041055256)))) (node (node (node (node (lf 1597573) (lf 15435874344) (lf 1597573) (lf 1597573)) (node (lf 12953460909) (lf 9150620998433449492552) (lf 12953460909) (lf 12953460909)) (node (lf 14899970250) (lf 693635713455046676) (lf 14899970250) (lf 14899970250)) (lf 3522857)) (node (node (lf 647199) (lf 136353669906516) (lf 647199) (lf 647199)) (node (lf 17114325167) (lf 882786899080019988) (lf 17114325167) (lf 17114325167)) (node (lf 1099008066820260036) (lf 8781541979780278698016) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3514795)) (node (node (lf 87046201075363972919787536) (lf 1117009263874179112) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217785703672605851654) (lf 16443179112) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144045712428351662) (lf 792726999885283370) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 13690830859)) (node (node (lf 90068884478223274941366282) (lf 954873077803057204) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 891813890416492552) (lf 14966972615) (lf 14966972615)) (node (lf 140203773386943) (lf 8191264204709729747014) (lf 140203773386943) (lf 140203773386943)) (lf 13422362648))) (node (node (node (lf 11074084997) (lf 12482723892) (lf 11074084997) (lf 11074084997)) (node (lf 12819308723) (lf 8486529211176512684116) (lf 12819308723) (lf 12819308723)) (node (lf 69825498701903) (lf 765693307493105684) (lf 69825498701903) (lf 69825498701903)) (lf 3375413)) (node (node (lf 3288604689) (lf 139654620758136) (lf 3288604689) (lf 3288604689)) (node (lf 9445602264933595545760) (lf 1103478676735262756) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 130857387704518) (lf 7969786163542802956324) (lf 130857387704518) (lf 130857387704518)) (lf 3539307)) (node (node (lf 15235080355) (lf 94565113954348) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 1103512763877933126) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 101166881767472) (lf 811059) (lf 811059)) (lf 94567328481320)) (node (node (lf 11068532859376786292772) (lf 1117009263874179124) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48933972369429) (lf 1071931485487693832) (lf 48933972369429) (lf 48933972369429)) (lf 3187075) (lf 900814488306286616))) (node (node (node (lf 79791760533807327459983364) (lf 125356808634426) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11585104751532957843482) (lf 9150621013826612281444) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585320401457348696) (lf 1071938082557460500) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3440961)) (node (node (lf 46732801155093) (lf 123151745187880) (lf 46732801155093) (lf 46732801155093)) (node (lf 46734412128323) (lf 1103490771497566246) (lf 46734412128323) (lf 46734412128323)) (node (lf 13282196222757367775272) (lf 7305676356389798494246) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3187075)) (node (node (lf 125905692565637) (lf 7822338316140471222316) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980291) (lf 7010429355525432049672) (lf 13758980291) (lf 13758980291)) (node (lf 8523800679) (lf 909834889216999492) (lf 8523800679) (lf 8523800679)) (lf 125351036878859)) (node (node (lf 1433647) (lf 7527172404258653405242) (lf 1433647) (lf 1433647)) (node (lf 1098999269653250196) (lf 720652913172807692) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3244301) (lf 1026930672914726936))) (node (node (node (lf 1400971) (lf 125357748158536) (lf 1400971) (lf 1400971)) (node (lf 105565801365676) (lf 1103500665089097736) (lf 105565801365676) (lf 105565801365676)) (node (lf 7181492323) (lf 747685506053357600) (lf 7181492323) (lf 7181492323)) (lf 3457357)) (node (node (lf 1269787) (lf 954873077803057192) (lf 1269787) (lf 1269787)) (node (lf 112713432342661) (lf 1103486374122078256) (lf 112713432342661) (lf 112713432342661)) (node (lf 1941733) (lf 7305766428382346068006) (lf 1941733) (lf 1941733)) (lf 1138712)) (node (node (lf 26940786663461) (lf 9371954890327439704108) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793800333) (lf 6494001586253917896712) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105589) (lf 882809987549134910) (lf 2105589) (lf 2105589)) (lf 1117009265149542484)) (node (node (lf 12819226795) (lf 918844282260521032) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769369) (lf 7969786150348663422988) (lf 66526963769369) (lf 66526963769369)) (lf 3244315) (lf 1144037459110920216))))) (node (node (node (node (node (lf 286725) (lf 1144040757645852696) (lf 286725) (lf 286725)) (node (lf 8781505959783715651750) (lf 954873079279550536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101272277) (lf 7305766414088694906892) (lf 15101272277) (lf 15101272277)) (lf 3244321)) (node (node (lf 81000834017446539126980612) (lf 116561923440716) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96114251527134608856825886) (lf 1103472078054785036) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504007363) (lf 855785095008075808) (lf 15504007363) (lf 15504007363)) (lf 3490133)) (node (node (lf 2214846491) (lf 1117002666804314152) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289221) (lf 1103500667773452336) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906480301) (lf 891803992664358950) (lf 15906480301) (lf 15906480301)) (lf 327691)) (node (node (lf 57727112241161) (lf 9371981911925203976236) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731147) (lf 8191102041038283653128) (lf 7449731147) (lf 7449731147)) (node (lf 2007261) (lf 972881980096708670) (lf 2007261) (lf 2007261)) (lf 125351439925259))) (node (node (node (lf 1089541) (lf 102266124582956) (lf 1089541) (lf 1089541)) (node (lf 3959857203) (lf 9150593979034708475980) (lf 3959857203) (lf 3959857203)) (node (lf 6510321749) (lf 720657311219318804) (lf 6510321749) (lf 6510321749)) (lf 3326251)) (node (node (lf 1695889) (lf 136354475212896) (lf 1695889) (lf 1695889)) (node (lf 175926223028256) (lf 1103478676466827296) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 1071944679627227168) (lf 1892455) (lf 1892455)) (lf 3457381)) (node (node (lf 123158188531856) (lf 1144037459110920232) (lf 123158188531856) (lf 123158188531856)) (node (lf 15503777987) (lf 1103503967247908926) (lf 15503777987) (lf 15503777987)) (node (lf 1941681) (lf 7305766430581369323562) (lf 1941681) (lf 1941681)) (lf 15033171975)) (node (node (lf 6862972516324592599178) (lf 1117002666804314164) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695945) (lf 855758702970912776) (lf 1695945) (lf 1695945)) (node (lf 17249067257) (lf 999907975907491910) (lf 17249067257) (lf 17249067257)) (lf 15435874328))) (node (node (node (lf 11074183301) (lf 15033172020) (lf 11074183301) (lf 11074183301)) (node (lf 1515687) (lf 9150621005030519259220) (lf 1515687) (lf 1515687)) (node (lf 15101321423) (lf 101165002719252) (lf 15101321423) (lf 15101321423)) (lf 3522869)) (node (node (lf 10805715081) (lf 918828887084204072) (lf 10805715081) (lf 10805715081)) (node (lf 5033730115) (lf 1103489671851704356) (lf 5033730115) (lf 5033730115)) (node (lf 57731273498697) (lf 101166076461092) (lf 57731273498697) (lf 57731273498697)) (lf 3359091)) (node (node (lf 29139809902627) (lf 9371783753541599313964) (lf 29139809902627) (lf 29139809902627)) (node (lf 110514274869385) (lf 134705073422430) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859763) (lf 7453376415266868084784) (lf 1859763) (lf 1859763)) (lf 126453166161960)) (node (node (lf 97318390292621) (lf 1117015860944044084) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400632852) (lf 6493920523659648335884) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3449251) (lf 94565113888792))) (node (node (node (lf 109960827576452) (lf 112163071557696) (lf 109960827576452) (lf 109960827576452)) (node (lf 105015911276699) (lf 1103458883646619656) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321433) (lf 101165405372442) (lf 15101321433) (lf 15101321433)) (lf 3227973)) (node (node (lf 14228299908) (lf 918836583665713192) (lf 14228299908) (lf 14228299908)) (node (lf 55531042086981) (lf 792727001160351786) (lf 55531042086981) (lf 55531042086981)) (node (lf 109412288176133265261609002) (lf 8191147093527231856678) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3441021)) (node (node (lf 1026915284114751620) (lf 9150503889449974857772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124504285601153092) (lf 6493974564656153624584) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1693419988264583256) (lf 909835988728627270) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1116998270033264704)) (node (node (lf 3154468903) (lf 1144016568390074426) (lf 3154468903) (lf 3154468903)) (node (lf 1827015) (lf 7969732107153134878732) (lf 1827015) (lf 1827015)) (lf 3260687) (lf 1035940071326973976)))) (node (node (node (node (lf 548875) (lf 12482723880) (lf 548875) (lf 548875)) (node (lf 11215841098488869093392) (lf 8486511190180933402696) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711885001) (lf 7969885229540465754124) (lf 16711885001) (lf 16711885001)) (lf 3162407)) (node (node (lf 774698310208405636) (lf 13691076684) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 140200686117051) (lf 1103490769752735756) (lf 140200686117051) (lf 140200686117051)) (node (lf 57731139018789) (lf 101165808025632) (lf 57731139018789) (lf 57731139018789)) (lf 3162463)) (node (node (lf 6375596059) (lf 1035940071326973992) (lf 6375596059) (lf 6375596059)) (node (lf 7822338331541218279556) (lf 1071953476592713776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13503516619794991923246) (lf 8781623047872106397734) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 425995)) (node (node (lf 57727649128457) (lf 102261695397940) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695947) (lf 828759097586614280) (lf 1695947) (lf 1695947)) (node (lf 1810621) (lf 891820485338775620) (lf 1810621) (lf 1810621)) (lf 136348770959466))) (node (node (node (lf 4630585349) (lf 116559775957036) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 9371972922318135263308) (lf 1466531) (lf 1466531)) (node (lf 1843421) (lf 738671709728833556) (lf 1843421) (lf 1843421)) (lf 3457325)) (node (node (lf 113261375783050) (lf 136354743648356) (lf 113261375783050) (lf 113261375783050)) (node (lf 106115691323553) (lf 1103490771094913056) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 8781397866791225835556) (lf 61029808136231) (lf 61029808136231)) (lf 3309929)) (node (node (lf 2886000675) (lf 1117019159478976552) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 1103500669115629636) (lf 48933166964805) (lf 48933166964805)) (node (lf 974947) (lf 8781541985277836836906) (lf 974947) (lf 974947)) (lf 15435874315)) (node (node (lf 837765199679471754) (lf 1035940071326974004) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1679505) (lf 882780300735184904) (lf 1679505) (lf 1679505)) (node (lf 2105593) (lf 972888577166475338) (lf 2105593) (lf 2105593)) (lf 94560953106456))) (node (node (node (lf 319495) (lf 16643981364) (lf 319495) (lf 319495)) (node (lf 104465954128038) (lf 8486529217773582450784) (lf 104465954128038) (lf 104465954128038)) (node (lf 2089183) (lf 7453376399873705295892) (lf 2089183) (lf 2089183)) (lf 3473723)) (node (node (lf 1319057) (lf 1035922479140667432) (lf 1319057) (lf 1319057)) (node (lf 15235326147) (lf 134701181108260) (lf 15235326147) (lf 15235326147)) (node (lf 57731273269289) (lf 8781541981979301953572) (lf 57731273269289) (lf 57731273269289)) (lf 3375481)) (node (node (lf 55528357437477) (lf 7527172396562072010796) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490495625) (lf 6124949611188743929864) (lf 13490495625) (lf 13490495625)) (node (lf 958549) (lf 7969903263730184568880) (lf 958549) (lf 958549)) (lf 918828891312324652)) (node (node (lf 103915460010125) (lf 1117018059967332404) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510599237829) (lf 7305577262904345001996) (lf 121510599237829) (lf 121510599237829)) (lf 3211529) (lf 116553870114840))) (node (node (node (lf 1138699) (lf 126456722931776) (lf 1138699) (lf 1138699)) (node (lf 855787295844221082) (lf 1103473177297993736) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101272225) (lf 6125057710773940551712) (lf 15101272225) (lf 15101272225)) (lf 3227975)) (node (node (lf 18143619751945) (lf 1144016568389681192) (lf 18143619751945) (lf 18143619751945)) (node (lf 117111478853827) (lf 1103490771766001706) (lf 117111478853827) (lf 117111478853827)) (node (lf 1941613) (lf 882806693175001126) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 88859811084653856798556166) (lf 954857686116761644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832738507) (lf 8191075019440519381000) (lf 14832738507) (lf 14832738507)) (node (lf 1153058410180837560) (lf 972888582535184458) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 1026932871938015243)) (node (node (lf 7449468967) (lf 8412670166292385923136) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 7305658327697637818380) (lf 66526963769429) (lf 66526963769429)) (lf 3227925) (lf 1035944469373550616)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14227767336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702701) (lf 1026930673317609544) (lf 11879702701) (lf 11879702701)) (node (lf 14967087259) (lf 972854492306014220) (lf 14967087259) (lf 14967087259)) (lf 3326247)) (node (node (lf 918828891447050372) (lf 125358553464916) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819325103) (lf 738671711003901972) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076771388835266596) (lf 882793494874718240) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408225)) (node (node (lf 53330676293649) (lf 1026937269984591912) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670172896167501956) (lf 134703731900490) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16040911023) (lf 828759099868315690) (lf 16040911023) (lf 16040911023)) (lf 12483387450)) (node (node (lf 58827831877675) (lf 105560230330420) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 8191147077034557440008) (lf 13893198023) (lf 13893198023)) (node (lf 14093884496544902529118) (lf 999906876395864132) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 426008))) (node (node (node (lf 4630683653) (lf 11543593004) (lf 4630683653) (lf 4630683653)) (node (lf 1387172460461703188) (lf 8412724220483030745172) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101305037) (lf 747678908983590932) (lf 15101305037) (lf 15101305037)) (lf 3211569)) (node (node (lf 3288473613) (lf 139653412798566) (lf 3288473613) (lf 3288473613)) (node (lf 106115288670369) (lf 87969185464352) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214782563847118569510) (lf 765702103586127908) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3441003)) (node (node (lf 15235063971) (lf 1008900880973856812) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 1103500669249847366) (lf 48933166964745) (lf 48933166964745)) (node (lf 1007699) (lf 8781623050071129653290) (lf 1007699) (lf 1007699)) (lf 16644137080)) (node (node (lf 24741897609229) (lf 1026937269984591924) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843345) (lf 7969903241739952013320) (lf 1843345) (lf 1843345)) (lf 2105537) (lf 123151745089560))) (node (node (node (lf 40134926016521) (lf 112162668904506) (lf 40134926016521) (lf 40134926016521)) (node (lf 34638576050203) (lf 9371981940512506298464) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690051105) (lf 909808495569223700) (lf 53332690051105) (lf 53332690051105)) (lf 3309887)) (node (node (lf 5570207763) (lf 109955995041832) (lf 5570207763) (lf 5570207763)) (node (lf 1017924579749298371) (lf 792724802137096230) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 66527500509225) (lf 1071946878650482724) (lf 66527500509225) (lf 66527500509225)) (lf 3473785)) (node (node (lf 88255274414891845003001860) (lf 900814490588217388) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12175202411205714526218) (lf 5903624711100845686792) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007253) (lf 1071953475720249392) (lf 2007253) (lf 2007253)) (lf 94567328989228)) (node (node (lf 8707709976289488486540) (lf 136347495776308) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1098999269854716100) (lf 666609717644263436) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3326217) (lf 900825483422728216))) (node (node (node (lf 614411) (lf 112163608428616) (lf 614411) (lf 614411)) (node (lf 12953559227) (lf 1103486371437723656) (lf 12953559227) (lf 12953559227)) (node (lf 6913040483) (lf 828753601639006240) (lf 6913040483) (lf 6913040483)) (lf 3490121)) (node (node (lf 1261056276323049492) (lf 105560230330408) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 125908377182403) (lf 101166881873968) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315693645) (lf 999900283486847014) (lf 7315693645) (lf 7315693645)) (lf 3539327)) (node (node (lf 15503515811) (lf 8486511174787770613804) (lf 15503515811) (lf 15503515811)) (node (lf 13758931085) (lf 828752500516749320) (lf 13758931085) (lf 13758931085)) (node (lf 1007725) (lf 122058139566174) (lf 1007725) (lf 1007725)) (lf 1026937272601968724)) (node (node (lf 12819243183) (lf 7822338331533634011208) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865689) (lf 7969759128750899150860) (lf 66526426865689) (lf 66526426865689)) (lf 3522841) (lf 1026943867054456856)))) (node (node (node (node (lf 1335435) (lf 868392) (lf 1335435) (lf 1335435)) (node (lf 11879686289) (lf 1117002666804592712) (lf 11879686289) (lf 11879686289)) (node (lf 14899970202) (lf 6051252713483388846100) (lf 14899970202) (lf 14899970202)) (lf 3162411)) (node (node (lf 647215) (lf 139652204838996) (lf 647215) (lf 647215)) (node (lf 1144019871287689390) (lf 1103500665894404116) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1099008066820260004) (lf 7969903254934091546656) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162467)) (node (node (lf 12886220944) (lf 1144030862041055272) (lf 12886220944) (lf 12886220944)) (node (lf 12027736542807803314182) (lf 130854232744046) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040960177) (lf 882806693443436586) (lf 16040960177) (lf 16040960177)) (lf 13691347020)) (node (node (lf 90068884532267569981440010) (lf 1008916274136809524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 972878683709308936) (lf 16040714439) (lf 16040714439)) (node (lf 140754603065566) (lf 909835983359918150) (lf 140754603065566) (lf 140754603065566)) (lf 13690830872))) (node (node (node (lf 13221568645) (lf 12885426228) (lf 13221568645) (lf 13221568645)) (node (lf 12416606375) (lf 1026937270387376212) (lf 12416606375) (lf 12416606375)) (node (lf 1576312652513787934) (lf 7305703368091958116372) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3391797)) (node (node (lf 9731940489) (lf 94561490010152) (lf 9731940489) (lf 9731940489)) (node (lf 9445602264933595480224) (lf 134702523777060) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 130857387704486) (lf 792723701350400036) (lf 130857387704486) (lf 130857387704486)) (lf 3285391)) (node (node (lf 12013887651) (lf 1116987273641361452) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 1103500669518282826) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 1071957878195994672) (lf 679987) (lf 679987)) (lf 116557561364520)) (node (node (lf 11068532857727317475340) (lf 1144030862041055284) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51133264076821) (lf 5903624713299868942348) (lf 51133264076821) (lf 51133264076821)) (lf 3195139) (lf 954857684640038936))) (node (node (node (lf 79791760605864921497911300) (lf 12483117114) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11585104749883086422042) (lf 9371981942711529554020) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12986944728738600517664) (lf 828750302701420570) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3522881)) (node (node (lf 10182836929063844724740) (lf 126450682724392) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 55530505150531) (lf 134701315325990) (lf 55530505150531) (lf 55530505150531)) (node (lf 13282196222757233557544) (lf 828759099599880230) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3219847)) (node (node (lf 94569074278532) (lf 8265060173910305767468) (lf 94569074278532) (lf 94569074278532)) (node (lf 927853687049044106) (lf 7969660047360073564168) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1684415537923154022) (lf 972885284000301124) (lf 1684415537923154022) (lf 1684415537923154022)) (lf 136348770959412)) (node (node (lf 3288719403) (lf 7822338323837052616762) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834291348) (lf 6125057699778824273932) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3260685) (lf 109958276907032))) (node (node (node (lf 1663115) (lf 126457259802696) (lf 1663115) (lf 1663115)) (node (lf 1564735) (lf 1103503963624030216) (lf 1564735) (lf 1564735)) (node (lf 106993846205060452603936802) (lf 8781397864592202580000) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3490125)) (node (node (lf 10404224882845061103626) (lf 1008916274136809512) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 125908377215173) (lf 855780694478536752) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941709) (lf 7969849215037097885734) (lf 1941709) (lf 1941709)) (lf 109960491499544)) (node (node (lf 22542605918217) (lf 8486529189186280128556) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 828753600028393480) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105581) (lf 7453376422963449479230) (lf 2105581) (lf 2105581)) (lf 1144030862041055243)) (node (node (lf 16040452267) (lf 9150503904843137646664) (lf 16040452267) (lf 16040452267)) (node (lf 66526426767385) (lf 792710507210866700) (lf 66526426767385) (lf 66526426767385)) (lf 3277083) (lf 1035953265466703896))))) (node (node (node (node (node (lf 548869) (lf 1144050653250650136) (lf 548869) (lf 548869)) (node (lf 1450033) (lf 9150539933640156676168) (lf 1450033) (lf 1450033)) (node (lf 14564368585) (lf 7305793435686459179020) (lf 14564368585) (lf 14564368585)) (lf 3277089)) (node (node (lf 95117487743109) (lf 123158993305676) (lf 95117487743109) (lf 95117487743109)) (node (lf 11732696719070832476190) (lf 1103475376589717516) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15504007331) (lf 891813892027105312) (lf 15504007331) (lf 15504007331)) (lf 3539285)) (node (node (lf 4228128799) (lf 954875276826345512) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311429) (lf 972874284790382640) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 8781541983078813581350) (lf 1957999) (lf 1957999)) (lf 1138728)) (node (node (lf 26940786647049) (lf 1116987273641803820) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 747672311913824264) (lf 6375989319) (lf 6375989319)) (node (lf 2007229) (lf 999903577860980798) (lf 2007229) (lf 2007229)) (lf 1117018061242564708))) (node (node (node (lf 872488965) (lf 105564659515436) (lf 872488965) (lf 872488965)) (node (lf 3557187619) (lf 8486529206778466173004) (lf 3557187619) (lf 3557187619)) (node (lf 6510321741) (lf 6125057704176870785044) (lf 6510321741) (lf 6510321741)) (lf 3375405)) (node (node (lf 1433739) (lf 139653010145376) (lf 1433739) (lf 1433739)) (node (lf 175926222913568) (lf 134702523744288) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616135) (lf 6494001601647080685604) (lf 61029942616135) (lf 61029942616135)) (lf 3506533)) (node (node (lf 1335331) (lf 1035953265466703912) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 134702925938750) (lf 15503843527) (lf 15503843527)) (node (lf 2105521) (lf 7969876238833885413418) (lf 2105521) (lf 2105521)) (lf 15033171979)) (node (node (lf 783720904639398026) (lf 954875276826345524) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1843407) (lf 8781505937789120135176) (lf 1843407) (lf 1843407)) (node (lf 2105599) (lf 8781650087062056714310) (lf 2105599) (lf 2105599)) (lf 868376))) (node (node (node (lf 13221666949) (lf 15301640244) (lf 13221666949) (lf 13221666949)) (node (lf 1564851) (lf 1117009263874359380) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 7305793440084505690132) (lf 17114603743) (lf 17114603743)) (lf 3359035)) (node (node (lf 11879456905) (lf 954857684640038952) (lf 11879456905) (lf 11879456905)) (node (lf 5033746499) (lf 1103490771363348516) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498665) (lf 7305766427282834440228) (lf 57731273498665) (lf 57731273498665)) (lf 3391859)) (node (node (lf 29140078338083) (lf 7822284272944942678060) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564270279) (lf 134706147213416) (lf 14564270279) (lf 14564270279)) (node (lf 16376414386) (lf 7969885249331675054128) (lf 16376414386) (lf 16376414386)) (lf 136348770959400)) (node (node (lf 95119232770189) (lf 1144037459110920244) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974708232082422267924) (lf 828743704692031500) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3514795) (lf 1116987273641295896))) (node (node (node (lf 109960827576452) (lf 116561118134336) (lf 109960827576452) (lf 109960827576452)) (node (lf 105015911211163) (lf 1103463281693196296) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025179297) (lf 7453376403172240179226) (lf 123710025179297) (lf 123710025179297)) (lf 3260741)) (node (node (lf 1736853) (lf 954865381221548072) (lf 1736853) (lf 1736853)) (node (lf 97926090784102505085681668) (lf 101166479269930) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176133265261412394) (lf 792724800862027814) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3473789)) (node (node (lf 125355869642884) (lf 9371864818334892130348) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249124504285601153036) (lf 828750301493461000) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1693419988130267224) (lf 972886383511928902) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1008916277022687304)) (node (node (lf 4228243499) (lf 9372062984415078187066) (lf 4228243499) (lf 4228243499)) (node (lf 14899937478) (lf 738667311682322444) (lf 14899937478) (lf 14899937478)) (lf 3293455) (lf 112157300195352)))) (node (node (node (node (lf 286739) (lf 12885426216) (lf 286739) (lf 286739)) (node (lf 11215908654132681342992) (lf 9150593976835685220424) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709622493385) (lf 891789699013197836) (lf 123709622493385) (lf 123709622493385)) (lf 3227943)) (node (node (lf 918813498284261508) (lf 136353133035596) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953575599) (lf 1103500665357533196) (lf 12953575599) (lf 12953575599)) (node (lf 107598678076773038304280644) (lf 1071957877122252832) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211615)) (node (node (lf 6375858207) (lf 112157300195368) (lf 6375858207) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 134702926594110) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13503584176538181550126) (lf 999890383721447462) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1138740)) (node (node (lf 10920940892388331929636) (lf 1144016568389681204) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1695943) (lf 7010555456314998652936) (lf 1695943) (lf 1695943)) (node (lf 1153055660864929980) (lf 8781541999571487998020) (lf 1153055660864929980) (lf 1153055660864929980)) (lf 139646433312779))) (node (node (node (lf 1409392645) (lf 123156845821996) (lf 1409392645) (lf 1409392645)) (node (lf 12550824099) (lf 9371981929517390020684) (lf 12550824099) (lf 12550824099)) (node (lf 1810645) (lf 6494001592850987663380) (lf 1810645) (lf 1810645)) (lf 3506477)) (node (node (lf 1187857) (lf 139653278580836) (lf 1187857) (lf 1187857)) (node (lf 141300197744817) (lf 1103500666699710496) (lf 141300197744817) (lf 141300197744817)) (node (lf 108203214782563847118798918) (lf 828755800930730020) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342697)) (node (node (lf 11208532131) (lf 900814488306352172) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 1103503967650562116) (lf 57729259987013) (lf 57729259987013)) (node (lf 974931) (lf 7969903260431649685546) (lf 974931) (lf 974931)) (lf 15436177510)) (node (node (lf 1417261) (lf 112157300195380) (lf 1417261) (lf 1417261)) (node (lf 1843401) (lf 7969885227341442498568) (lf 1843401) (lf 1843401)) (node (lf 17249018081) (lf 8781623067663315697738) (lf 17249018081) (lf 17249018081)) (lf 3489988632))) (node (node (node (lf 581639) (lf 17046683700) (lf 581639) (lf 581639)) (node (lf 16711688377) (lf 9150612004428334268512) (lf 16711688377) (lf 16711688377)) (node (lf 17114587343) (lf 891794097059708948) (lf 17114587343) (lf 17114587343)) (lf 3522875)) (node (node (lf 1450129) (lf 1116987273641295912) (lf 1450129) (lf 1450129)) (node (lf 13624729795) (lf 1103512761596231716) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738633) (lf 7969903257133114802212) (lf 66527500738633) (lf 66527500738633)) (lf 3408249)) (node (node (lf 55528894308389) (lf 7822320301741961707564) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270217) (lf 6493884492663606050824) (lf 14564270217) (lf 14564270217)) (node (lf 958517) (lf 972874283515314224) (lf 958517) (lf 958517)) (lf 1026915279751708683)) (node (node (lf 6936768500368374268044) (lf 1144039658134208564) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510599237781) (lf 7453151215494289850380) (lf 121510599237781) (lf 121510599237781)) (lf 3227913) (lf 123151745187864))) (node (node (node (lf 106507) (lf 12885770304) (lf 106507) (lf 106507)) (node (lf 855787295844155546) (lf 1103475376321282056) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 17248821409) (lf 8191093047033168429088) (lf 17248821409) (lf 17248821409)) (lf 3260743)) (node (node (lf 48930482233365) (lf 918839882200645672) (lf 48930482233365) (lf 48930482233365)) (node (lf 125907571876035) (lf 1103500667370799146) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315742821) (lf 891813892429758502) (lf 7315742821) (lf 7315742821)) (lf 3383707)) (node (node (lf 10847144907794660253702) (lf 9150539918246993887276) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15906480331) (lf 720650714149552136) (lf 15906480331) (lf 15906480331)) (node (lf 1040507) (lf 111063023288394) (lf 1040507) (lf 1040507)) (lf 112157300195339)) (node (node (lf 7449600047) (lf 8412724209487914467392) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332377) (lf 747674510937079820) (lf 53332287332377) (lf 53332287332377)) (lf 3277077) (lf 116555346771992)))) (node (node (node (node (lf 1138821) (lf 15033172008) (lf 1138821) (lf 1138821)) (node (lf 12953460911) (lf 9150611991234194735176) (lf 12953460911) (lf 12953460911)) (node (lf 14832722075) (lf 8781623033578455236620) (lf 14832722075) (lf 14832722075)) (lf 3408169)) (node (node (lf 385041) (lf 126458065109076) (lf 385041) (lf 385041)) (node (lf 17114325179) (lf 1103478675661520916) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304034852) (lf 7453376406470775062560) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3440993)) (node (node (lf 10625612834976808763408) (lf 1035944469373550632) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1630279) (lf 134704671424600) (lf 1630279) (lf 1630279)) (node (lf 17114718415) (lf 7305703380186586021930) (lf 17114718415) (lf 17114718415)) (lf 12885426187)) (node (node (lf 58827831894059) (lf 1144019866924613684) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 792708308187611144) (lf 14966972619) (lf 14966972619)) (node (lf 14093884496544902529086) (lf 1071964470836527172) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 12482723864))) (node (node (node (lf 9463472261) (lf 136350985551916) (lf 9463472261) (lf 9463472261)) (node (lf 11363716796102272647188) (lf 8486511196778003169364) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832804045) (lf 7305676346494193844244) (lf 14832804045) (lf 14832804045)) (lf 3244337)) (node (node (lf 2214731785) (lf 16643981418) (lf 2214731785) (lf 2214731785)) (node (lf 141300197695665) (lf 1103473179177041956) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526599) (lf 828759099465662500) (lf 131407143526599) (lf 131407143526599)) (lf 3457387)) (node (node (lf 11476983971) (lf 1026915279751774252) (lf 11476983971) (lf 11476983971)) (node (lf 57729259986953) (lf 1103503967784779846) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007667) (lf 891813893100847152) (lf 1007667) (lf 1007667)) (lf 17046683659)) (node (node (lf 26941055082509) (lf 1035944469373550644) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008919579920498832) (lf 972852293282758664) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 17248821441) (lf 125351036780568))) (node (node (node (lf 40134926082057) (lf 116560715481146) (lf 40134926082057) (lf 40134926082057)) (node (lf 11585104751532957909034) (lf 1144037459111002208) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690018337) (lf 972858890352525332) (lf 53332690018337) (lf 53332690018337)) (lf 3350935)) (node (node (lf 1220629) (lf 112155286732840) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 134702523793446) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004680) (lf 6494019617145101828134) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3506553)) (node (node (lf 88255274414894044026257412) (lf 9150485875051465343020) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12175328513094792527882) (lf 6124985639985762959368) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8523817079) (lf 882809992917844030) (lf 8523817079) (lf 8523817079)) (lf 1116987274916986924)) (node (node (lf 8707709974640019669132) (lf 139646433312820) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098999269854716052) (lf 8781316788803793485836) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 3178765) (lf 954873077803057176))) (node (node (node (lf 1155211) (lf 116561655005256) (lf 1155211) (lf 1155211)) (node (lf 12685107373) (lf 1103489669972656136) (lf 12685107373) (lf 12685107373)) (node (lf 7181475939) (lf 7305658338692754096160) (lf 7181475939) (lf 7181475939)) (lf 3162443)) (node (node (lf 1261056275853246472) (lf 1144019866924613672) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 117111747322053) (lf 134702523875376) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693613) (lf 101166210678822) (lf 7315693613) (lf 7315693613)) (lf 1138695)) (node (node (lf 15503581351) (lf 1008900881645305900) (lf 15503581351) (lf 15503581351)) (node (lf 14832738445) (lf 738665112659066888) (lf 14832738445) (lf 14832738445)) (node (lf 893021) (lf 130854232637544) (lf 893021) (lf 893021)) (lf 1035944471856726100)) (node (node (lf 16040468655) (lf 8412634141893413404744) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 765688909446594572) (lf 66526963769417) (lf 66526963769417)) (lf 3162395) (lf 1035951066443415576)))) (node (node (node (node (lf 1597579) (lf 16643981352) (lf 1597579) (lf 1597579)) (node (lf 12953460881) (lf 8412670172889455689804) (lf 12953460881) (lf 12953460881)) (node (lf 14765605018) (lf 828750302298767380) (lf 14765605018) (lf 14765605018)) (lf 3195179)) (node (node (lf 81605370723245044590002182) (lf 125359358771296) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1581121) (lf 134700107366420) (lf 1581121) (lf 1581121)) (node (lf 1099004218327990436) (lf 909815092638990368) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375461)) (node (node (lf 15033704592) (lf 1026943867054456872) (lf 15033704592) (lf 15033704592)) (node (lf 12027736546106405347334) (lf 1103489673596534846) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2105583) (lf 891813892698193962) (lf 2105583) (lf 2105583)) (lf 14227767303)) (node (node (lf 102816082665643) (lf 1026930672914726964) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040845519) (lf 101164197412872) (lf 16040845519) (lf 16040845519)) (node (lf 140754603065534) (lf 8781560015069509140550) (lf 140754603065534) (lf 140754603065534)) (lf 14227767320))) (node (node (node (lf 10000375941) (lf 13422362676) (lf 10000375941) (lf 10000375941)) (node (lf 1515699) (lf 9150611997831264501844) (lf 1515699) (lf 1515699)) (node (lf 12913288357932668928030) (lf 7969786154746709934100) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3424565)) (node (node (lf 10805715085) (lf 837764092583575592) (lf 10805715085) (lf 10805715085)) (node (lf 9445602263833815416992) (lf 101166076616740) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 127008761233574) (lf 8781442902787499622436) (lf 127008761233574) (lf 127008761233574)) (lf 3309935)) (node (node (lf 15235113123) (lf 1144008871808237612) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745161) (lf 1103503968992739416) (lf 57730333745161) (lf 57730333745161)) (node (lf 111830139851395718072385586) (lf 855780693203468336) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 123151745089547)) (node (node (lf 11068532859376786243596) (lf 1026943867054456884) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48933972254741) (lf 6051198665889813790732) (lf 48933972254741) (lf 48933972254741)) (lf 3227907) (lf 1008900880973791256))) (node (node (node (lf 79791760605869319544422404) (lf 136351925076026) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 105016045559963) (lf 1117018059967381604) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585320401457315872) (lf 828753601236353050) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3547567)) (node (node (lf 10182981044251920580612) (lf 136347495333928) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 46734412161093) (lf 1103512761730449446) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030211084331) (lf 7010555472807673069606) (lf 61030211084331) (lf 61030211084331)) (lf 3375485)) (node (node (lf 125355869642914) (lf 8412634126500250615852) (lf 125355869642914) (lf 125355869642914)) (node (lf 1679437) (lf 666607518621007880) (lf 1679437) (lf 1679437)) (node (lf 2039929) (lf 999906881764573252) (lf 2039929) (lf 2039929)) (lf 139646432870411)) (node (node (lf 3288719399) (lf 918836585679126586) (lf 3288719399) (lf 3288719399)) (node (lf 14967054535) (lf 6272631652368769122316) (lf 14967054535) (lf 14967054535)) (lf 3162383) (lf 1117002666804314136))) (node (node (node (lf 1155085) (lf 13422641224) (lf 1155085) (lf 1155085)) (node (lf 69823350956091) (lf 134699302060040) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504023779) (lf 7305676353091263610912) (lf 15504023779) (lf 15504023779)) (lf 3391829)) (node (node (lf 1270031589404983306) (lf 1026930672914726952) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 117111478853765) (lf 1103489672657010736) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941677) (lf 855775195645329446) (lf 1941677) (lf 1941677)) (lf 123154631229464)) (node (node (lf 57727112241189) (lf 1026915280154820652) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 7010510420318724866056) (lf 1695823) (lf 1695823)) (node (lf 2105565) (lf 891817186803892286) (lf 2105565) (lf 2105565)) (lf 1035951068926492768)) (node (node (lf 12819226791) (lf 8265096218100487585864) (lf 12819226791) (lf 12819226791)) (node (lf 12691792317210304249880) (lf 891813890684928012) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3293467) (lf 1144039658134208536))))) (node (node (node (node (node (lf 155655) (lf 11543085096) (lf 155655) (lf 155655)) (node (lf 35737416622125) (lf 9371900862525073948744) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711885013) (lf 7969876222341210996748) (lf 16711885013) (lf 16711885013)) (lf 3195173)) (node (node (lf 112711552868493) (lf 125358016593996) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953575611) (lf 1103478675124649996) (lf 12953575611) (lf 12953575611)) (node (lf 1035953273856082082) (lf 972878685319921696) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3277145)) (node (node (lf 6375612447) (lf 1008918473160097832) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 1103503966308384816) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324327) (lf 7969903258232626429990) (lf 69826438324327) (lf 69826438324327)) (lf 11543085063)) (node (node (lf 57727649128485) (lf 1144008871808679980) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731143) (lf 8781397851398063046664) (lf 7449731143) (lf 7449731143)) (node (lf 1941725) (lf 1071961172301643838) (lf 1941725) (lf 1941725)) (lf 1144039658134208523))) (node (node (node (lf 1409359877) (lf 109962706092076) (lf 1409359877) (lf 1409359877)) (node (lf 3557187603) (lf 1026932872340865100) (lf 3557187603) (lf 3557187603)) (node (lf 6241820749) (lf 7010501419716539875348) (lf 6241820749) (lf 6241820749)) (lf 3391789)) (node (node (lf 1695883) (lf 126459138850916) (lf 1695883) (lf 1695883)) (node (lf 106115691421873) (lf 1103486373048336416) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029942616103) (lf 828753601907441700) (lf 61029942616103) (lf 61029942616103)) (lf 3457383)) (node (node (lf 2617548835) (lf 1117018059967332392) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177416278210) (lf 1071961173174108222) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 140753462198448) (lf 7453376411968333201450) (lf 140753462198448) (lf 140753462198448)) (lf 15033524320)) (node (node (lf 837765199746654346) (lf 1008918473160097844) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1679561) (lf 7305793433487435923464) (lf 1679561) (lf 1679561)) (node (lf 17249067233) (lf 1071965570348154950) (lf 17249067233) (lf 17249067233)) (lf 16643981336))) (node (node (node (lf 13221798021) (lf 15435874356) (lf 13221798021) (lf 13221798021)) (node (lf 1466535) (lf 1144030862041235540) (lf 1466535) (lf 1466535)) (node (lf 17114603743) (lf 7969876226739257507860) (lf 17114603743) (lf 17114603743)) (lf 3391803)) (node (node (lf 1187977) (lf 1008900880973791272) (lf 1187977) (lf 1187977)) (node (lf 13356277955) (lf 1103500666968145956) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755017) (lf 7453376408669798318116) (lf 66527500755017) (lf 66527500755017)) (lf 3162487)) (node (node (lf 55528894275619) (lf 8265006130714777223212) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490512009) (lf 5460866824533992112136) (lf 13490512009) (lf 13490512009)) (node (lf 991349) (lf 891809490222497840) (lf 991349) (lf 991349)) (lf 139646432772107)) (node (node (lf 97318390243469) (lf 1035953265466703924) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726246480931749908) (lf 7010429357724455305228) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3383707) (lf 1144008871808172056))) (node (node (node (lf 13422895236) (lf 123158187999296) (lf 13422895236) (lf 13422895236)) (node (lf 102816351084699) (lf 1103469878763061256) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321377) (lf 7969903251635556663322) (lf 15101321377) (lf 15101321377)) (lf 3162439)) (node (node (lf 14228299908) (lf 102261695397928) (lf 14228299908) (lf 14228299908)) (node (lf 97926681079912863791333380) (lf 855777395943653418) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 109412288167125515646877738) (lf 8781442903887011250214) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3506557)) (node (node (lf 1368103) (lf 8265096202707324796972) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 7231844327605877866504) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140754200461528) (lf 108864000032838) (lf 140754200461528) (lf 140754200461528)) (lf 109958276907019)) (node (node (lf 7449468971) (lf 9371846814931498893376) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 6494001588452941152268) (lf 1777753) (lf 1777753)) (lf 3326223) (lf 1008922871206674456)))) (node (node (node (node (lf 548883) (lf 13422362664) (lf 548883) (lf 548883)) (node (lf 11215908654132681310224) (lf 9371954905720602493000) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 136903762026697) (lf 8781541968785162420236) (lf 136903762026697) (lf 136903762026697)) (lf 3260711)) (node (node (lf 7527046280383705464964) (lf 139651667968076) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 17114341567) (lf 134699570495500) (lf 17114341567) (lf 17114341567)) (node (lf 107598678076773038304280612) (lf 8781505950983259668512) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277151)) (node (node (lf 1318945) (lf 1144026463994478632) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 134703329247300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114718439) (lf 8781650069469870669862) (lf 17114718439) (lf 17114718439)) (lf 12482723847)) (node (node (lf 10920940892388331913224) (lf 1008911876090232884) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1827023) (lf 7231916385199915925512) (lf 1827023) (lf 1827023)) (node (lf 2089087) (lf 972885278631592004) (lf 2089087) (lf 2089087)) (lf 327704))) (node (node (node (lf 2483134469) (lf 125355869110316) (lf 2483134469) (lf 2483134469)) (node (lf 29140480991253) (lf 1117004865827848268) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810637) (lf 828753600833699860) (lf 1810637) (lf 1810637)) (lf 3522861)) (node (node (lf 1140957193) (lf 15435907174) (lf 1140957193) (lf 1140957193)) (node (lf 106115557171377) (lf 1103503965234642976) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214782563847118798886) (lf 7305676355290286866468) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359083)) (node (node (lf 11476967587) (lf 918828887084269612) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 134703328591940) (lf 40136939708425) (lf 40136939708425)) (node (lf 974899) (lf 909820590197129258) (lf 974899) (lf 974899)) (lf 868363)) (node (node (lf 26941055131685) (lf 1144026463994478644) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101141137) (lf 891787499989942280) (lf 15101141137) (lf 15101141137)) (node (lf 17249018049) (lf 1071975465952804952) (lf 17249018049) (lf 17249018049)) (lf 109955994943512))) (node (node (node (lf 1122313) (lf 105565599039546) (lf 1122313) (lf 1122313)) (node (lf 16644571321) (lf 9371972933313251541088) (lf 16644571321) (lf 16644571321)) (node (lf 1843297) (lf 8781541973183208931348) (lf 1843297) (lf 1843297)) (lf 3162431)) (node (node (lf 1812111379) (lf 1144008871808172072) (lf 1812111379) (lf 1812111379)) (node (lf 15235342531) (lf 1071946879522947108) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738601) (lf 972867686445547556) (lf 66527500738601) (lf 66527500738601)) (lf 3424633)) (node (node (lf 55528894341157) (lf 8412616112101741101100) (lf 55528894341157) (lf 55528894341157)) (node (lf 972888033719779464) (lf 828739306377019400) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2040053) (lf 8781623053369664536624) (lf 2040053) (lf 2040053)) (lf 1035922481624170540)) (node (node (lf 8707709976289488486564) (lf 126450951569460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311307415701) (lf 7969660049559096819724) (lf 119311307415701) (lf 119311307415701)) (lf 3260681) (lf 125351036878872))) (node (node (node (lf 221195) (lf 136352327729216) (lf 221195) (lf 221195)) (node (lf 846779546229620890) (lf 1103478674856214536) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9445746397716005191840) (lf 738678306798600224) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3293511)) (node (node (lf 48929945329673) (lf 954868679756480552) (lf 48929945329673) (lf 48929945329673)) (node (lf 117111747289283) (lf 134701583761450) (lf 117111747289283) (lf 117111747289283)) (node (lf 7315742797) (lf 909828290939273254) (lf 7315742797) (lf 7315742797)) (lf 3408255)) (node (node (lf 10847144907794593103878) (lf 9371900847131911159852) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980237) (lf 6125057697579801018376) (lf 13758980237) (lf 13758980237)) (node (lf 1007723) (lf 118759604682840) (lf 1007723) (lf 1007723)) (lf 1117004867103031372)) (node (node (lf 11879702699) (lf 8486511185782886891584) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865737) (lf 828755799320117260) (lf 66526426865737) (lf 66526426865737)) (lf 3408153) (lf 1117009263874179096)))) (node (node (node (node (lf 1335429) (lf 15301640232) (lf 1335429) (lf 1335429)) (node (lf 106114751766673) (lf 1035937872572366920) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966939803) (lf 1071933684510949388) (lf 14966939803) (lf 14966939803)) (lf 3424553)) (node (node (lf 647185) (lf 14227947604) (lf 647185) (lf 647185)) (node (lf 140200551866543) (lf 134702523645972) (lf 140200551866543) (lf 140200551866543)) (node (lf 125909316706469) (lf 891800694129475616) (lf 125909316706469) (lf 125909316706469)) (lf 3490145)) (node (node (lf 10625756950164884619280) (lf 116555346772008) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027628456416746422278) (lf 134705074077790) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 17114718383) (lf 7969786166841337839658) (lf 17114718383) (lf 17114718383)) (lf 13422911560)) (node (node (lf 90067113590792198824411146) (lf 918844280247222324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 8781442887394336833544) (lf 16040714443) (lf 16040714443)) (node (lf 14093884496544902398014) (lf 7969903275824812474438) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 12885426200))) (node (node (node (lf 10000343173) (lf 139649520484396) (lf 10000343173) (lf 10000343173)) (node (lf 1387172460461588500) (lf 9150593983432754987092) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1826911) (lf 7969759133148945661972) (lf 1826911) (lf 1826911)) (lf 3309873)) (node (node (lf 3288473609) (lf 17046683754) (lf 3288473609) (lf 3288473609)) (node (lf 141300197630113) (lf 1103475378200330276) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526567) (lf 7453277329477995986980) (lf 131407143526567) (lf 131407143526567)) (lf 3506539)) (node (node (lf 12013854883) (lf 1035922479140732972) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745221) (lf 134703462809670) (lf 57730333745221) (lf 57730333745221)) (node (lf 811091) (lf 972878686393663536) (lf 811091) (lf 811091)) (lf 94560953106443)) (node (node (lf 11068262641749675245580) (lf 116555346772020) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1744981) (lf 999873891047030792) (lf 1744981) (lf 1744981)) (lf 3162371) (lf 94561490010136))) (node (node (node (lf 79790579942186610048679940) (lf 123157785346106) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11585104751532957909018) (lf 9372063005305799114848) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332555800609) (lf 8781623037976501747732) (lf 53332555800609) (lf 53332555800609)) (lf 3408193)) (node (node (lf 46732801122323) (lf 116553870114856) (lf 46732801122323) (lf 46732801122323)) (node (lf 55530236715075) (lf 1103489671985922086) (lf 55530236715075) (lf 55530236715075)) (node (lf 13282128667113555558440) (lf 828755801064947750) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539321)) (node (node (lf 125905692565667) (lf 9371846803936382615596) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893214411) (lf 6493920521460625080328) (lf 13893214411) (lf 13893214411)) (node (lf 8121147495) (lf 104465953521726) (lf 8121147495) (lf 8121147495)) (lf 1144008872681259052)) (node (node (lf 8707709976289488437388) (lf 8486367067296275890234) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098997070629994644) (lf 7305631306099873546252) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3195149) (lf 1008916274136809496))) (node (node (node (lf 1269899) (lf 123158724870216) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 1103490769484300296) (lf 12953559213) (lf 12953559213)) (node (lf 6778806339) (lf 8191102054232423186464) (lf 6778806339) (lf 6778806339)) (lf 3195211)) (node (node (lf 10330573015638421438472) (lf 918844280247222312) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 125907840344261) (lf 101166881923120) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315497005) (lf 1071957877524906022) (lf 7315497005) (lf 7315497005)) (lf 196619)) (node (node (lf 126455515504802) (lf 9150593961442522431532) (lf 126455515504802) (lf 126455515504802)) (node (lf 15906480269) (lf 8781388844198808289288) (lf 15906480269) (lf 15906480269)) (node (lf 1711434936395595868) (lf 7305793463174249873470) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 116555346771979)) (node (node (lf 11745452199) (lf 8486421118188385828936) (lf 11745452199) (lf 11745452199)) (node (lf 53332287234073) (lf 7305703363693911605260) (lf 53332287234073) (lf 53332287234073)) (lf 3195163) (lf 1117015860944044056)))) (node (node (node (node (lf 1597603) (lf 17046683688) (lf 1597603) (lf 1597603)) (node (lf 864788446912544912) (lf 954875278302806092) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14899822746) (lf 7010483405318030360596) (lf 14899822746) (lf 14899822746)) (lf 3244331)) (node (node (lf 1187979) (lf 126458870415456) (lf 1187979) (lf 1187979)) (node (lf 35738356162593) (lf 1071941381964808218) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074083391570215076) (lf 8781623044573571514400) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391845)) (node (node (lf 15033958561) (lf 123152416636968) (lf 15033958561) (lf 15033958561)) (node (lf 12027736546106338197510) (lf 1103490773108179006) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17248936113) (lf 972878685991010346) (lf 17248936113) (lf 17248936113)) (lf 14227767307)) (node (node (lf 102815948431523) (lf 1035937872303685684) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695949) (lf 7231979435594699227144) (lf 1695949) (lf 1695949)) (node (lf 140754602934462) (lf 972886378143219782) (lf 140754602934462) (lf 140754602934462)) (lf 15033171992))) (node (node (node (lf 11074117765) (lf 13690830900) (lf 11074117765) (lf 11074117765)) (node (lf 12819308711) (lf 9371972926716181774420) (lf 12819308711) (lf 12819308711)) (node (lf 1576329145188204574) (lf 792714905257377812) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3473717)) (node (node (lf 11879456909) (lf 864785690750451752) (lf 11879456909) (lf 11879456909)) (node (lf 1597507) (lf 1103486373316771876) (lf 1597507) (lf 1597507)) (node (lf 130857387475110) (lf 891813892295540772) (lf 130857387475110) (lf 130857387475110)) (lf 3342703)) (node (node (lf 8338730055520019054755) (lf 7527109346167288709164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101532535098123517960) (lf 134704670769240) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2007267) (lf 7305793455477668479024) (lf 2007267) (lf 2007267)) (lf 125351036780555)) (node (node (lf 97318390292645) (lf 1035951066443415604) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132995510293) (lf 6124985642184786214924) (lf 51132995510293) (lf 51132995510293)) (lf 3318163) (lf 1026915279751708696))) (node (node (node (lf 79791760605869320014209030) (lf 139650460008506) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 103916399648923) (lf 1144040757645885542) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585320401323098144) (lf 891813891624452122) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3178821)) (node (node (lf 10182981059645284720644) (lf 139646432870440) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 55530505183301) (lf 1071947979034574886) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 7305703377987562766374) (lf 61030076604459) (lf 61030076604459)) (lf 3391869)) (node (node (lf 1026915284114751620) (lf 8486421102795223040044) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132458688581) (lf 6051252706886319079432) (lf 51132458688581) (lf 51132458688581)) (node (lf 13872496543863466164312) (lf 107764488405060) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1026922976333217803)) (node (node (lf 4228259887) (lf 1026922976736215098) (lf 4228259887) (lf 4228259887)) (node (lf 1827033) (lf 6493992581253686394892) (lf 1827033) (lf 1827033)) (lf 3211535) (lf 1144024264971190296))) (node (node (node (lf 9887652990688889487364) (lf 136352864600136) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 69823350956063) (lf 1103463281961631756) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789635) (lf 7305703374689027883040) (lf 15369789635) (lf 15369789635)) (lf 3424597)) (node (node (lf 1270046982769172490) (lf 1035937872303685672) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 125907571875973) (lf 1103490772168654896) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676941) (lf 882796793409601574) (lf 15906676941) (lf 15906676941)) (lf 9329000472)) (node (node (lf 26940786663433) (lf 9150611975841031946284) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 7231871349203642138632) (lf 5302214727) (lf 5302214727)) (node (lf 2105533) (lf 8781541996272953114686) (lf 2105533) (lf 2105533)) (lf 123152416636939)) (node (node (lf 16040452263) (lf 8412670170690432434248) (lf 16040452263) (lf 16040452263)) (node (lf 12691900403601361141784) (lf 972878683977744396) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3178785) (lf 126450951569432))))))
set_option maxRecDepth 524288 in
private def p24672 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8434d46278dc2189a2dec6c90b79182636486088bd71b242f5455b8db2156a23dc6d908f519d636c8e8c8b6f1b642db465d8db219d232dc65d0cb5193632e864c8c871974321462f8cba18ba30cc65d0c3117ce32e85f28d2f1a6434b46838d321a0a33dc6990cf519ce34c86728d5f1b0435a46a78d821a9a33cc6c10cf11a8e36086a28cab1bb435744298caa10a235dc6550d7d1ab632a86ac8d231a4435e46ab8d221aaa347c6bb0d1d1a1e35d86868c0b1aec30245bb8db616ea330c6db0cc1181e36d86068aef1ba42bb46c78dce15da34dc6df0aed1a2637285768b831b8c2bb455b8d8e156a23dc69b08f510a634484288027170400945bd8b7a004a2ddc5bb002516de2db80129d0702d40248e829c4b012c7124e5b8a9a396a6f8c0791be137b603c8dec9bdf01e46f74deb8a9e37aa049c0750125023e03a808e8937154424d435b80f60d6a0d5c0790355068e03c81a2834b01e40d241a780f2069a0d4c07903510f562a983d4811b01d4046408b80ea022a048c075012112662a8849889431544250449d8aa2127224fc551093d0f6e2a983da87af154c1eb43d38aa60f4a1ecc55307b115a62a78568820301dc080446d807211b2741ce8300ad3ad613b81ce8acf102c2b3462180e2042412980fb033617ee31085fa9bcb00e46f24eb3806e01822fac6d90be93ac603680b3036a00bc03f4eaf829a36fa2f1c01f0621027604e85e30d761a3c21d4dc180f23702756c1fb0a313aae01c80649b9f00d46e74ea98bc60272753c0391b9d3a96066838d015539560668e988c23184404148bf806a39522f6c6bb0bd9045614f8114917b22fc45e827d119d3a8e33385c89d43080472b46c580921b1270fc0451c3d38960f18e249d3f03c408b46778db619da74ec07903de02aa2eec049013a177436c85c900b6000c2f24e9b843602aa74cc38f01553a5e0668e9583e202aa749c02501051b160bf86c51c4917862f0809c9d230eac05545e18bc2173402d45e78bce0272747c591087d0d5626f83549d1b177404e4de184a60a122f2c5e502d51b166f0820e8a7b1b84362853c9d1701240bd802900ad3a262e686349d0f0a7c1074e3580f238d2331c6c90cc519c609781d28ca7195433845fd8ca61a442fe46118c2202720e2c03f038a3a16097815a8bbf177c04e4e839c9e0452740c049015e01fc02c8e7f8b9a176273ec1f30535065e03881969cc3151c7304e7b84120a9273cc27d0541191e37086468c431aec3104e7787ce11ba73ac0371b9d39ce01b8de49ce3010c0704e6f817e071c10f4e3180ea02fc0e38e309cdb1b3c32c4e6b8076019a734c8491ccf1e9406c88969ccb1584731c5770d9a1b8436f4e618aaa158272fc50509751b3e36886ce8cfb1b8433e4e5d8a9a088c1194e5b844608c272cc4c11b7d1bae37686eb1c1517a62f486db0b95395e1c880aa8c371b6430d4e5581760182729c34700d1384e01a8e129ca304ac255816e8c1b1b243064e4f8c06173636485cc8c8b1bb43224e43819611ac0914e238a9a08c470485608c3b1874721820a8baf1b6c2eb4dc39c46082a361c53d0aee370c36145c78a8e171c7054e4d8db61872723c04b1c8d38fe081809d010218462ee86d90ba9182e05981b5041516fe4188847029e229a2dcc60b0c2216e42df85c90cde38fa725c5e1013938fe71f805a8cd71b243354e498c221a443374e47825605aa722c5d71c871b6c3194e4180f60e2c05546378b7e18da71fc005063138f602b8e21813a38842e44e3b8d7617ea71cc341061938be717860a9c6f1b6430545f78db617da71ac12f0355199e36c866685570aac14d4e338bfe045a718c03f011538be36c85c89c5b1b6c2f44e2b868e0f920b2c07902c938a62df86109c4f1bbc358c6e10d611796308809d0b7e17920b2c1f9034d05760ae801702c9389609581689c4702743188e218db2177270fc3cf01cd38760fe8e1b825a05da70cc5550b2a36e42af4e178032385600f815a9b8f00ec6e34e13817601922e3c6eb0b8e1b7636e85769b7715546dd4e118b4a143c2ce4e0f8aa60bd421a83d29c033804322456b8aa6101c2b54137826e04e42a24e0d8aae131c2af4e0b8aaa165a6fdcdfb0c893826366863b8dc218ea2e1c6cf0b8619641504e078a9e16ac2b34e0582660082701c1110545165e2b685969c031bb431c4dd5846618f62bb8dd50c79158e2a385629bff10bc2c6467f89f616322f8c6d10cfd17162e285f09bfb010c0af4dfb8dda1b2a6fcc589057537de2a785669beb1b4431e4df3843a08540554df1827a07ec0d24def83f2068a6f6c1f7034937ae2d185689bd304c4097826e9bcf01e409781f90349379606280609bc7082c6f0c60b0db218c26efc27504dd193e36c864e9bbb09dc2c64ddb814604726ecc0a70041375e2bb86a11bab1b443714133826204cc2a24dd3873a02aa6e8c0c30239373e06180608d171b643454dcd8a9e15aa236c0c500c911a623684690b19372e1c68341058e0c9a6e4c38d068e0c9a6e3c0c70696018a6e2c57705421b7c37086569b871bb436e4dc183f6069a6dfc5470ac2123c6dec6cd0d3f1b8434f462b837215dc31586c10dc90ebe219858c87430e841d780aa9b7715842ca8db98d9636de37686ea9b6b151c26983f50ac936ce2a385630a5e08c22afc5470abd) (q (ReplayFast.packedGroup 6 0x16d46ee440f806e019a1e2c40f1c1d08d61708235078a14dc29d84930c7e08ca11ac6810d0a1a8c32182349fe30b847f7c47509193fb6296852f1f893ef61478fbc9fd70b7c266848c9fd315542af4fe788fa12627acc49b0932011c7ac42ed85da0bfc010463d8a9a18f27f2cb7b19d60cbc6764fe399ae33bc26f8cf69fc311f47efc321097916be2d785689fbb37d411842b7856e016a7edc14b09293f6634183c09faf1b3431d8e5c9fab08cc7e9c6430dae158a7e8c075002a01e400d816103a918fe351863e9f7309dc03a807904323ee27a7c4311e9d18f631e8e5a9f9f1b3431d8e5a9f9b11d42474f398846151c1f586c70b821a0c79c4fcb80f601dc216841c9f931be438680d90e413f1e02a8b529f8b0f0c1198fc38c861a127e0c0150036056a7dfc02500ad3ef62d4859e9f773c1c0ea4fb989fa074a7dbc6890d4612327dac6af09c53ece23e85449f6307547d7c015003605827d6c64509c53eae03d80770896107a7d4c5710d313e9e223846e9cff009402c8e7f0d693e9679e85c09f473d5c1e04fa183ee04d40bb4f9f83e2386a7cec913120a0b7c47c413b827604f42a24f9b8a8a04f41374f9981920acc10f4f9789560c727cac35b085e106a7c9c073070219d27c8c18b19e93e3e0f4810d1c953e362ac85949f17032405546eb8dd61b2a7c4cdbd0ac13e1e23a84929f0b3dec055807704dd3e0e1cd859a9f03010c0734f7f83e6087a7bec6970d8d3afe0198ebe9ef701e40fc80aa9ef30ce47bbc3bd07f917a619c83bd00b217a406e45bb8b76172a7bac5cb0bae01fa7b9c04700413dc609481b3032d3dbe24185449edb0e1c25283189ebf0e4c7af4def84ca37ba7b5c19104d1023e05f808e8cb337d432c4f69850e08a41344f6788e6123a7b2c4310b193d8e21883d29ec316ac2b44f5f859a0c9a7aec69b0d6508d611a853909250c4e27c858c86130c2400c83129eb716ac2c64f5985920c2a7abc6830d8d3d5621683d49ea713b47914f518cfa1a7c246853707813d3e20183d484b309f412c4f4d86020f627a5c4f109cb1b7432a84e49e930bec1eb4f4787d6158a7a2c6890d5e139a312c6550c493d0e3248df51cb93d0616a83d29e7f12040104f3d8be20f0a79dc5550ac50a6e0fc829a9e731b3c1e1852d0ac53cde088845e9e6b120474dc47f004139de1098e9a821f043c73b4f3384ea1632798c51701553cbe31781ba9e5b09742c646458d5e1a2212dc6dd0446191412d4f2b8896167a794c22304b53c9e0fd8f25825e0692791c07300e23c5a790c6cf0d653c7e73185629e3b1b3c2b14f1b871e3c661d980aa9e2f11d42734f15809619bc3358e291c9600240b54f1380ea02f40554f11885e1072787c04101193ba60658ee89e1b175c3344f0b86323a8c02d4f0981963a62783c55102c13c1601580b703160cec02d4f03806a0232780c44908313b6603f8ed9022d3bfe2a28133004211fc0b14efd853e04147414efb8856110420c461d835e187277cc34d00d112d625a85449def121c2a24e2f859e151215bce2f02d50ac615b82b10b191bb61c68326839307243764ef59c0e093a75bc5150b353a2e0938eb71d153bce157858c9de3169c223859e9ddf39fc0404eed83ea087a292c5250a461632775c0a907693ba623381209dcf10d42c64ee584a6042407d4ee3845209ba770c1f31ca93b7e2028e0e9dbb0b0418b4edb822e020476cc5d70c013b5e6dd830e9dab109c2bb4ed3848a1512768c1dd094e142a6e9c2011ba53b3e2f585d89d9b0f846b14da99b5a0e246d44ecb84460952764c01f02c13b1e1c683b49d8b007c1864ec38cea179c2e4865300b6001418b4de383ba129c6f1816a9d8305ac3098653063538ce33a8e329d7f0ef406e4ebd8266058a75dc05b1d7338bc7124eb78b9238dc0b446e18dc2187a755c46902453a4e2398dbe9d1f08040e8c39b015507360e8858903993a361a38eaa839700fc05e81cb01153a1e6eb84929d03040c0138e829ca303041b9808e9c930b1c1874e3f807a1b7a70cc0cb023918760ed81290c3a06626ddc2cb0a891bb627d808e8dd3169c223859a88b31b1c34b84588dcf032c1da46e586c61b8e33d86c68dc3183471246df8182022a310c0cf0c411b6e72483188c2301b430845e58096179236cc0b11c7d1b160ee86c48b7301342dc462183ca1882368c1df1d0d0d5603983548d930e2474746c1809a39422e3c56d0b8d1afe0368e808d7b15b46dd46b580da3a4a350c56d1c31016e024805a80af012402b405d8092017202cc04900b1017e024805e89d315bc27444e58ade1392273c56f09cd138e2b784e289c315bc27044918a921242249c549092503ee03780fa82d3012c0b4408380da020a0ccc071033103f603780fc8637013418d4319809a0c6203fc06d00fd0c5e0268316863f013418f431d809a0c7207fc06f01fd05be025816e82d7012c0b5416d809605b21a9c07306a502060368080846b153411a42338a9a08ca11bc54d046d0f162a583c48793152c1e443c78a960f1a1e1c54b078508c62a68230833701c40cd45618a8e15822c9c56d0b2509562b8825484b715c412d42598ae2096212bc57104ad15962a385648783152c1e045958ada165224ac549092912362a4848c891f152424745678a9e159a30bc6d10c2d1a6e36886a08d33) (ReplayFast.packedGroup 6 0x15340c890749e2f13b478b50c9849e2aea204c40907c937ee13e8e611bf63b2a863ce5d1c123982862c2d105921262844c1ef2111427e09e812f09351bc684f86f0a1870bdc7f350c187d63c7a83fc5630d9a18ec33e907ea17f14ec1e150978ada425a79ecf450b8214dc79e476d8aaa1db43594f478ade153483a86991e8a22ac366852b1e8d40de34c85c10d9a37d481b8560a17b3d5c1e350bb88160f9285cc6b3216f37d411b50b581b21ea2859c4791e8942c681786cca15f133c40650ada0ea2672855c86f10e221ac28386a0a153011c0b050a787ce0f92757c4cf1d5d3d6e2a78f5aa14b16942cf4e91873e3a42851c32120d93ca602181d69c033ca47008e5aa11710bc845841a8dd71bac2b150a188f2141c274509f8d9e398284ecdf50465426e2a3854b1371426623e83690931425e34c86cd1cc1425606c879e9e8b15bc7a250718aaa141c23c907109d1424e2b686990d9a3fa2790cf211fd542461f483eb14293f0e366855e936f0f247e18236936726cc4db908f8a9241d2846c3e720d9422e8438100a11307ec293508786ae01ec1d59085833a02aa83ac56f09da41d283fc3c30a7608ca12dc57104b541d623a8f44a0cb22dc828c56d0aaa3c7a805ce630ac9262e2b8856f131513962b784e49ff30fa41f589a29fe715b42b789d48fa30fac1f687d09db302c476c4ff189823fe27ddc0b120a132062c08fba98e331c46404fa780da402a7c7c04b1f1d3a7e05a8e9e9bc307946f04de38302378a362c0b70d89363e2769064817701d405d4083805e020a6c4cd8f1b113e5e2768ff09f17154c2a24f87870e3e5a797c1f31f15169e2d38fa69d0303ac74046d181721b421aac38306a91b2608686c88d83079c36046bf804a1afa35ec5470d792f862768f8697bb030404641c98182072235ac0af0d691d9e2d490748e9b16947f947498b461672316c08d008241fa0ddc06d00e21cbc38487490e51024604881bb00da01cc27e84f90e1618b40ae8be08c5b13e427e862c8c8b0d6c16483d8837706ec048806d00e21c2c27e84f902ba18b45ee4625802e00640d280a906b506ee38584fd026a06ec312835d0e9a02a40fd835b059a19123a6c1350c4a0d740d2801f06b60e5c1c986458ade13ac0398071097e1cac322847909cd1cfe25585b881231c2c060862506ba13f4048462d8e7e05340a4874c837718942c384eb00e601b40388f2f09f21e0c0a781bb0c5a19ec1b382d505c60b7c3bb8767210710141e9508180de01c4794507f807a0f6283ec0a10146069400f835aa0f70e7483cc1fb01551cfe39f814f0e6d3cbe27e87509e4715b4344476d8d9e1582322c54d0c89189627c862509f61daa312c4fb0c491d26791814f1e5e1ae2312c4fd09d601b40388749029e1db40dd86251e4541de114824a9e9715bc7a5440d881a3d8a83ac28f0b3941ce262814b09ea3d9a838cf210ac541be2a184bc9e17030404845b99e1616e20b7c12b02dd41b622583e4a0d7112c20d50698b4e167a833cd6d1aea137c690506585c63e1a831cdb31099418623e84b891ef0b8c17088f69eeb00947ba40bb8176374a781c34d1c25038e05d8f02806f00dc071505f905220bc171882aa0bb15146dd8ded890a008209ac1351bd93dd60578f7500ad416e82d905d10420534417505d8292052c422505b900e205c0a78808a0b30064070505789e612327fcc55708e63fe42b0505589e636fa29ec47309821584366869f0a7a15cc24650538b2636e42b15051805a3b6a7becf7d08bd413e0ad849ea09b16942c6504b820e045a824c3691eaa0c2a823c33b165141161db80dca08700b40588080a08300b40588ece9de710d41ec4083836a020a15ac2b51de5367e32182369b1715847048232974f0cc419b8ba69b13367c6c4833d1b15367e19c833b1b3d363e19783350666363a81fc12b0bc9391e0f18e469d1705ec745503d8dd6398281dcbaf06562eaa7e9cfd31cb940e621a83d2a06f14bc1195035881216b46fb503388ea13b4247503188fa126a5cacb9517091b6603786d89feb16cc7fa502f8c7608da816c43507a940ae0128e3ca05334740d88d3486271544189502788ea3fe42b24f4d886a3d32812c5550b25382e13e8e0aa04718ec1185021829a396a7ebcfd70ac93b3e0408ecf01b9407e27d835aa03b108c22d4f0b8022000c785501b89f2126280cc2e71fb719842e54e8989ea3f6a6d8c5c90cce0c5a687cf0d010116be12685ae9a1b03641e44d018c7e08c2105ce89041531de63b8d0d1a0212946874c7798ee368c2538da498ef12a42558db0972b05e45ca4b7183022dc25b1cb6103022d8a638c183031631c25b5cc7716d6060c650501784e60aea61fc69708b92d5e61f8b57030630b27ddc5851f7516e62dc816aa02b09d4135501385820cac18b5011824e07ac0b5500f9bb20c9a806c39b064d3206640817f18f13ade2d28eb6a01707840598e4a811702f4045500985a215120b7c1e302dd401e21783571e01188e0cc86230d76142a802c54520070e5c168835aa003111c3748ef1080609142a983e507a612d46e54fff8d121abc27046398caa18e27b4c2731ed13ff642287a101b2224a7fdc3a906193fe6366869f09193fde23a847914493fd6139858c9fe7143c2cd4feb8aae157a707c4f706c537762798fea8b6b))) (q (q (ReplayFast.packedGroup 6 0xd4482f8367115a22ac846854f0716229c857d0f306b5417e2b78f3d0d121abc8768351110e223c1c58fff211a0d6c282888905a212e2372cf3d0a960d44414905f0dc941962b78f3d20c9424e2a5856f1e7a170434d85770c86221c0a790931e8e0ef45f05075904241d4856c415134141d64248ff306a220fc422836785c613bc2a586c70b8241d433d869b06ce06cc6c74d9f9b3e15da844c54b211128ee51d84b8a127053c11b495d89da257220ac01f00321052846c4790a0e1382845c4f109de24ba844c2e30dcb15bc37250878a4e41fe0f8904f819a087a513c6cf1bea109c414814f1b660eec11b497d84e608a4143826a92c325f427a84f312c125f64be84f7144d257627884ef12b93fae84481a4882b0b44164904e821f043c1ab827500f64394843810f821e105485282971fd641c64428883084a2242442c4270846221220ad0ed04ea043c2108f5b082a41c483f889910ca09d4441889b084a22444d985410aa209a4449827b211639842678812a0ff09d42108f5b084e108c442888f111a218c4d985550a8209a413d907f21171b5c32d82a1040a073c0e983b31dc700fc0464415a1da043c1a8819104ea10847ad8415112e22644418425112226cc2a8889308ea3c5c359869b1bba13961d68874882b09d42108f5b084e108c442888b111e22344d985550aa2221c78b86b30d9e41fa087c27509ca043c7ad84151dc5287606081d2821f043c84590ed143a1d3444b88990ade2104441889509de155c8468f56943b043c44b908b021e43b42b788831082226c44c84ef143941fe8538562821f043c802c5a513913fae03d8eb71e312a661f58a44938313047f5410fa11643b44e0810f109222d445b888b114215b44d98551214e22a42798f46821f270413a908b09ca41c48768351021e21c4437886310ce26cc2a8886908ea0b8c85790a71fe1043e2b7854b04ea41fc2d8842b136615042a882691e7a09ec80286c70d1219ec351810f115622341718a98821f152c2bb865b1e8e043c15150059096429c802507f8ade152c45188a5110a15542778feda14e3c7a4f4c4ef09da27a2522cfed20fd26a627784ed1351270613a908b09ca41c44e088b710da22d41f585550ac61b5c32d8275045209a413d82a302221e924e0c27509ca422c838844f21da2704438886f0aaa0fac2b186cb1b6e2912838c2191e73073c0e9803f17b92916437855504ea08a4134827b0b2a14142838a4510d527062b7854b1382223427785770cb609d4114826904f60a8c08887a6938315bc1f5907113823d5c79c8555216927061f584ef111e15542b186cb1b6e09d41a8822904d209ec2ca850509ba29144e05071909a15542b186cb1b6e09d4114826904f616542828507148a211a4c8c507132141968538f46945313bc2768a28a00b2114426883f08ea0b8c8788ff1a0ae36f47f44f478a9615dc36386991e3e190c34186cd0a5a15542b28db30782122c4564f3d89de13b44434a999b1e0d9c0a0807d03a9291612484be94830b442434a3b85a22682272c4e5211627561c590c506b527064478885138222224e9c0f9083527061f59070936716c42158f3293430e2c1ad491789821582272c191211643b41a884e513aa1d344d089b3211e27045228a1f148211cc2ab84c120aa053448b49c1a11e222c17184f3138222d24e7c6410c861a0c2bb8533078d27063a6908f1fe222ba4d9c74d134226cc51d90a7138126ce2a688871e8e229a4d0c9b313a6152c4d0908f135a273c17184f31fe127562d2854f0b3e166c130900493930a542cf49a1935227247a389c689cb064484590ed06a226842a689d509ca423c50f8a4709e615b4363867b1532291485d8a0305be0d8a54cc56d143b15548538f5689cb153450e8a3b1e8e13bc51c8f4509ca11c428284b893ab26840c8908b21da0d4479e90a7211e153483290bb06120394733888b05c613cc54c89d4a0cb423c2a6888b09e6419445a4f3d9342064484590ed06a2429c2a68ffd110e22a42b78f3c9383221c454854d0ade13bc7a286c70a6e1a0c1e082dd10f20eb44e04f578a9a3c7a7a3c4ef21653cf62778f3c93ab3d5c1e449c1910e22742778f469343064484590ed06a23fcc4d9854b138242ec1f289a107ce26cc424854b215a41d436389a91ffa1a0c16e83c893830d4484581911366152c0ce90ed00f6274c4e083a107ca26841f390eb139227544d684cd212527061a8908b0322274c4d9854b1fe643b487589c1139227544d683eb0aaa13cc78f50eba1de43ac83a850508e211e425c89c6a1e708a47b750f1899e2022849c4f3212543be85684e4a1db0b341c9835aa1d73d14856c4ef211e26a24d0d0ad1341274e4e5908f13a53e362838f8ca1d313b434c50e784ea439a86ece7721ba055c0e750e786de14940e9508b80f6422c1ab827521cb39dc1b781d2a1c715bc23a84ed21c3375c24750df89da424a86ece77004202240e94fff8ade11d42768ffea1b710d41b483d2a1b3134c2638924a1af42c42b14e099c12159286ad0d514120fec3f950d587ea0fe43ec50d381c201ec1ec90d18592008278ec6490aaa3c727a0c3e71e81433e2a385491395421621a841b210a0402866c5a30b3d42161ab835900f63ca60cf8275086a4214010808706060f640668f288b5b153c2d6858ca197) (ReplayFast.packedGroup 6 0x20d41b388aa9fff22b41b388369efb011c1874f6789de13b45154a938aae3d5a2c9c5070ab2164a513d08f03223da2317c52f0461185e06c8a4486cf053c871410f821e15ec4e48367112e18bc087836711360d4427c889309fa20ac0a784eb08ea13ec4418a27084a22441d6887505be124c34e8655211a138430b8894944f13e4449854d06a23ffc51385071129289e27c88930a9a0d4430b8ffe926b052448948858d661a6c7b3462f90820d9e08783670b0e15ec2c084fb0c5d1b962bd859e8c5f167c2cd90030836098c2a24367821e13ec87684f909fa13ac1b388b711522124419888b029e109c85d436786a215bc372862f084e0d9c08784f909fa18bc213854b09d62a4a317c6e50c5e043c27c84fb110e053c2b7854b09d624d4513888d1c0e0f9c11b82350c8621cc2bb83ad1109289e1a884f909f63df484984f909f6221c23a84fd09d60d4451386b309c2185e28286169efb13e427d888709d6222483286b30d3641cc408493581b21e6a372cf7d126a043c27583510dc924d649a810e9efb043c27e84f9105d3b3e0a688ce926b13ec27e88288c5f24d42b7810f06a23b3c31784fb107d3b3e27c8844947701ec7b48625027643cc0104935821e13f441046b9884e1a22317c42706cd185e27d90ed147510262c6906b04ba167a087d005021d0efe2d2859a854b13b42788934821f1024217810f077e3df42a883a71fea21d4432889b112e20ac27888410aa20d641ae807b06a23cfc0a0836909323f9c2a188951dfe423401186b30d72204c6fa86170cb618bc10484cb037a08dc118818f054a034405a80551d9d3df620483a9077e1024217810f10823df44158893029e0e9c1d588750a9e3fd4432889102421e740888893102605747e3c4d118dd3df61df8897021e0efc2048841105613c444d88931132053c23a85551b7e13341d388749e7f128424d83051e7d235e0a588d69cbf15b42aa8f56877f10241d4810f08120efc03d842f0aa23fd42a5835906a2397c433886d10e22094211856f09e21a24357908d21ca21aa72fd099021e10241df807b085e0e9c2a8835906a2397c7ad90631c0e0f9c7be85750846228420d825f212a1514240847d004242dc44f4f7d8ada10242178f5b021e01ec1d385511fea152c1ac83510836097c2a280e5023e120423e8021060a12840a080391efa20b4450909509e2367a7bec56d0a963f1c8598f7d1cce1e94457881b022243aa7bec56d09e21a247be86af022242343d150b390fa1e642788fa29f8f209c3c8880701b204447e350638a9620dc4528881116e13c421183e90ade1ea47d1c1111ef9397e84c810f08120efc03d83a706b20d448318fa30aea108c43b88a311420fbc2aa85630d9a18ec358908d113e11f4818849902820c1411880210a7205cc72f84e09f473e8c85990f787de43d61f588769f4715b42a5835900f60d4445a883509e21a24357908d116211f424c8305004208b47d150b38aaa291406c856d1eae42cc27887a4a167291406c8790a0c7152c41b88a5110222e445b842307d215bc27885770b8242cc32186cf20620504831509988120efc7f9884d0752043c2048821109213c42a583511086108c34486af211a426442350b7860a423425086b3028242da875c4cb1845439623e9031093204cc18280209f4710442a883e51f663d7a1dfc40907520efa7cbce7b10393d1e2a58fa2877f0efc204810f1e8e22a442488a1116e20cc45a84230ada053c27a90e505c20e9c43e4f47877e10240878f4721d63e5c0a790f521f6108c45190f707ce37da87bc14f09da425411a90f6a1f7053c276856f0a9615dc34486430d462f8417083a7046e43e606c8798a1eb13b42b7854b0b56228c21186890d462f8417083a710fd3e5e276856f0a9620b421186890d4643d47cb84d1100d43ae276856f0a96210c21186890d460e9c41e8f9709a220227a3c54b113a20bc21184f11527211482d815d1ffa2a4a1dfc409021e43ac1df83a91152228445b883308460fac2b684f51e8d43de1d38876a1eb0e9c41343bfa1d6102408783a9077d245e366869f21e90efe48b83bf07e60fac3cf43bf89da15bc7a38423114a20b42aa814f0ac61b3434f863b17c20efc11b49178ade152c44e88ad105e108c48b50eba1d6212287ad05b091d43ae204810f108a0ea441090eb21df108c42150eb8a9643ac0a58808a1d7438c26683a710792a4e11b86430aee0394549499581ca2a424c8c991132943062668f96a1130f9c78f49178aaa13c48604409a00a1022372c427211113962ab89168813043c856810f0dca43ac41588411126053c44184251122226c44b857521da1394204889889cb11d42aa8dbf099a1392875c427107e42b44428427111e222c87690eb08122232875c427110e15542138829029e11d444285751b7e13341d688728dcb043c372889b108220ac87590ad112543ae1a8889709e215b42a686890d5e423444a90ed1ffe141451d5075807e024a372d0ed021e41d4372888b116e20cc87590ad115143ae27b814f21770b8c85d50e58a961b1c2e086830d36124c29b83c107ce381a85dc56d0a961b1c2e086830d36124c29b90a707811b9608790ad0dc942ce2a588b3114a155c8605065911e4234444505f87d63d5a372c10f20ea43b483286e50ade152c79e86890d5e)) (q (ReplayFast.packedGroup 6 0x154c1a886890d5e423451d88a68dcb10b42a98ff5081213e427e88ad0a8e3ffc267881e8dbb36f42af42a5821e10b42a98ff5081213ec27c82a5108a440423a83ad06ce0f9c36e883d109a13347f846dd821e10b42a98ff509f60a9488084f9075a0d9c1f3884508ea102427e84eb135e24bc4cb8555099a157c366869f091e052c46a42a5821e10b42a98ff5081213ec27c84fd0dba0eb451d82a486cf10b41e98f550592011418642a589d60d4415286e50eda11d41b3814f0b7e209c8468f5d1bb90d9e23a855506a20d9c43d84cd20a91db643c88a7098e1db484646e5915a22cc41b84750aae130484946dd821e10b42a98ff5081213ec27c84fd09d60d443228f6714761b94212882d0dba227a372c88910521b760a78366854b13ac2168ff7054a1b743728a2512be053c4fb84cd1b7d1b962758351211a1acc36786e5110b0b244d046e587a610341f38f211c1a27d236ec2a51fee28ac4b28a2d029e3962204c28b0dc90d9e2608885211903ce087842d01e63fb20ddc4f9215903ce079884b021e0d5c1ac80f3037601ec48b83670a9a0c04316856f06a220d445884f108f21b7432a908d09c22f8445c436786ae0d6403d891710de10b418083d901aa0d441b390050c5a22c441a8575117231b4713865708a63e5a1b3c42d06020f641d4857501aa18b41a8897706ce42e4528847909c22f847a2436782922482079c1bb021e01ec1a880f3215e0d641ab8409122e10b427c830107b203541e983e70c5a15d420d855313e231b436685630aaa0d9a636c62d0c761ac411b8c6d211a20c40a4881898db20dc0a4881e881310b418083d307ce18b41d3857509f2154c1a8883d108e383436686b1211a10244264be18a0a0efa2e2c425113d03ce0dd856f215e03cc2e2491789f209d479490dc8b8b043c216830107b203541e983e70a8e17147ab85c10a5e42722e2c10f060218b421683d307ce0e9c2a385c10d9e20f4706884681e706ec85784f101e6245c41240f389e2043c21690af074e06ec180862d07b203541e983e7122e0ea44188827105a383436a85c50f22044407949f18b4a3cb42cf4917821e0d5c1ac84f900f609d484290dc8c5b13e47f343678aae22ca152c5550aae28b20ddc10f085a18b40dd884b054a15d44558fed06a210b41d48835029e11d41b384e1122e1aca1b3c07b0a0a0efc45c88a3106a053c437855317c2195c08f87a702220a8c2c88c6d045243f477f42a58c5a06ec425854d054a42bc1d3887f06ce134440e49179bea1a6c4f842a5915606ee31682a5122e15d408781bb1cbe0e9c12883511e823fa436690d309ca15942b184cd0aaa21ec3a688809fd311d4216869f0c761ac45f08f1709c2051c0a7815103ce1c1c4138197099a187c7f782d505ae0f642de80d5044e08ca7a0cf41075222727a0c3a710f20fd47a085631c1a1554453874d11593d062ba86cd20b61ac431d842d0aa601ec1a882370462035429c822107b213841818505077e22b4846905d114d2f862168be09b67052448e4be18d3e18ec4f8cbe113e208da48bc10f085a3fb46d98553085a13ec1d3883d108a102442684cd07ce211423a8575122e3fa26d9d0db021d0a9631682a5215e043c865842d0a8e15bc2e08df50d9e1a6c7a08db307ce0f4c16a905b17c13d067a090d387ce436a865c4ed09e220ba204c5a5081142be0878e5f885a3fb26d9c4e51cbe36cc0a785bf0e9a20da7a0ce5f1eae36cc45685570e9a16fa152c5470c5a043c216856f06a20a9442284750b821b3c34d90cb108e1d344268555215e0e9c41e84cd0abe3d0424650af86a2432c8578846a19715bc2a386dd0caa4234802884ca15f043c2a9838b215d3fb61c5835b003e006486949f185aa03541ec462d8c5a043c4d9c35706b213f4216855300f63ca487349a984520a4c134462d89fa043c21685531e6616944d989a90c5a27c46ecc88d084a228a4f8c5530ade153451486dd0caa0d4411489f10322376445c908d11613d1652b908d14a137661148275085a154c879854506b6121405190ff1bb127c62a68f4508e21512316c9a90c5a043a322c89d084a221a316c55309fa26cc322862d10ce27a621288628c5b10b427e864506a209d42a98f330b4a43b443889e9045201ec8538f2110d643cc2a2835b090a028c010862d21fa432c0ea49e993d208a42a6842d0aa609d42b7807b06a21b7432a908d13e243cc2a2835b08e212140518f45004218b40c890ea8c8b13f421685531e6616944d986450aaa3fb42ba9103113a11d47578814a20715d42aa8425110e11d475788109fdb15542a690ed0ade3cf47f646458c8a3d9e4528425111d19167b382290a9a09d42b783510b821a646fa8657115a423c0c8826904f60a8410281cf03a6050431682370146035432249a99096043c2a984fd1366440486789a8a203210c212883ea1ff18b4875d0fd03a926a64d490ed021e43ac42250fd885a43ee023804307b143ae23a856f0b821a6c41f8ddd107a10141f2441589f21052872c54f217708a42a24935829e24d22e1c5c30ac142de11482709f1313b47c48feea1670fe43f54f2189da42342608f209fe30b7c7f84e27a11a389c2c9509989ea1a62849c14f20a93f667ec86a4a0e7375c7f750658d2219ba1e1c0d9078518be321862ea0c713cc1718f4686cf) (ReplayFast.packedGroup 6 0x1d9287fc5f70b9543d624081570935427e84f81aaa1e7144c0d550f1890225aa875cccf176a05ec68450d183aa075c10981aa84b7064c12d4ecb8882106a6aeccc3180206cc69046398c72138a6aac22321d5278e2b8856f13c526362b8898c93bb13dc27889dc9a3f064476546e380ee01e413743c188460f041b185330dc5345e68f8d3703622ffa65ccd551aba16446b04cb180f643425f9c57f0a4d2f8e5f18d1717f206cc65c4be397c606bc0da8bf297c72f8c0d88cb0a1d709f412b50e7813e029410f4fa3849e092a20ac41506b5028e05480a29f2f3e5c69e4eed808e1262775cf971dd9028e051821e8263150c0988fa29a0f02847754bb39a0e2ecc0bf8d4aa1c708640eb50df8b6608640e782bb21bb07e40d5509b8a9a426a772c1fd02ed378610085188bfb033c77285fd1bc10e661cc8326a1b709f41514bad865a2eb2865c41107c934f669e8526a18742e42a24e27884a389a0c6c149031942fe0a48e5a998334dc66081af1a3d42e611580209ca301047285053847a15124aac95512ee0fa44b64f978142028c28c4d3d87220ed2671c38f07692e4e69e8ba302fe33f25c1cb9319c6062c5c14b938302060c5c94d8583fe05da4fed0f50faa0fe44fe45958aaa16524cdcd311b06094c63449938aaa414a22fc111084a117a3eec99b0fba3e5c51b49919322264a6a8cb9d1a7205fc67a4ca19aa2361414f8ca0a15f153412d425584fa09525c5d0af19b6060c5c550b19f9e3982857c18103162dea378c6f1204942b614480aa8f7342b41f783f30f7142b64a683fb0f75429e85383ef07e61f6a853ca0307f61fb251dc14f14753e161d283b31f09138623a84e0a13b0a547085093852a3bc2523c56d0ade291a4fdc2e313f5111e223874c91af235c49849fb85c227ea845c2df09a23a2214bc2970a2e1672844c5b3057542162d98df305792896512848ea0e715146f6c4831bd91ece1f987b2a0ab0bbc1ec505189ea4142375c5550dd541462a4814f0b823fc634d8df5046e08c406a85391fe20f622afc4ed0abd413620283d4a017011c75e498589ea13b44c250058b4a143c3a68fff9dc2149a7e6c65d0ba936f62d2859c8abf157c6de8fcc8cff169433f4ecf864212fa46ac22911aa41da352c14f1d9d19ce33986a48d2b1a6c34a4ff9880e0f52767cecf127917c61f680d90b8237542f890be9fef108c06c8d9e9fe30b542494fed89f63d6a7cdc47509c509ae7cd826a9fd315bc83947ad82961eb27eac14f1a0334047e64fb58d1211d47da49619c061964119495d92ba25826ebc54921c5363e2b7854b1bae363a073c03d01cd3e8e24c8db9808e056a2cac5631b7216527cbc3f714093dae2a390509eaf16ac2b34f459c5a19a27a0c2ed093138560238e15061529862b6856f14c1187e1ca835a8b7b04a42de861f032d28860978f1e941b0fcc30b449d88fa12724e1c4370b3d26b627c903092d713e424d43c187d20b741e083630cf21a024acc95909ee13bc4b54959943e13c44ac4939a11626b449c49a3802e007c18549758aa23eca4adc97509de13c44ad4975944213dc4ba499b8fba0fb41f88a0c8fef082415047ef8fde268c4e183e913711fbe3f78ff907ea26623f7c99b07de26c23eec7f70fba0fa43f74f2d845a09a2794c547201526b627b89ac9e4301dc03c826c845b08b40104dd58a9a375278fc1ef03493bfe1348df10a893abe2a884f92099397e164835a9cb315547ea4a318aa208b42408544930f261c27784f112c9261e4c384f71461389e1fb8fa292c7389c27784f112c5389e4c284f7145d383627c8f5a9bbb05241184c8d84523daa644c1ff0979320e27f90c298db04cc0ad4be184520a541344a51884a222a520c5a30b3528ee7308a279b7e1b3429c9022944b14bc680440981aa0f9c8588564877f053440d40f3821e10b407983a91fd903ce07989f1021d03ce0798849021e03cc1df842d0aa610242d28a25144e28b627e8f32944f22d43a688a91066222c457814f08e613042ab9054944b13e479990ac881303cc08783bf081222d487690a7114222dc454888b0ada15542798a2488131024164807b060e00842408553045a1512512c4251ead26ce27c84a0881310b41ec80e109f243f425043bf86ae01ec1d580ab0812145c1df4409821e10b407989b306d20f6406a90db07ce289431688b7109222a4419840911692896087836900f60d64512842d06d20f64070801714820a92512c42d07b213ec07090fd1e7d0f166418c8d0b223222079c10f01e60f148768a2493e3101c70343c5821e03cc216841b0aa616ac27d858d04be0f144f88303144d231e0a7814d118d289e2a9807b20ba3d7c512c40707c927c6216840707a526be0f8852692bf053c0a688cc922f13bc41f48d5826a09a2135c26f04d607e40d2476d8aa613ec21a8ff48dcb151c78f44098aaa053c86b42a584523e2a079c2a5021e10b407985531fea13ec27c8351115610246ec8a268813154c2168ff509f213ec1d6840306cd0a96087842d01e6154c7fa840909f643b427c8547054a1b94422884d214e43c486f46e581e60a940878553085a3fd427d84f909fa13ac37285550eda11d446a8eaf100d23562a9842d1fea13f427d84eb0dca13e43b684750aaa151c2b7814f0b821a6c24982d521120f4a3b6c5470ade)))) (q (q (ReplayFast.packedGroup 6 0x274603c8077052a42da4decb7116dd25a64b483df014e027c03d801d002a01dc7e58ecb1e220c441a783b492d301ec03b841e84db01e403b827304d924d627f8f3e91b313f47ad48c790ae108c42a46dd8dba3fba462c8990846228a3f6c5750fd7133c8a947e18846224a3edc42510ad02fe0ea80bf01191f46225859a84af09f412b90da8f9b01dc05547cb8d3e408c29c84908f9313cc5124779915a053440f477391b226f40a589328e77011c764830e8a7b231c6d98970877314e4118422f877215442a9822f11890ee62a8855312690e868968058845f05344b442118e7608bc0768ab1045e1cec1dc83f307f21de42c285810ee622fc75380c300d214f43e483a1023602a43e5821103ad1f2e2a8905a8f9315442a98a33122205344d847738e7608bc0778a7c8a7b3a9c56543b993a2447a117c22f0a9e1e9a117c73b07ce153c2a9822f0f961f443e683bd07de45a43e4422f8e7645ac1dc83e70aa61ec40a68583045e0b5429e87eb0ee61f541fa82df19ca0ea43f0453d8aa63a4c27687ec845f154c3d8814d0a7a1fac2ab822f0a76388a29ec3e70ef2154c3b987d507ea1f9c29e87f10aaa3e243f643b987de0ef48b587790e760ee48b385551f121f6a1dcd16b0e7645b41dc83bd07ce08bc3b987f4a2db0f9c1de873b22d311048b4516b8aa2154c7fe51699d6e0f928b3c3e70aa627f429e87de9f873a8c8884e639cc613922d3c4f51f8514f62c18ef10dd2169c1008f30845f11cc2ab85610a7a1b34117869f092127462a783f313a145962eb9042a12303047f4c3731e1d3ade1a08b2e949b03cc20c4a3d89da3fa24aac44d1d6d146e28d80aa8fdf153c2a987ef0aa225540a78a3d212229328b1ca09212227fa8aec5510aa63922859d0b31469447e2a7855311311fd61f583f30fe9322644c89d181b2212a3bcc5531f911cee1f3873b0ef227441f7880f0aa2205c2608773103127463bc854f10391de61f3873b0ef2131426784d1191227443b9c53f064212e41f2839d0a260ec43b949d18a9e200406c89d09913153c43f4a438a263cc251cc5130a4d1de61f3873b0aa2153c3bc83ef11551de62a8854f1156132451c8a4306421de2521c55110f128e62a8887907ce0f9429f83b1071e1dcc64487798aa2153c2a983ad223d1dce2a98fc901551cee2a8853f0a9e154c39d87790ee628f426484d3147227fc8ae91628ef314fc2a78553098a133c2688a430ef24594502473b8aa214fc2a7855312261cec48c84cd098223e448a91658642458e25c83e5073a4586289915f876202aa8aec5510aa627fc1908a38a2b70534858515984ce3bfa8abc0d51cba0f9c7045149827606927e1c14f144933961f78ce49ea33d447e14c89991212e2762c0171d8937ae8a483d4847f37ac11f915587ba12fa8a9c14d1449441621a830107a533961e987e69953169427c9104972b10bc20c4b7599522e545ba4ca9995205fc0bd8cba995332a40c28ce49477155427a8a3a9483154c216858c8e9329047708748a2a300b4058807f09ee410a8a7c3d5229b44c41e9514b9e9e10c42019149808a0f4a8a3c4ff094145161b7803d0125450e03c81fb1e611cfe1c3873ea03300ac161836120324506057805aa27f07ec0d54cb5996a330c69c817919e932d665a818702fa336a65accb50302329a89ec2df20ad44ee00c8064a273249c46e814f1199272e0a4814b13951e163c28755029e1d6a89bc17f17d944d609b8176a267009403f5131808a03820d1c13b034544b689685ce86cf0d9c20e512f83d219d2896c68707f944ae162837f063144a60128058a24f0d4420c51258c6e1b4277cc0c71df1448e2808498a243227c3d1811110d5447e5258a3907d62962808c4a72022184c35684d68bcb002c00885e4a0cb21c445281110f51142e832850a9d6b13f475a4a278856111420d4a25944e14ac5124a27944e1582749c5571d25447605b820b00b5446e72d893e92cf120c19184bc8f7b106c20e82d10c3d1eee4b387bd07d61eea4bbc96d12ee0fb43e2496787f20fcc4b35119887603f42fb868ca22f09cc79882baa21711d435186af2216123a7dac277043242226ffc047196128be2a48fb48bc312ac2538d668a3f29742798a2e8a373c241c683e4838301242f041a781e6069c2c1841a834f147c28d81fb072e06ac0d3801f038237fc1ad473980f201d40e68738a22b009c06780b501fa43fc02c5013870a404a889c07903ee02aa888c37f058a0c5a887c0cf020603f274fc455020e3a7a2f4c0270bd144361a680c708c6338a12bc2570cad3966216841a938709ec4e14a99816e016a36ac42315311a5e1118e5888bb109434c41138daa1a5c089845c84af191c11182568b7716ec02d510b9f3605040c881cea21313f42d982190a4d441e27c82fb1fcd0a5e2d2829689c313b42704f9b89da3e6a7f7c4ed1fdd020e05980829d9710ac76550f58a0243d24f1c56d13c5433e21683d2a1331534867453d8a9214f2018c03106620b0424583bd05d1085e2a490988423085c10880aaa00310c480051058e9a143c7ff8e10a00b40147084f318196395a28ac5151e610a4614880aa976b01d403d837a975b01dc03d841c975336245d48bad1769440e23f82f309311d96250849b08fe0c2a37ec0a500411bee37e83f507f21bea37ec6fd07f6) (q (ReplayFast.packedGroup 6 0x129c0f78bc11c8e183c34781f3178e1b261f186c917a12b6605686f9156a2f0c56c8bd51d4a02ac5e5838b1aa20b145e64d51866a3db2640c1071f252f9e0668ad88bcb25dc78a85e5063d000e0bf8a99000605a25b9c4b70a892c4e1cb8f9495bb09045e34a9982fe2a62540c39b03ea17745404ad983ea395a566c0b501e20162564c13b03552ad605c80b717760cc45a346bb867a2f4a21ed013087a1a3c33640098df202ac7bd81d903fa07cc5e08bbf178604ac55a816b016e184c35d8ed109be00245e64ac587463a52198c94906612afe0ff81d086870d1c89d8dc886632efc5e980c3157e2f541988bc31bca01a40308bbd065200ec0be8ac486630cc45e58bd30302030c0348ea706520d0c5de8ac596e2404255fcbbf17a6030c2908bc306622f2c55f80691d4e0d0c5b889b312c90cc65e981811df22f3c6e38bc905820cc425481dd1d4e2ef40938ec0958738bc1934abf8736030c03c9078956b1be425484a717963a3c5ea4a97820a09245e34a8981962eea540c0c5015529c61998463179d28ce08281df0ce927f603881e51c9527ae6dd8f7292ef12a45e9496597822ef45e181cd035e061c464494984862f12311c1e70c452516038903e910b0da444245dd8df22f4a15bc3691791000625380010bb900261c984a703023dec5e0812b1c8e378c71b81af0b922ef4876836917923c147468b468003000400482b68cb31fdc32c8ddc8fbb1f744fe90f70fcf0fec1fa87e6924b1e743cf83eb0f4d245627a84f312c9242e1f983f9146523964f683eb13d51ad648d827d11c91a464a2894707d6252230ec7bb12ed178e3c8882b01b220822ecc0b90c3914361608f6c821f143410c810f17cd143610d82191d663be42a7824f152e084458a4311958e0844548410f8432153c1278311021e154c10c80e7152e084456e8b148623043c2a7855304320c4412780e5152e2b740778b14862329c42a78219035a093c35f8a888387011c18841258a9e1762087c125038606fc5b985510aa613f40878ef1008e0e9c188410f94e204940e1810f0a4214fc54785511f5e084c75284b91f3e242c492410f84321ad40e1850d035a02bc0878e7e8a1b153c2a9824f1f022a5c0778e431629043e0928219021e153c1278a88821f0d7409281c3037e2dcc2a78219021e14341b085d9849e2c3a286c54f049e2c4a087c5830aa6187c08782ab8202106a0e1c2190a9e4322092c2ab038e070c55b80750d6a084c0d685210bb229c456681e70a1a2b141c381248a1b01d475242ab838e070c55b80750d6a086c10981ad012a025c5388fe91d4a04965618521159a2b2c29f8579158a12e41608f6d094a178c334866f02ee39343488f09024a065c286859b159209442c882ab157d1ad610982190d6a02d40578aa11cde2a0236dc04501d11b061d484108d6b148429f86c109720e3435a46c194e214842a8854f04261b047cf817715962b3400f890b0dda2b1425289148d8317645388521042608642f18e6f037e2dcc48586ed124a2cbc5a28adb15de2cdc16083870d8212ac36d49258aa2153c56c8915943223fc2678a1092170e8c35a45e38aa2154c5658acd156a2b0c2538183124a23fc48a83a705c6242a2ecca710a42154429f85530426176418483410972178c0bb90a915962b345628ab503d6060c39f45e38aa2154c00b85e28bbb07ac0c185dc8d6b15442c2821b09fa39dc74e80751f611766538821909fa06b41ae83a706e63bc40df8acb1506009435a85d90b9a320247dc3a7061d23e647c83eb11f52b7610c854f049e29c458c818915ba03ac7218aa495bb15443da87af09160d245874a978a9e093c54b4ad995b2129c2548b3895b32b742528ad89903153c02d8189219129c66a88c8114e22cbc5948331066a2cac77c8a7494e3320410c854f1b8e093c5384ef18aa216142a981d516e63df2538cb1116320cd45384c81990235441948213165e457400a8ea49aa3153c10c824f1aa20cec58c4d518652086c6a8806914f9354619b832d190229dc77c8b3299031be41098ea497cf153c1278a7096e7007c00c8c80908f211c6618cf502f62e72423c847030605f45b94847994e06245bd47a38f46225406c8846969b35445f38b4d03022d2a5f3c18303162f9a6a8cbfb226e2d42638cb8b1aa12d8e6388b6316d93b2685a884c994b04c40ae4c6b81820dd46714b7982fa060c5bb4b6196f21e3a5afcb6118d6060c5af4b61831205f45b04c2d8846204a5bcc815022220325abcbad01552d565ab8b5516ba05fc6194b758b560f7c6fb4b55985a06045aa49bd96ea2de465289bc86570ef419587d49d27122c4ff4b7996ea061c0c4817d16f12916279894a8e4f0314390c03b00c91c6e7ac83088e1b13fc74946f98e1a1be47e587178e42109c211871b07521c9a37ccfcb0e2e3f2437c872107e62912749c43506022ed238bc7330e2e0f847034c2d8306062c6164ddf851e3bc22e9c02509b6450435685d2994b060c0c5818919492ec633591108dc708a4371496989522ec238bc9690e663d5c38b4db380f201dc1148dde92d325a423e84bd1b6614848304db380ea01e427c89ad1f82074c2bf87330ad208ec4ba4b6fa0522ff2396c4f90a4d1c5e382872d09961c5a4b4cb6f12d1339627e827503a52dc65de848b17912dbe04f801500c1) (ReplayFast.packedGroup 6 0x5fc7c846c98b661b22230c46118d5378e21a90549b9302bc8944dbf84323ad26dcc0252281363e2028f4897b313f45ec4d19885a1062680c34d081d0f062a583c0997713f486f4cb389fa4342655c4ed1a012fee2798d8e939f152c4e745fd821217f25fac4f11fa92f6613b90e297ab133486c4bd386823b1a5e8c0431c092f3e07080e5008a433a156c1b122650a9e15382ad0b191436196850c979b0b1c71c4bcb8f4a04444364bc9884a0b8c1f58f508ad7112c216906d21da1062165c407059615aa5e3c44b048243325e2c1771f3e120424d4bc38a1e1d9a4ccc4fd043226648714bc182220fb480e4bbf8d3e11c42464bbd8a8e425a2dcc5530b712eee73690da96f30c043164b71a1fa3af25a3c06d009202bc81544af88f2141c2574add8a92152c4ff4ad98a9e15120e6c1d7039a09d489f40c98192048a562c54b1f490b2e1ea83d3008a0c34165823d1f1504de09b8d84956b151c7324597829a153434485770d46190c2cb4a9989ea053c34f863b0b2f0ee4247445384fa3dac79d86eb0dae114c54c445787f23cea12bc27d0aaa095c2cb86eb0de6115c54cc65b21b5095e21b8453083603e412b4a978a9a3fda544cfcf1e7529fe211905e8be3108c2a685f094e30fd479d4a2f815212ea4ccc15d02c213f4338497781d644524a4c54304560bb480d42f785ee451a47bc8f7129224224b2c99705c626624a4cf9d11ee0b7447e48f791ee3e724a2c189091601747ed82e888770e0422a843a8feb0ce474f8e4f159917a606785e88e7f0e041a945318b8214c424646dd9d5a378413446c984ee13f452046bb82021072347cbd906c2324a337c0bd0c7f00f4046460f87ce3ca22f2d065023e321a198c14d066208da033c03900cd17760a682231c450ebe27d85b1075d16e62d88f64897313b4517449d8a9a3712248c4911a22334c0bd8bb889232de45c381891955120e1818ef2873714c46df43318c7e1242191c483064612e2129cd571a42094c631431f8fea42ca004c00917f62f940d78bf484b7153412d431b84e6040218cc5551eaa0f641f382d50db90ade280849e83d702e46e141d18afa15ec36f837a8153150c125408b807e022a005c0b916e100260048d19036632ea004c1b5036232ca002c36f012600644d04003825a3e7c0ae8db90c59000600080cd000a2f2c1f08bcf06322d1c35d8319168e2f0c4a48bbf0006180c0028bcb07c62f441f08bcf17860c645a38001015a032c5dd80f1020e115408c8bc5053e2b72002cbc312922efc0ee8319168e05fc00485c90cce38dc002897702d6004418d4005801217245e18949177e077418c8b4706662f3c4bb83df000a2f42004c319168e2f0c4a48bbf02fe0004056809f14fe00245e883df179e0ccc6f1805b177a00ac0f5813313d62f22004c1dd06322d1c0bf8001070a00240838a888013000405685e4800b0e143338001015a0c645a38049063e002c0658e2f0ce900060e88005179602a44a48bbf03ba0c645a3817f156a01241c6800117a61be405581fb178201c40048e4b128a17342518f051b962f22004c001000a2f2c1c68bd30df202ac1008bc707c604345e84001929200145e580a917aa00245e381d1177e077418c8b4702fe2ad41f083e3179e2f440868bd3067a00020f5c23d178900260028bcb071a074418c8b47015225245df817f00122f4a0e8c00517960c645a380a912922efc0bf8a7f07c20f8c5e78bd107120e045ea8bcd17a617741668e41067a07ec5e08e251c6e172454c8f0500462f2485c905d1b9500160028319168e02a455a8949177e07740bf897707362f4a002c37f070a2f345e8838f06322d1c720800506520cbc53882b7076900160548949177e077418c8b4702fe2ad439f8bd517a607ec2548bc11c8e184c71b86530b920c6c0028a9882db012476140a997862f4c0b680a90df2129c2548bd5179607d40e840a986322d1c054818302d902a6054816d92922efa054c33117aa1be418c8b4703d602a474e80ab178237240f98e47178e183c34786c917960e1c1cd40a983d61be418c8b4701520df40b6839b1d4a2f2a1cdc3350b7105b618c8b4715b219bc714816c86631be45f34319818e2f4c4b2831917aa1be41988be717850cc65df831917aa2f4c37c8e5717a606041cd8bcb09520c645ea8331177607ec1008bc1178e12747234a81807601824b2c31917aa2f4c37c81ff018e395a1cdc0c706322f545408bc307362f4c37c8331177602ac0ec81ff03f608045df8bc1178e06040958343094605ac24ec60d0c6a1b4218ccbd30632128c2528bcb0687031c1a143199ca62f2c1c38bd31b8e2f2419682c1063219bc7148e6f093a2efc0f580c717a605b40b7818117822f0c1d18e9c893b12743958e6f1ca62f2c1c38bd31b8e2f2419682c10632194c063804d0df20cc45dd8fa11782079c54b85e7156a2b145e1449d9ca62f4c28286f9097e127401c812d0042120c25c449d8a0a394c25f8e6f1b8e031c24e89650746444a5b8c1e11c9525965e98dc716e239bc06386f9158a2592737c0c700d1394e0638e529c5f041c5dd4de3805202b4566805b177606140648bc2800707742e6860d000537265a38ab5178607d40f881ef17aa2efc5e084a70306391c30986531b922f2c19a8f869b932d1c55a8bc303e22efc0c181f517aa))) (q (q (ReplayFast.packedGroup 6 0x38e44fa84ef142529162d288ff10f23bfc2758add1d3a291256ec5a509e613ac56e88729dff21e441e87eb101d3a7613c8e3895bb03fc71c4a118992284234ec1931f35195634e86551f352b6643f879907f221da51eceff0b39234e43b842510e52306469814f1181286e80088fe93f70a2c13682730b5225544e08df301960aea4e0c9551d3923fe43a88ff10f227044fbc4ed10f9271627e900491ff424c47f49c19da220f443b85f10f3123fe47f85a508961f448668101083e2c4c1228ad891ff23fc21789c491ff21d478e8f3f10f2112c3a68ed115ba3cec2e086cf11fe2b744fd8a1b098a28f247fc7dd138227dc50588ff099e14b2522c4f514893cfe21589c49e7713cc27689f89e3b109c4394f15884621da77ac1110fb124ae2258fbc8a5b109c171892b0a5614b47ec90569de313d44134ee7835644fc0fc859c847f381c287874d047e384250ac4cf098223fa502c557156927ee50289fb14293b462b7887c9d9720f40a7887887a70c0c1e94ec982e612ea760c2c105c931e627d8e3898df03647e94bc9885a0f625afcb5f18de2db40bd8c7894b30dd42c64a198a06075a495c4f31791068e2a282670345131649584c514b2134450c44c58996131450a492b9206249c261892a939f273c11985350a7642f24dbc575136d3aa62938d07209d3a7628a82911b791dce3f0889c8a7b14f43b94e958af2161415e4df99bf2149a27fc4ff07aa40b42c39031061913fe187830b09fe40c264ec27504d11a3e3478c9c9d1f10c41ed4e7f877a00cc1744ca39946325c2558c789cdb00fc0b04e65884a20524f2c56d0ae22792723d10f21fe32aa722c57f210d0e5e1cb835a9c7701e483d426384c60402105c0b70316082c7824e398aa63b9a713c27304d1380e0798d189b9b373440e84c11031373626284cf11611a9635288df0296053449e4cd9884e21d252bc899084e2232524ca4907da295a5f5cbeb19be06c466c4cab804e02d40758056991301c40ed8e4a8b8f14042e390f505d929762a184ba930b26144bf84f114b9316e0a08e5a88e7130c239913c987f39fc4464bc18a9228f2305c2c7089a0c9a041c0831c8a182a564c547206d2a4e1fc879294ff42e479a8f8a94e3155c2648560854709f415149e989de220a22dc6930cae044422d8e02938722941f5889a93631624250498f90f61324407445b9386116a4b0c3df0b3d073684881cc909f05d428984ba8f53416418642a3854639b473045c78b8e12623cacec911351c3e072914b01c11a5e43084cd10d1176e2c289ad05e62f422e3cf3502b21282284d0f51e811126037838101390eee0578fbe84ff452c0708f4e84af220426688ac822732243d340ff84ea2b24655827704ea3b042ed858b1d2a106c21b80ff022622e484d8ec10b122134452885f10e2226c2b8842307d629fc34c863d1e522a4c29686ef028222cc7a390311c8d044e07f858b1d2a106c21b8cab04ee09d476085db022638bc1f3840520ca151c452884d10be21c43d488810ae2389c44788b704ae03541ec8f4d05aa22b4266902684af397461f864082273b0445c40ff9d2a32ac13b80ff10de162c0898275195621741558f5501aa09f4451884b044625843d341138b16106c655827710de32ac44c85db195610dc451909b0ada231434c869317821e9a07fc58b1d2a106c21b85db0a8e09dc2b680ff02261ef434c86ef204a14142248bad1c71044e07f827704ea213c2c58275022603547474113822603fc13b825707ea20ec111827f13d23b7c430427f8ada176c6ea425781fe09dc34b883a822703fc13b886681ff151c2b6858b1d2a106c21b841d04ee09d476085db01fe044c4c789890dde1a646e691011362434c732411381fe15b42c58e95083610dc13a85db1072382c13e86ef0b8e373488088411dbe20f41fa845281ff162c74a841b086e32ac13b82751d3a0eec212842304ae2154387871110a63b7c42d885107ea29c44c986eb022607b4284827f1d5238ec08f879501fe04441278c5a87773a742c58e95083610dc7658e0b0446399437783e70c7608cc06a83bb1eaa2242765c27510ad3a762a3856d0b163a5420d8449086e176c5d686990dde40942828e389c8f122c7234e9584ea040222cc59108b138e62bf85891d9537362a590ef0d3132ae2bf82751bee162c1554c618f7a09f44634bff8446053465547bd90ca108c43345db8f7a176c71c844904ea162c08082ab07c610741d8835b110a0064030834e833313740cc47bd874e176e13a81011d2a38e4220843704ea3b0474e87bd04ee15fc2ed8df717fd176e2c5841d1d3a38e42208e950f7a09dc2bf8ef50bb52ffe3ee8863111e3b4444645db823e03946e687dd190e3184620910f1c76176c1b7904317fd3b4673288529d9739dc2934ec39e3a3552760c58b13892eee5dd8f3a9d6b07a40f28cd69d3b38bc74ac58b04ea0aaa747c2ab1ea92f2e5e588a09ca7218408888768f7b394c1ae858b04ea040420e87bd110a406a746d003083139fe27788b49ccb09f437549c5820241aa4c7c989131e382c4e24e5784762dca155c3df0555394e2798e4f89de22a2723ce0b115938e62c58275055538be5e78f549593040476545598a822b22226c44d1f0512be2ac84ae92ef040c4bb47f580561fd2589c2d1162538a6267915a98d7) (ReplayFast.packedGroup 6 0x3e842664999a1de21024c7cf350a89254614c87a8922723f480187d08a2f3a4414cc2990a2e36f2191c2f3064523f622584188fb33bec8768e9c8f6715b42b78a5e8f63423421b91268a13109c408431b803e0c6a269c5010a110c6e00c8e170a020c6a266c17703e2073a264c14915110c8e23e83070fb1049609283ad064512de50b84f112a1073687a81cd09410c6e37c82ed1e6a1262092c323024a13e418d84b71b1d0c6e19183a30635111e0bb8d85135d0c6e47e84c90aba049419183a70df213e418d824f09a60f7c2e389131c2e0ec41a484990902111c080835b083d0c6e09283230df2171c09283230b66244c1d883a70df2385c08e8df301560a3415d835b0b160c6c20e44c9863e13243d984cd07f21ec23d9c3eb0f65244e27c86f90942126c46ac2ff1e69133651a84c91221111e2668293088e235247ec12506461be44a4897491ef256c1f58958896f038402188f686470c8c25b898e8c3f187c07948f99dc6074a47bc6f90942126c3f9c3071e6904c62a181308fd32e6c62080eb190d111e6c284468edb019c73584a08dd70bc480d44d3823e03946208c870f4613245b041318262126a263c1f1226912de26984c710310c8e092862d135a011c23e84f90aa21be437583232206430a191c5510616259c25b83228dd71be435dc62d135a011c17890b912e912162828dbc88bb1fcc1f587e887ab13cc22e43c588561632092c125078a205c26488a682bf007c00c815e879b15c44ef43c58aba373212bce59072a0d9a101c31f0992130448587b4827f2f5450a8bd5142223f2092c13f01ca049409f82030aa63da411485450d922f3c7018df1026a4552101c257040604921b3c42d0d75095e09f80e5027e41644d0810104ae0f3420e4257824a095c1d183b1133a121212bc101085a0d9a09fc125027e080e27d839f075605ce2d986f91be628e4055413f824a04fc7b4817307660e94889896713423bea0b9c13f02e604945e18203078a095c47c856d11ed0f1614383b1023a2662101c2870dd60f5209fc173024a2f0c2d986f90eda0eb41d983a504ae26740ae813f078a3c6c6f9828d122504fe1d983a5133a1be40558df314860a340ba820314ba04fc0d443c58b660f14215846e878b25741d683e70789267637c91090a2602aa1e2cf6b13e6134c1e2476d824a2f0c4f181730eda095c47c83d511ef15544ae88f68edb04943b6848491ef41c437243d58b660f52242c6f911ee266437c88f707461ea46f98a4302ea080c25d8485035126661d185b30df21ea46f989138a2637e23b6c6f911ee1bae1d888de8a23040420f43d58a22086413b84fd002e26640608d3c82e72f2409286f902e61db418182ef06e642e41e9815d004204fe242813e87a709dc4cc4173824a05cc5e1825707a63d3c1c784370b661be43738df3085a3d541f386eb110a09ec20e831b05750f4e7a78173024a16cc37c83d307aa162c1f283251be61b9c842890f84820aea288c6f90432442413b84fd048e144c79890f3050e3ed21e9c1731d8a04942a983e7079614441e981248a2316cc10c910909fa144479990f287a725745e1825707a63daa0b9c7fd06923d5209fc1731d92370409f48f7851a1ea246fc11d1f691ff620283d68fb3154c86147a98746457a288c4fd0a211a5e2c48bf2899b08a41258293852602aa092c125074613322cac0ff03a9144607f8246899b13340ba85110249133609283210999144637c915e899b1be48b084be87a7191426688d2878b27cc2668909084e244a123c1cf1cda074a092c1250aa6091c25b82470a0a1ea428782570aba093c288859504f6092c83783e10d2d091e12382570b4a1f42123c55d049e049412383df1715091e09283230fb20f4c124811f048e0f121e9c4bf13ea0f4a3ecd14b08063fec7b14125824a1ea42ae8411049e1a5e08f8247190d111e2c48e44848f1a5c5b084cf09a63bd450441258f521ff44ce855d049e111c12383a906121f6447b812516e5111e28284470b2a09ec12583e120dd111e22382568ffb0ea44ce84470aba093c23189f504920c243ec88f71972237c3fe8a3f1de2243a4fac3e1097d26761d487a9061215741278d5b11ee1f6626784d30fb227d44ff8ef113391ea61f387a91c5e23e225bc4b7048e15125c5cb8b02e60c8c37c8021085a37aa5c5c3e3097d0f4e19286f9097637b41e980ab1bd6161c2be8eff043610d475443d38142370c77f83d31d8d23e62ae8d1b22c6133c47c47a987ce0ea45c58f4f22961ea47b14d599e7621e25c5cb8b0a23144c28886f91e31346e26984cd07de244a5c5c55d049e2e2c0ba86f907660e940554b8b86461be425d84bf214e02a41928f0907520c241d9806901563dec6e18b8b11ee346c6ac84df1ac13c261d4835a9dff161c2be85269de3109c5064a3f940e133451f47fd8ffa13343ef4ecb9f7a0e743b34e9d88820f926e1c1f303ea28ba5b8c55316e1277e2b789de99b33c5443a49f39e3a33644f94c6f85aa2b762018f62948b0e246e14a1b89da442a509c3f318dd23fe09d81a88abf23fc4f8887f10f2286c4a78a13051e384443e882710f63b2c260855715b2157a509c7670a2e0a3c7de8fb91e123ed24a7c87f148a3bfc56e82751de2291477f8add04ea253c2788a1295bb13ac2d288ff1c723cec2d288ff09d6)) (q (ReplayFast.packedGroup 6 0xac2106c21d005e0f9c0dd89ad229e108427c820d13c61bec15281250aa20a9c1eb80d5055e248a158c3fb0ff10abe5648932854f0c1c1798a7e84af0d9c86782c904ad065e10e802f07ce06ec8a7857d0b16065c15e85b3032e453c2c5890e841b09cc10642a592b60fd44a5421d8aba00bc3ee81bb805e0f9c3ec402f935a00bc10c81bb005e04942a884f9043a01a4152828f1d9626cc4b58b8b01520ad46c483cb21d61c12152c02f0b6613e40dd81250aa20aec0948421054e0ac41524129825228e2152c02f037616cc15782a5060e13261798fcb14fd0abe2d984f9055e2902094ce0902510aee1398a40837700bc10c81ba857303946988ccf182631540d985e2854b26c415c41bb96b206ec092892b054904a60948940854b278c838831f11d624e44a0852d0992261a0ddc02f1ed23c7c4d18e64810b27745e4402f805e06ec042827f0a0209dc0eb81971736424473240858a0215445c3850104ee0212106c6e31ed210b4152914f1e6a18941ef8d18837713e42a8815503760d9c01741979bb61b9a0aac5b304e60a1c23482ba825324e429684f109ee42fc486402f96b2237c017850104ee073c8788b9b1bd606aa017c55d16b2237c20890f103520a7478580e5024a12245f185e3000230a461b8c3d005e04a40ed80b3041a18d431986091c9a05547eb819691bf09cc5188501010b075c13986e3050e08a42a8898f010a237a518cf6904e60a1c51881a51bd642225acc4f90aa20f1421587d904e60aaa477c551217523ae28488ef11d526fe6378848934f0ec478789b293130b544d94941928220ca062c0c503ad24ce4d38933137e13dc2ab91010a8e29c455a86cd1da20fd48808fa9131210b47fa4933925a0fd44994a07977a21324eed05904ad23ae5de8f290ae223aa4d3c9a707ea265a4dfc99f07ea26fa49fc58b03ad248e4fc880f177a0fd449148ef902213dc40347f1836a2ff21e2c5b107891f7e3f88a0707e61f7a35ac6b511dd23262aa856d1cc22ad436688c9042e13cc461452d8a5a277449f490998622d640bd8c269193232427b89088fb71f6c429431f863e3ca209cc1391e6a02940bb473980f21be403a8738863f281418f4df9885e19fa39cc009137a1ce26f2c1250ac9373645f8de503a52ace5598f288cab19548194413a02a104c2cf4a2982663bda047c03f011d147e514851e985b04ec7734925985a2492262c817102a204c262881086eb13f4050821303f223e41ba81d282f3342466790eb02f239cc6a64dab819a0ed26c4c5151be63bfa51bcdeb0575288e51b82e314451ec63d885929b0f152474349e18ae215bc4f04cfb9d8a36ec24341659b8205942ce4a2b83ca078c67d4915922a28aa47dc01d11f62ed26bfc111105935de0928f28949314ac52448a5914a226a0f5c38903d533e64378111114528ae51584f713012e862139062973f13dc4434a27944e2e845cf83351aed2e8619d832d17412e966c38d7f066a2e92253c4a7094a33e205fc0bf039d106e20d836b083d2ea6211879c90030c7c4004a498a924382504c56d141120165248804974f36ac6fc8d308f8b2ea46c48ba71b991ee63dc896d07e21f12490c3fb07ee2482732c4f90902127a5c3c4310b6925a64b48b81094a2e1a731c215055206947134e45808a0c3a234c4691c3125a625389689c7b0cbc6814e2f994e2fa40d98cd686d70dac4d04df989be36ba6f6c1251add37ae050811c944306fc5104dcd9b1240ea6e1cd6919ee12a46ba4da3a1263cfa6cac4f31779364e44b8423114114c62b086cd0d9e1a7c29845378a6e0f1a5cac0f3172935e603c807503a9356e7098b7a9a3713c479445bd89fa3f42270cf5309c23c5c0f385bc927f13bc49f4cbb875227d2131c2630a8932e62b7854721d131be2b78ab4985b0fcc1fc889097f731bc7c4455989fa028410d8559039d2fce73b81ce945b16945164bd5a1f220f25e7c55f140d250627788288a5b27744a044c587d614b209fc13f098906660f38198855b02bc156439b8a520e6a49ac9350dd711fc3754bc58a9a398a5d1c26522b125162b78fac8a63152429845dd809238f22ddc0490b7509b61369116805300a44a244cf899e17721e0c10b22310b7616e83c0973709dc65d4b8b83e22f1225cc56f09710e6e2b9839a8877041c21d45e981de17a2519c0b9146510f61c2843c8a37032c28d463d8ae218f2544c42717f511de7908f2c85af0b5c23b848c94bf21a43d08111113929762d88a2c94ab13f42dc4a519b2a369c1978bb89487364c6d1832f176d289e6be8ba3065e35e212bc36706b6040412b426384c6289a3f8c3ef07f61fc251fc2d51fdd28e64f18f28946b15c42b7885a838f15ec2bf81ce811f071c0474a1d81aa2f2250bc8950846227a50ac841084e20fa508c897084e222a17dc2fb1365239e2b8856f11cd0d3e8768885069d28262b78a4707d62952485c81109de206a22ec90b08b927fe44d8427111d218e432842710c527e6732881093eb224c213888693bf144c25f499d94a22282284c509102524464ce8c2d12211ba621586e885230a446f040bd817a074a4a9ca1d1a79252e4ef894b09de254a4efc4f109ee27e2222c5031c71098e222826320d126be2a99072933b108c40a48a58846229212dc4f104b523e647c81ce8dd3111474686e8899b) (ReplayFast.packedGroup 6 0x2834449419583d6098c0ca828d0fd627e41fd4195832a095a146c195107d098e13181eb032a4004447426383d60654092855517f6222a0f5c195024a07ac838883f111615bc2768bc11e521fac17d83bd120907ae13181eb1b4627fa0f5c263032a07ac849888e83d70654092888b09da07ac5e04263832a0494131857508822852131cbbd04af13b444541eb90a620fc441857105f60ef4794419583d6095c2798195084a098c88087eb102906561068257005e15742798125079a0b7c4a782d503d6065414a822921060a342be8412851b154c14a8229210615f42c58a3c83d7065412b81eb212641c20f5c1eb142a065412b829509e604941e688490ade2ad42ab8e11056d095e0ca822909e6049412b828d055e0af42668125116e39843668bbf1f150af609284f3144a05442d3842504a20b5416f82db06be0af41798f67133a1c8c2aa8e6117921b3406a86b11b16089c27042f38aa6108452e42bd905a103441342af89e6049442691011cc21b3434f82af091a11c47c542af85aa0b7c179428d855e142212bc12504ae110c2798a0684af049415e812509e62ef43f583cd05c6246a0cac125098a065414685590892368c4ce825707ce15947eb86cd01aa1a7c1914559851a1314221c4f307f7049417d83cd01aa0b545e4428d832a0a346d19070851b13140f5c12509e61fac1e682e3102506562628125041a06541fd81eb08860a34266cf890aaa09fc7b3428d84fe26720f5c85f051a216a0cac4f3024a13343f583fb0b4e109c50889ff10aa1c7438f85551bf609f41518195207a1af42e1810703d513362798863177a21c2262c1251092262c26284cd0ab2368c880455989e604945e08f2905aa14c61f390ce899b28545e082e31081131642482bd109a0a364ee828c84c7154c13144498aa61f6c131c6e904c5110e16a8add1ece287486343fb89e61fac09283cd05f60b5406a8bc909e604941e682e3177a246a15ec4f3142a2ef415e83cd8a8e14c429585291f6d0c8e51f8bc8863313d4279892e85f72b2429485351b150ae62ed862c839b14040e642b182161122146c42d063100a619d8028841b0494106828d054b2f647dc80c113810a36106802f054a0a345e1895d05720ac44fc88e705f6169c5e288ca85f7281446d42b192ba2f0c3f5910113160ac4502893685731d9c13986e31ed225f428a8ba320fa160c47e42b182960ae2152c20d005e0a341528bc3102e19144ae82b1079a151c55a85770a5e155c3218ddd12f50ac64df8557138d0a963b382731ed225f45d1855301ca3ff454e428d9bbe0836092820d051a0a94447881f09e61faa146c28d041b0ac4152820d005e36fc5ec83fb06461b2422182fa86471b2419143fb833a0a1c7da8ddb1e250bee2628e2910a50ac6152820d1b7e2f6417d83fb099a0ac42aa879b0ab20fcc06c8a1321ae0534471455993b638a448244cd87f6083415284fd04ee16e4221c4f308831fac2848bbc87f708341528dbf17b20bec01782b106473ff4863885885f706741438fb51e2610ac1c5844308310af617189ba854b0a9442642b184ee2952152c125041a0a9415e910105610af613b84fd0b722854158cd95107d0a960178844841b00bc152820d0562245409285a70fd6233a15cc39b14922ad2158c84d041b0a9401782b1024a28ec15c88c312ba083215cca3b100e13cc51d820c85630a9415e82b1024a398415c86cc85630a9415882bd024a20fc73086cd0d3e2024744908b05aa0bce206883c857b24bc279820d11750ac6152802f05610ade4d582e313690ac609282b7056228ec10684f310510ac615781251cc21b342b6821710410a9601788ad005e20bc15881251cc21b342b68547173e09fc15242b1824a00bc15842bb8b4e213215cc56d2202085a15bc50911910ac64fa8b9f17790abe3f68a14854b191434c428d805e22b2106c7eb104105565658adb02f629f2094cbbd115902a67e58323219d00be4d6896b005e3f2c3f98085219e0f7c701402f841a04a42ae8155005e3eac2e387dc805f055409490f1041a00bc2ae824f0fba02a44d98db305d9083609480ff0a02154410685a512aa112c7d589c9185a2fca106c02f02aa047c878812901fe1404266855d049e039409280a91b6641dc13d85c7082217946208c870d421e8c2838bca82ab04a407f85010aa20f12054c0ff0a0232cc05482b702aa065a054c0ff099a02a486e8e7d039d06ee48b8848832f15442a241558ab23c3a094c155005e04942ae892520e2065c0948bbd023e4194559419792b224e40cb86170f3504a62d28128832f24e427784f70c2e1f0a0aac4f90aa200bc1e284411df603cc13c41299e5215c42b7844b1392216a017c9ad005e0bec094815505520a1c146802f024a13e44d38219213e06ea0aac129005e0a3427c85b3136643c422387a906961ce2094c02f05f626b4495819702522824838802f024a269c5ec88f7063d04a60cb90710aa204a423e903109d642ec51a8d76825300bc09281291f7a269c878829917b206941ef82b88253065c838802f024a154427c896b134e43c4106854317b204a47318154841b13e42d9896b21e2111c05441bb81ca35742f18c42832f0eb4017c9ad0376065c3b3802f07ce15743ee86fb054e0f5c82c840f201a1f1456c4197832e0864106421d87ea))))) (q (q (q (ReplayFast.packedGroup 6 0xf4639811d080600c45bd8cf101de1c3c6174403807a31cc1ddc0ad08d60472122c52119b500c677c803d18e609142338cf319e2371c6758069068e33d467690130cd2198473a8ea7185e00c46534245807a374463941a78806039207bc3e119d903b62f780f6807b00f45bd8ef9007a2dec0568cf101da3acc6174069815a01a201ec0f119e20f840788cf107be03ac617803d1cb2039201ec0f119e20f7c2f2803d19e6041c0758c2f016a02b41258245034e2fa2122c07702020a4c803863e834f33b4012824519de387c0d38ceb22220d84687424580da01240568e1f034e33ac76e866b1c9604f60ec8e40807b03c467883df01d630bc01e8be9048a08a40d383e119da179409e810118b904f66798107016a03e409e41a79c3e013c379413d827a33a4012806d19e601243178edd19de19ac4fe8e4b19ae077c0f68cdb034e33da01ec0eb185e00f4070413d9c3e33aa056c0cd0182031c66d8be916f604f40568c6b07751c5e19d8cf48d430cd467a4387867a33d218ec33305e70f8c67640ad8b96175c1798cf7018e2dec0608be9004a033466d80ad00fe3ac41568ca7035a3c9c66b413d818e2dec02480c117d2009403680cb18e6033466d809f15aa03c40758cf1185e0f841ef8ced0bca33cc0838387063a17242e6866714661a8476e831719d2335c67582bf1da604f40228020870f031c5bd80cb18e603c467880eb185e0f8470f8fe4863b02b4635805a85e70e1c6788615019631cc08380c117d2031c5bd8389019a336c1c38cf105e601247d385050cd60c74379c3e11fc90c761f0831d19d90e1e05680cd018e03045f480cb18e60bcc6758b7b004a0ce456683870b96175c66d80a1055a01fc66b81ad1e49108e1328cd6870f1c5c2e542f3819a336c0638b7b009203045f4802500da032c6398ad505e633b41c3842319e20ccc56685c90b9628cc2eb8ce90de6027c122813313d51c5e2eb8cdb0de73ac46534423819631cc2118619820e18561ef8cf288470bcc6768387019a336c0638b7b009203045f480cb18e63e9c2e684231956387c6174423818e2dec0668c6b19b50bce1f083e3018e2dec0658c7319e203c40668cdb03c201240608be900da02b467984550712041c71942bd953a1632113c1250b4d06f61f390a30fb9063e14c80aa831b41c40de8773084206347f688c5031e26620ded0710e2e15446c981bd142e18b423e86eb060a430a0ded071084206347f688c5024a3abc4528e610d9a1ac418985b30aea11e428385db09c609ec6468c60831f1fb4488418d93321f6c0c68a1705e624440a4820920e20e9c66c84cb037a18540c78055057906f60c68a1712220bcc83883a719b2132c0a4820906ba10842ba86270c761ac40de8ddd046e089c21186d70de629c44628f611b262f1c3d888a48847082432d86190fee39ec0c780eb020a41042118fba85e706343de827704e62664463891104460bcc50b8ddd0c861b5c53887e6831b06343de827704e626643f58bc311491fae46382f30b5e231409290b1029224423f3c5af118906360c687db81fe0bca0c6c911035a15fc2ba89990fce1dcc0ae87eb0fb62314211818d09a2159c43b418d884626640a48209153218540c7818d009e059c07290950f851f6e0d6829d0fb609e23f3c1ad053a09e411485851f651f6e4cc8149045206b44488999053a16142bf85750a8a11f43b9815d0fd622642b3811f175233640888fc68fb32f5443a47c398562d740bd8c328c4710e431147b78a96273a3d6c19d03a514de34185368e7f16cc14c8ecb1dce05940978fb51e262f6211ac0d9136e08d235ec0c300d118e6012802d16b918be16183610e7e3f34040431d9dba0c746b084ab19d5170e89c85c31396257c49d45c3924e272c4bf44cf8aa2263a1f6c5770c5e2ad21e1c42301b20fb422d82338c7619f4119853b0785130627881930c723972151c27d099e13041518dfb0b4e1af481e85c30172041c0f38a448f57049451d415782b2055c010479f93862012138c279194a09c23cdc4f913a905fe3cd817f175e06045c0417f831605fc681479b9a8e2e440c18cde8e9304cc6ff472397261c8c0c5818319b91c8e5c6818116f91c1680d847f13411bee0ff8e5722691ba6026807306fe392a373c047008243420a5c14b118118d631a832d06762da235cc54b0d711b7e2a68d9e8d4302cc644463599220cd45b34633a0122682312c4c31031185e27e80c5917e0314034460f809201345cc46098a421d222f2cced070a33ca2edc1250d7916e637c807b00f2419c3c5458b827e002214dc29b1cfa074a2b5c50121a115667d08ee504d1138687a802102b224d205ec0bd11f113362a68479128913162a990fd18d91236178830521710f562a483d4889315b42b88942829705340a5892c8887157c4f34441829a375a179c2f310590bee17d87ab029a1eda209c2e113490fee1f88d0c879b3c4c0e9435f807e1b7a191c13b017d0bee0a787ac85e7108c41542db802a00741878bb4857b2ea43cf420d82ba083215bcbed09563032157cd7d095633f2146c54909ea053c315426387de1f9a12bc48920b507ae10c8a1b0a0a44220cac02f032a221c0ca802f03d6049412b827f0c8a2ef44568195005e191409288a90ade183c2b54257832a00bc72741eb832a00bc4fa88450f42) (q (ReplayFast.packedGroup 6 0x410201ac05719de01cc30a8cf1013a33a408281ed01762dec01b8c2f006a023c5f480b106c245942ef408f8652384a01ac05719de01cc30a8cf1013a33a408281ed01762dec01b8c2f077a0b5467980fd016202e45f48cdb006a072467a808f0cbe199c2868ced068e11b42308ca709420f6c749408f80ae33bc1618037185e0ef40198e7f05ca122c1ae808f194d03f602b8cef00e604140f680bb16f60b0c01b8c2f077a00cc72586630a620b9205dc049067202d471083b6813b18546788cf300ae33bc01b8c2f015a0e3c7bd8cd7013a33ac01983bd058602ec5bd8339076e17242e5865d0cc20b941b08be900ea374c1aa8cf6817700dc617861519e2027467583bd19e6015c6778031015a03f467b80bb1ba62fa403b83612082033c62e40fd806e30bc04e8ceb006633cc056838f1ef6335c30a805719de079c07e8ee100ee01d462e8be90dea0d8436c40e386ba038a07eccd703ce015c67784df0a0a00dc6178cf119d60ef467a833701fa33b41a38eff07b6280a07ec50d094a142a04ec62f0c2a33c41c380b5006e30bc0138cf3015a0e3c7bd861519e22b342e585d721222fa403f8e2f038633d2034c6d1146618c2031c0b1016a356c5f4405780c601a46398057027a0272034c3bb00ad018e1f0805780ae2fa4056838b06de023400c835a80af015c63982ad19e6042c02b8c73006e30bc0678103040217ac15c811480af33c403d803100c62dec0348ced0666372407e806306a2015c20b8cf280d30d44031805719e62dec67880690217105c62e4069815e00dc61785e9034e042c675406380c60d1c034406399da0afc6788037185e00c40568063007633ac1eb832a857f33b46788037185e00c419482f519d633d41de82bf19e6404c3368687024a0ffa15fc4671ba10ab61a88057006e30bc0168cf1006202c408384551db6045c1ae82f50c0633ac33582be80af2dec0578cef19e200dc6178b7b004e00c4056838b00ae0ab41da832900b21724333888519e233ac15fd01321da33b2156c037185e009c018835d06de0da45f48ceb067217ba02bc3a9089e33c401b8c2f16f6009c01882ad00ae173c34388851ef233aa156c38b16f600dc15f8f5505590afe2278cf1006e30bc013803119d60ce41de83a0855b0b241d6901f0e360c2424b884683eb3f0c02c41c38c5e00dc617802d006217bc6e486bf06ba17242e586671c5a07d466d8047006e30bc018852119ee0ab45e68ced1aa20afc007904503850ab667b8497110a33bc1568ced0976372a156c2c51aa107d60d6804703623a1466b41a780f600c46e4841701fb03f462e410b86520e4c7af8037015a2b541b48749076a26b47a7830881fb00dc61780cf0b92172c2fa85d701fa02b4085810919e633a41ca8f7b1e5e0ab209ec36f07822fa42eb806d01620f841ef8ced009a02b467985e5020e04f42ef409d99da0e2c05681a703ea2dec1a6910d076a33cc04e840283eb069c67680b5079e17242e786670c0a02b41e88ceb19ea143467b861903ea39021e8c38b006202b41a48417076a33cc227904a879f02d401b8c2f004e33b401886a100b1069e01b8c2f18ba033c08182b919da069c5bd80b5006e30bc0138c5d02060e2c01880ad022e113c1da832900b2173410041a798ba0e2c056834d221a0ed40d38cf2822b00dc61780cf006233c408a8ebf16f60bd467543c1806e30bc1ae836f20862fa2100c037185e033c08185f901f907d601881f50402336c0598ce885eb0b2401d834b2091045601b8c2f1d3e33cc1f18ced066625da059c0b9022902761c5844f00f602b417a8c7308d61f340ec809d021a33a41498100813b33c4036838b00f602740598cdb17ce3cbc67b8ce90b2210f44428cea813b0e14026809c85eb01b41c2804d006202b408380b1027a38ca0d3c44f034d0ae630085f701f9069e01b8c2f019e0e141e0403da0263d1475f4037857200f41e78add057233ac0d38cf1006e2dec19c82f4879f0ae467581a719e200f422780310b9e1a1c56e803716f60ce420082b9007a2b747c083a903290bd601882f4876f00ac56642b985720f4436d42b9857233b40d38cf11b8e2dec1998dc716f642445f48045006237242e78687079e0edc07443cf834e33c401e844f00620ff215cc03d07521b6c6e58045007a2f342d88313079e0ae20d3c1a7007918be6e38b7a855b335c1568cda8bdf37240578eee8a630d741b0840381c62fa2180cb7b006201746e48300879f1be467a430197d231c47188846807b00f407242f59b92039c5f4403d815a00f418082f519c634621b8d11119d90c0601e80ad07160ed417ac2f5080a33c217ac531110a0bd41a58b7b007a02b45e98ced079e33c40228cef006217bc5ee8be885eb00f40568bd319da0f3c67880450062341c7208cef17ba2fa42f7806516f500f60568ad5007a100c678903905ea01141b883011c72381c07f8ebd00ca2dec67a88470c5d100e1ae83b7015a0f3c08e8ceb1a022dec2018c728bdf0ccc162837f1b62372201ec57f086a0d7456a803d18e617bc67890391b8e0bd45bd8e070a4a33d4638862f867a049448145ef876e34041e78b7b19d6100e38b80b5005600c402c85cb0cc23b0407b403d9dbe10d401e8369083216cc774403d881e2dec2bf803115aa33ac2928cf518e20cec3d74031815a) (ReplayFast.packedGroup 6 0x1632013c2fb004d025627d808707560e7c04a842f1d220a4c056809d9f4602746fb40ad82e2111a04ec3df083102568568e26811f00547e588fa810f018c27d8feb034201e4748406389f610bc13a80630b1a0c4c2de809d021e150413a85bd09f6074c64e8087073e0a4a031c42f04ea02542bc8bad00c6021c04789a916ad023e217808f1e010256047842f175a15e40318087033a3c04055408f972a09d427d842f082e0d5c04780950b19023e13a8541011e405204ac35700f639dc1ac8b95082e01ec13a84fb012a37a40ab8247013b0674748409584ea075c0e38089033e0082047c26f07563dea031c42f04ea13ec29287ad1d21018624b83d880bb019c062405982b2133a02bc4dd006f09f42ed4029843213f413b828f1d960a647da873f0799009e3df87cf02921ed2008c037006a009c7ab85510652001c01480590022049418d806300ae23740308bef169e38940998e3700421724011804300ba363c00080d91231018e01b80350052004418d8157025e06a46f3907680c300dc0138011024a001c244832900c22e2471286130d5a136a030c011024a122419485d28023016401b8007004e0ca45ce80570022300401e8d2080b300d40148551007e3cd42698c6c8023015c0138b9d006e00d4014800709120ca409781c505da30046af80251b72288480c85c90b9634e46b68e370cc207740b4801105ce0d743824057806e009c63880291292092c0f987a8805300dc0038027065201e403a86f918022e746908029007b3ae46dc4029804e00dc7f0803d000e01e437c8d2103c62e7403a8c01015e01dc631807b1ada012c7ab8c710a4200a42dc906707c20f8c37f8d6f1ae60fe4158403d80f61be403c87430f1231c42909066806f009c194803709460c84307803d00ee01e403a807b0df230045ce8d211ada359c63180af22560dfc33582491aae04244fe403d806e00d409682ed0c5900de01a8e1b014a04b4176901b006a386c052812d1c3a3e7c0a08f570a863a6c02181591b1e36147d083ad05321a5c0c683a70ab2278c0808037024a0c7c129852c806f278c4b187a71132228c54b884a806b009c4d9896b135a0bfc01a80370272211a01bc035004e00dc12189bc806f00f401b80351eae0bdc01789ad1162009c2a884c700ae0294053878b0a32141c248405792d623544d9403d85ee00bc7ab88b9006f00d44b5848109f226b401385a5088e211c4de8521048236f201ac96b13660bfc17b802f1eae1d1479a4031937a04dc01880351772061466940358316061c5bb40319aa62e5c0c48cbc804f00c427c8026806300e40188f350696406a018c039013e0182014c5e11b85009e250849b05fe2a0404f8f34800f001c01a8027068233aa013c007065200dc617803d16f6009c01485cb060100a601b8c2f00b233c41de8031007a2dec02b8cef0586001c013832919ea00a465380ad0cc20b941ae83611dc62fa202cc007068a00d2003c03d16f6001c6758717006a0f840038ceb006e30bc0188cf107ae0ef43ea4007806a372c1c68cf50df200dc617803d16f6009c02b8cef00e600c405683e3011e02ac67981d90702001c674810d145e2f9c66d8c71016e1772003c035071a33d437c803d000e31cc02b80ad1d423dec7978fe318e2240201ecef91b8e33c40038c73006e30bc0188ceb077a3744747879c806b001c639803508ce11ac1f24035800e31cc056811c80670e742cc8de0800f001c083805719de00dc6178031006a33ac019803d012a018c194834d068a2dec67680b500b217343744063812a00d4675805719de00dc617806317d20d8482185d7013a03da031c095006a02cc67680631e063f92059c3e10129018e01e8007020e015c677806317621ba204ec03d00ae33bc0038381020e01cc02680630bbd0256678805719de001c01a8ceb00e60e04083803d01762dec161843b0d1a19dc2988352807b025401b8c2f006a33ac019805719de00c401e8b7b013a02cc1f08ced1fca07d2059cb7b19d6001c01b8c2f006233c422a83bd06721f5c74787d4813b00dc617803519d600cc02b8cef000e0e04018832900b217242e786670d0e3b74676834519e211547bb403d806e30bc01e80cf18ba0274080403d8166336c01e8cd703ce148467b403d8166336c0ec803519d6001c02b8cef006e30bc01880790a4233dc7528ced007a33c47818be906c233d48218f0d0a1902ce05681df03b607846748cd719ee01e4750409d80ee02b40ec80ab072233dc0f681e7084633a201ac0351b8e2dec67a808f867a0cd407b8cf0806b00d462e80770c5e015c6778007006e30bc01880ad0092009c05a80590b92199c64081d901560e341b84035806e30bc4bb862e800f33cc02b8cef000e0dfc1794007800e33dc04e8ce919e602b404780b3006a38ec75a40b399e60134179408f8172091201ac00719ee0274674810500ae33bc03986750bfe00c40598244800f027467481050c2a33c402b8cef00e600dc61781ed000e33ac01a8be9005a02c4071862f0092023a071c61519e233cc071831d16f5038e194800719d602b4390408f9c422b3201ac007212233aa003c09d19d207b4082861519e2015c6778073006e30bc01883bd01762dec01a800701fa2fa404780e300ae33bc1618037185e00cc01882e50cca17b406e40fd86c2))) (q (q (ReplayFast.packedGroup 6 0x1cac81881411c021c2a164c28900de01c438882590e290afe15f872f04ea0b2439888d908561c92164c2c909de1c62164c73100e601c416484e708e24392164c22700e601b435b867b06ca1c62162c2890e290afe13a8731085e3fb20f7c1ef209d024e1b7809285773d0c84042898b5e1cc2113c4250e3100a6128844f03ee20c44358029116507de11381f7024a0aea113c1a70d9a1a7c3d581ad0912089a115c45308a2382a113d05b021107de1138125045607dc27a82891e5215bc4244289835a10840c691010aa6018c13c867e84572a4c0f341f783ce04942d387670a0a212454985650d9a1ac47cd869d03223da441c41e7844e210a0dfc2891bd6405a0d5c55308221f7458a416183ce1a54239413b8aa610d433f40858ce2075a023c1bf21ba28dc0d5403b885a154c01d813301c243ec0b0403b8076011c202842d2299011e76f80e1008e03fc2a9904d03ee1ff47c5858705fa35e44d78084807708ac5e4803b0276011c2a982bf16e6442215fc13b007603841158967057e120c1b983d2857f0c340208bd8807713f41158bc90276011c1158f4f13e2154c15f843507963dbc08f819509fe040c01d824f190e21fc645833d16c90afe07f8d790276011c2a982bf03ae010482e42bf8aa603fc292413b845603840238553057e140c7798de31f16121c09d83730b290afe1158bc901c2011c2a98cfb1f1508ae898821f885a433c1ef8e030555038621680e082fb027c05383b481c3011c7c5850101fe010c1ec80611af20a9a021c0e1008605f20adc407229902162438a29002e0c8a023c085008e08ac114815a810b011c114808482b7087c0708ef2808f011c1158cb104520d9a023c22b045203fc023815a843f03fc28180890906010c86841f785d61ff20bcc1131839040e67c87a681d305e442140e388961442025c0e912aa16940258e5f08962724288404b809632a414c810301c5063e23f82d2820705dc70d8e6481c70afc0258103031e033406384f90aa207dc85283df203612843e2847f17a2203c1eb80e283ef0a3c0258103057e063c06680c7048231c40f1c1f7101d04862d285268207012c65489550b4a0afc305832708fe406a074c04b0a2d0196768899f1402282c25b85f080970a6415f8077003601e400a801d00ea01ec04f86f9058a0d7438682c9043e06b4032812101d23f24611800116ba314c60c8c39016a2f2c081863909be012c2878c588097403c0bb8c33189a012c1bf81e30c21087e164809f002a006c27c8299057e01947e0821f206205dc39c40fb8df2104407d42c98b5e0a3c162870d0df2169415f896101f71f7407d42c5813e255415f83b48587093c00842bf9f56254205dc18309aa31d42528c7a816702cc05d8b4903062f6a05dc18901750ae6184830f0082286215bc04b225d0ac6867818c855b2bcc6e242938d263cda138c44d158509be3c88d7f104908d6170823484d715dc6c386430771099e06c87b682f3396c42b416f85be361a084c849024a40ca005c1070712002a07dcd6f00ee01e403d8c691a62090c1208d091b06266c095810902f23154067862101f617f45d385f90b1e183405084a302dd05e66b780791a62090c1208a2b00ee266c03a8c131ce2342466781790dc23dc212fc4270d31063e4aa818e84bb04942b04253829a08dc19885370c8109162a6849d0c7a15dc10281410c9a347c0e7422da20a00ba100c81301b220220fbc11f16c2045631a811483eb018c30f41e787ee117a0f0c339076d07467e5818c83930ca43dc41c788fa154428080c5045241ca0e2c54707d9070e07e8878835315f47cb8efe834f049473041a180ce185a0cfc3cb061105f602289b282f7433c2048bc882e31bac270415b808232ca09fc2770432254a09ec2b7182d04e66268c9719562eba09bcb37065e2cba08acc9719260cbc5b6410b88620b2a07ec3a90aa213e41e28efb01fe0e9420a40f781ee0e041c48d9c81ef36641c18da481c71f645aa40c59dda126a05dc17d169502ce5f28bed02f62d42052c0a51c2e1bb2052c6ed1b960b3c24f40a1814a029c28c409d89ee1702043c1410329018e043857f00c608a42178bad013a16cc2d5839f1d220a4c4d481351f4502760508e90812b02740318087012a074204ec42f010e2eb404e830305de15fc010900707562d5c0d089a8813b02ec04e80b3002e00644428087085e2eb42bf85790a3a3a444d48f11062a07dc13384bf1ded02762178bad126a10bc0438bad060a0bc4031857f1d0a11dc1cf809c812b021c2bf857900c603cc2178bad012902ee04385b30b562e540598019060a0be411480c5049e02ea062d007010e10bc5d685b30b560eac748817505263e8a05dc399027e359a059c229010e15e46dd842f010e2eb401085790a8a12041d38ed6812b0d6420b822d04d5021e2178a4d010e018c21784fb01660254023815b02ba154409940b3885e021c03184fb02ba0c4c2a88ff500f6105c0ae8ca5016609c44ba80331ffd02ce0978fea812b0d7c1bd4087810e025404384fb09422214788409580ee24d2047c6a5125226040a489cc810f021c04a80f3082e0d5c04790b7013b0eac1494095812a023e27d842f011d02562178e91012a02cc139841d04be09740ba809c8167021c4d440ad8b862aea04ac42f09f6107404a854104be) (ReplayFast.packedGroup 6 0x174435586071c5a17247ba802d1d06173400380db01be003c00680d301a2152c35c8f4717421a9c1b0815301ba040c0d882071e9617741c284391c6e05a404340dd820e38dc32780491dfa18ac4fe8385087204ac0c98e25010f021c06e86e509b612ca06ec52b0aae136c258408789ae11ec794855b0d85001e08380b11956173c3028117000e01b4001800b0b96175c821842522a238b433085c90c9e3dd40168e83053a1734024854d0d1219e404e810301ba021c0d981e513fa18f421c8284810f1534146862b028a021a06ec425035a383c64081d903d2035e827824319cd021e043800f01ae0ba2043c06b010e037204ec06b0a9a1a2433c809d1bea02c401681b5040e05e41188c8101ae08941b1808785b216da036c06b0006041c0588cab0b9e181408b85cb0bae410c21291511c5a17247ba802d1d06012404381b5040e32040bc806d0d720b74321867906c60b640cd80db0b760894118419b81ae1e4a0bcc0dd01be03442a68fdd0139021e043800681230f8469a4087805a041c7418cab0b9638b42eb904322a202c42e78605022e109400181030a42041c0588cab0b9e18142e585d720860d7474f85c90b9a021c0488385070205e45818d4b2006414a0bcc17920060f846a1409180d6012415b89fd04863352043c06b1eea06b46f88cab0b96175c821835d0b9e181474f810701621724024809103d20adc640838502f235140438d4a82f3414c1f08afe81233dd40d68090829b090c67040919be2090c568905280fb090c66f40038016041c0588cab0b9e181474f85c90c9e00b4741829d1eea06b40488efd000605342908b0502f204d403e417980d60adc1c283e11601053629085710ada2b8c095c1e50509000e2b785710c3606b458581ef15e206cc0f28acf0336000c0958ade8123391c0058f75035a02440da81b1029a05e40db8f27025e2a7c6f78b26836f0904573417984822b020a6cb1b157a3c9c57240918016041c0588cab0b9e181408b85cb0bae410c2129151005a3a0c0a680910a422c6a0a6c107016232ac7ba802d1d060a8432b86270016172c2eb91510b921a2c71b829d029a15b471281b91d16026c21f414d80fa05341208afa829b06b483f407d95a6148456f400b80d6041c0588cab0b9e181408b85cb0bae410c21291511c5a1724345802d1d061734024838900162d1c0f681030ada10fa003c107016232ac2e78605022e3dd40168e83000e01f2081c2a10cb6127403680de81232bdc1564007835a32ac2e585d722a2410c212820701222bdc5798dc503d2079400381351a2502460ec829d035a413a03ec06b020e02c465585cf0c0a172c2eb904306ba3a7c2e4802d1eea01242ee8c8107120e14723807d1aca35ac6b88087859a0e5a03ec3e11ac60d740d6807d07c22c446b48c5f0a42400c5b781fb034501ce092811280e32e145d784ab177101be12780e5023e040c0bc406d8a963b52035c72f00de01ac0368125010e0242037c06b00da04940378f530d661b3c34d81a70aca3fbc1f382d5207201c46d1877b07e61c02038c07300e20634847406f80da01ac0db81f70ea21dfc092806f0aca0534366406f80da0fac03741b780da053436681a71b461e320a6c64700c606da037c03b0eed01ae39781bd00da049403586b30d9e069c12e85650f0e155c39582a507ce01b464191050ed20fbc3bd406b80da05340de82270e5615bc2a3806f00e601c403582a50f0e1dac0d384ef0d9a139c323847104b21d7c1148f8b04be1dc2152c47d135a213c152806d024a01cc0388e350f3634ba152c47d11dd01ae03681bd044e1cac0358787054a1b340d342a5829a01bc038864704b2018c3af406b80d61aea113c07300e2428439a41bd85a6089c39581bd0d9a1ac4323807300e21e0c15d8479052a12142744227a13a06f43668647057601ac65441bd80da049412e85650aae1cac6d183e70aba428c0de80a921a90536152806d024a053411387150122069c15f878c829b089c38a806d034e0a940a6875d057f2f0c16242a580da089c0d38125057e1c543c38bc3059d05360a0814d029e01b411381a70e2a1d1c152873685a703f402542bf844e01b407e82bf0e7a1e3c22b804b0e8d0afe16980fd044e01b42ae82e514e21cac88382bf0f3e3792172c715076201ac4e042d381fa089c036806b05a61cac65482e505ce1da46da878085cf069c03642e580da069c3a342d38aba155c53885630f1e248440742cf8ac2155c39542c589ca1caa15fc06d034e089e38a86cd044e1ac43948f530e5d0aee3ac90810ebd0a2663c8194844f089c03685b301fa09cc0df828780c600ba0dfcf69144206fc79242738aa20a1c27c827308d23ed2113c7110d9a191c11341b7909242043b04091a0663d747a9406d812201b4038870905761c7c38582890e0605240db86291bea0b3c11b428985121c54048870904121c0a15dc9f10e61089e840870a81231c2c15d82bf0e621cd43888da30b4609d439282c5148211141138090858b0a2438a82bf0e6a368c39287310b461c7c1e186f685771c2c15d82c50e3e0b3e06c86f6858b0afc16287350e160aec06a90810c9237d43238da30e4a1cc42d18f5507ce1bdc22d82271e9a1ca48108702859310ac2d642bf857e01bc03980710e221cbc16484fd0c961abc7a990a10e52)) (q (ReplayFast.packedGroup 6 0x1ac15b406980d601a206bc06b0545034e035816c81a301ac0e040cb80d63e3a009c06b0025026e03585e6813301ac33a409780d6392a04ac1a71bca09fc3ef409380761042048c799023e394c5af408b82ea277a043c6fd02ed01f64b282df082501b62d1854f04e1016e1f88234807b05740ca402d84ea2f844e88229052a27147d08fa2804309ec0b38fa2803f0364119400f801e06cc0da8ae0801f2adc0d88ab880173e042a98bd0800b002c02d8521005a0e141c0806d07c206b403e801f000a022c37d8385070201b41f0807d035a007c002808b20a60e141c0806d07c206b400f800517d6013c0bf8885012e00840078d151a8e00f469f4021981a2fc4602802b06763aea007c385070201b416883e1009e06b400f8005011605fc03d81b5036232bc5e88133186a0084001800f1c32021a007c385086e0e0403683e100fa2c4c120846b2296021c0728385009e05fc44281ad000a026404d810104a2003c5fb80031875003e027800f050219442e6813919563c14622408b95162bac0d88afe803f07ec6e081a5002e007c04a839680fb06b469a807d1e4e00143f88cbe80fb34d40d68d1d16de06bc0498cbe80db3b341f08d4300da01f41f08d43166206b40458d27036206bc6048cc700ea00fc702408b87c2350c5988df103f6450c0d18c9518ca366c0c580e51d02312a03ec3e1166206b403e8b31035a06c40d78c09198e01d4728907517a23bca036c3e1166206b4036807d9a4e37c4829406d80322cc40d681b1035e30246638e51031e3af2016c04f070206b40168d6b1a9601b403e8c1100ea03040488ea118a236040658c9b228634b40d7808b1999032e1c080970132026c74080eb1956319c2e485cf0c9e1814080811904a210e41414091835a01f471f8c1080fb06b40da81b1199a3c9c696406d84862eca016c02d16062c5429f81ad000a2a340da80dd1e4e2b1a016c385070201f401680d121d900b6876836d035a001425a802d194a2f8a02dc389070a10dc1c0806d00b606b400288850122034c16683e11b2234cc60a81b11a9e35c4065833b1b5d034e04881ad086e0e241c2838100da001402d8c0f1a5606c40d98d4907120e146b48ccb110a36342918da70676032c862815e8197148c1be836b06b60ad41d38007101d024621b8389070a0e04036805b06fa06b40698d690122032c1ad40d3835a43b4065c06311fd0246168905280db02446d4405b96820f8459c402d83f64522005c02d00160a741c083850712026c0d6806d1b5a35c46d082cd00b6034c62b80cb0126305400180df193d032e14e82cd1ebe034c62b81ad053a090c66884a31a16049c0b58e370b9232ac64f80cb047a048c4ba90351b5e04942e140d380f62d040d6914517a2034c60a405b871201b41c08dad053a06b402d9145182a39c4069ccd1036a06cc6a781ef1a65016e0368389070236b414e81ad18ae016c0498c150006327c04ec0cb075a048a02dc38900da025c19483851b420d046c8802b00b617443558daf19a2122c09284da80db0e1421b806d01230f8407b406d870a0e240d683e100da0014607406d87120e141f08b39053a390c64c807b035a000c627806d1c2e2f42036c1ad199606d40d98d4903de34aa016c52107020e1421b806d013a3b3404881ad005a03cc6e0402d805a0f845b7402d80f60a7472180c11d420f840168c84813b06b46b28d6b013a345c6608093807e024a036c52100160e041be806d01a6352c06b8d2d00f207ec05580cb19360a7c1208d8081af2cec14e81ad036206bc6088ccd00ea030483a8ea106ee360414f8c9b03963aaa069c1ad000a035c1c2838100fa034c5fc400381d6000a069cd4d110a350419d8db90ba21aac09280d321d9035e1c2838100fa06b406d8005110a43b46098c07024a035a06fc0cb0235036e0d68385070201f404e81b101b503760d88aed20a5036e698888521da049469280d786763c142e886ab01a7136425180d1874e3d7a04ec2cd072e018c6e0407d835a365c6a2807d181606d40d88cc91e4e34a203ec1ad000901b6290800b053a0e041c28e4300da0f8403e8086807b0cec01e4087835a37c463e8c9518fe06c4801836f17ad01f61f081ad1be2021c801836906de09040168d151a7e2fdc03e803d0676351a043cd43048200b2036c06d07c20a7472183851556414a016c29f005a35ea036c3e104820e041c2806d1a860a7c6bd406d84820e140168aff20a500b614f800f835a003c0028c02801f06b40da81b1198a3c9c691400d8946049426c400b853a0e140d68209001614840068d371a9a060c0a6400d809e0f8469a8aff0df605fa005c3850712001c6a783e11a91001e1c2838906fa439c00381831d2e342c1f08d04800f36bc1f08da6800702c401681071eea32ac2e585cf0bae38b4302904322a2045c2128003000e002c1c082dd02f206cc006400b80d6001c194806d0006002c08380b11956173c3028117089e172c2eb9043084a0d748a88e2d1eea00b4741829d0b9206b45a381d9040e040c15b80d71a7636ac1c68d75066a35a2006c0031956172c2eb9151020e02c42e78605022e410c2128f75005a3a0c0038e2d0b92193c024809b08720e0416e8e4701be42bc04e82850205001e03580030016041c0588cab0b9e181408b85cb0bae410c2128e9f22a2) (ReplayFast.packedGroup 6 0x13b4279888b1092206c810806310b501861698da3112622744228ffd0da9016601486cd031a014e2a3869900a315cc2b7806b109100fe100878e807b14f407440239efa0ae200ec5a9051609b200cc85b09e2208a005c84909e22082003c125031a178c68d8e6880032dd42d7801d001616ac07e84f90146439c6fb813108161db400c89750dda016479a8dab060a078c2d584f9003a37dc205801905a6002c0518f6102621db4873824312ea1bb402c8f3501fa36ac49a803f080e3e041ae8eeb012a0764120802307ce03242ae8489007a1e640328c7700a6018400380010092014404c406192d201c2029c107021a03dc647400180a2175435480010176328a000c0eb0102000201ec5ab09f200746fb840b00320b4c00580a31ec204c43b690e7048625d437680591e6a03f46d58935007e101c7c0830506ba3bac04a81d904820f9c0648a27022a0414030804900a601fc63b84cb000e294401e813d013212ac2ea9043189901fe07e912080c3045489084cb00e1016600e84f90262065a005c5ab1bee16ac2b3800b085e021a005c4f9003a00642d58ef905a6149c1c8850501fa15447b085af010e0d741d5808b0142029404884a1093211c46f0851900163cd437d812303b2018401f837b03ea3e5407c80b30e4605fc5a68b5500fe01340589043020a175404c8385170601645218ca10fa502ce0c6878f101e289c08a88bd0d6a02cc088884310ae096c48f40b391a2238447980d9098102460508551060a3cd4829408b803a13e40988974810f007427c80871fce26b42038e14810f0b4c27c85ab0a4e0e4407e8d070a31006600c8e1722061bac3b2405997062dac5aa80eb176d007628080250022040400e404b81fa1574025804101fa00942a3803b0085010661f80250076212c42e802513c203f40c680470a02010402588b8808706344f18029005e1b340a0863b0d3206ec72d885b09de214a020c86f006b09f407f8244803b106c862841e802300444ba803b0a02009407f90f5003a128437390d1006a0dcc3b2401d85a603fc008802521ea011c280815916ea010400e8075010e0a6c7d1404180b2004607f82d30a02150c0629123008e004403b801d00f600ec788830b1eae0b0a008c0470082093c008804701fa093c01d809300de1f746f640418a02150c062912301fa16ac70685670ad242e4246823b12ce06a410d8ce2804b08a4012827501fa011c87a82d30dc614040e38559071e3ba473b86dd1dfe3d6c12785c700861db4638878f101e24841ef87e8804b15446d982290a8a11fc0ab90f504ea154428082291b66151423e855908fe11c407e803b031a0b4c02381ad006a128416a81170436084c04581030046010418280450b2a02fc0c8854b02320f9486581231cee0f9c7b082410122046c5af80b3024e0e44248802501ea04444c8402581fa1e6401287b30fc6200c3ff84ef08b1049e08288431db203d606c8d0d0f861a142f980f503060624612411b81fa203c3c781270256148408d412b9086247c48384ef04cd049e1fd880882371a0433e86af0d263cdc47888f511da23cc63b859109de138a048c03501fa046c04889090f460e440128ba482371e3c5b08201183d046601a86ec822f140425081d700823cd2012c4cb004a03da06dc507006d023647c913f002e023404240479f72171c139910921ea08642d9827701fa036c02381cc81b7140413b821903a616cc07e855114b204fa03fcef916c501ae09280da804b14848278dab18ee04f403881ad06fa04340248025015e01fc2ea809900d607b468840f7894e0aba05fc0bf0dde08a416980fd031a03dc13d8c9d0322225c44188411136225428384ef099903de44b889b1f1a225205fc0bf032203dc13a8501022e00bc477847105a62264164818d112e291c4f486b10d32138c2a689b50a0e26ea08bc2291b66016205fc2291b66016413a850103aa02fc02084a0820736cc79a88ee81ef03dc0ac89ac81ef08a46d9855120e5037e6ea853b158902a64aa85a50156145429381f30b3902568278526811711b439384a0807b33fc71e8b84805b018c01e4029811600b404a802881170eb4014402d9b4600a6092856504ba155c014802d1786012c44f83f9152609742ab852f024a15942ae88010ffe1fec01d8bf50f8100b609285651cc200b410e879907f2283a016c02d024a159412e85571cc2022c06f4029805209742ab81250aca398405480df94a60fe440140a9824a15941f38029005a02a4016803b024a159412e85571cc2037c1fa80f70116260c0fb8a5a81ef21e40fb895681bf293c0fb897881170c840458fcb0f5100b609285651cc2270a014c1250aca09742ab8299009600a406f889107de157c016877d0f51037e0258299024a159412e85571cc20fac1fa8bcf005a1dd43d4402d8a1e38441248ece8053012c092856507ce00ec06f802907ea00b42af40298076012c12e81250aca0f9c06f80290aae14bc42180f712e2292c708827b0cb2247207bc5a503ee25cc708829504f20a22014c04b024a15941f38e61005200ec06f80f713da079c4a340f787ea110c016cedf032900a602581250aca09742ab8e610aba23940fb8691005a03fc2de89c513ae00a44f740f38752083206fc5530266402c6fe83d681bb43f453f40db838a14a429a8e2280d7)))) (q (q (ReplayFast.packedGroup 6 0x9c2c185510b0a154c2c0830906e60b1c1ae82db1c8a3df4011805f062202445468a9b0106000c0ec851b155901a6015800500ba01340138b03067a2c22015c0050aa2153c2a9802b0d820c2202fc18b030a2b2a015c00500560132024c54f0aa61042015c3e1009e0172006c00500ba01342a8854f0aa6003459e83e10822028459a400d800a0174026833d16850016034804d004e00341a48005160e2cb45a180b71e0a062c2e88637004e2c1c1208b2303be1b441078aaf053a390a002c02706920d141f383ad07620ca4120800515fa2bfc57c82c1070a0c5c335802b016a0474551402b8092090c0564005809202dc002838500562cbc5928edd021a077c035402b870a062c0158b1d1dba3a8c782402b870a02dc08681df01a5001605b804916522cdc58f8f05021a077c2e6820b000a025a006c3e5004e0d041d683b100d20134120800d160e2cb45a18b23016e062c0ef8f050ba218dc10786d1053a048c557400d809a0ec41d680270b0215e4293805f0b3e003408e8aa6801b01341d883ad004e16042bc852700be0ca4086809b005600345818b3f016e062c0ef911d000a0342006c3ad0762003408e8ab0801b013401580270b0215e429383a7075a0ec419486f9001a2a8c8a18abf01322b84568866f0146029475d400d8056043405b818b03be3c1406885d10d5600342a8854f0aa61e7c10184391446136a04dc341004e3adc57e8aa90df2450c55f812315d22b5c14e86c480bf0d041948027016a026c75b8afd16561be40c580f11d42017c58e91250ba1026e01387f516062cfc0c586f91e0a3a842e89125164101a602680270af2160457a8b1701362a9404e83b100d22c541f28341161e149c58c81e10df2062c2e88ea10c6e1b4458640698762009c57a80490af216041a2852716322c4437c818b070a3a840348b0c813b01342a8855300ba027405883a906122c3c19783e1162102c62a781aa813b026c2c185790a9e11bc0d5409b809a026c7218b15013a0174199833d008a2c4204dc09b075a009c70c8e948137009c74a85510a9e154c02e81ab075211ac184809b1629028619783a906122cb204dc339161d013653d802714de15e42a785530b0202bc53c83e114ee01341c280b108220ca41d883a30692149c53e8a750df23b74750865314e6077c086809b0172299c7218f3102e607fc09280a114d502c62a88553075a0ea402e830900fb01f453e40af804e29bc2c2854f0aa616041088a6501ce3e0453181d714d206d430e81c9075a0172056c027021a032c04b81df15a1024e01385510b0a16040968092801f009c0078a87150606bc542409180ba154c13187ee808b160c2c285790b0201740458091008a084415e40a5804e02dc0578a868147009c0c1818114dd028625488b08133009c2a78a9501de04943d34093848e0572048c5510aa60d04724404f809e01f409b408b867a0ce4597408196560cec59f407d80fa411c53b407d865a0cd453a406b8ca6026a013c06b0a82020403e824b0566009c2c1853f0af2153c2a98fdf097a0c941f083e308de03ec6f9407d80d60aa403e4081848601f658c8125021e15442a7815d015901ae2a0854f00d607cc0f88fa280d7043c82740658aa2154c22e81f70f75009e2a88553021e009c03c80750df23ebc0358acb15de2a3c03081b301421d4c3ab874f0a0e2d12013c0271df2009c03285410a9e0d0c1f2838f1dc237cc7d140718b862a42013c065004e153c087824f019a15047bf824a804f153c2a8810f02ba08542a980270f4e170c5348abb1f322a840758994804f043c2a8815d024a2b2c087855300e2009c11788d6804f04940878551004e0fcc106854f0aa62cfc1d483a7082101c60878551024a057403281550aa2043c1068741200e37ca035c10f0aa2153c37c8faf0f0a2b2a032cf9f00d60494032406b821e15442a785c304862aea032c2431631017602e903500c9017602e89f100c901760328081049a0174000887902ba052c038405d80ca02043cc880f049a0634035854f1da200042d5887901fe163402e811f01ca1f64729842f16a6308c1848d590312308436f807c81033d8403240718f32047c07287d91ca6306a035c83d0b12161c032806b00e2161c03285891fda21ca038c08b0102052c244815d0a9a13ac76885c11bea08c429c82211b0e01c4291809080e30b8c0408071101e12241ae85870af60194165894d04122192048c35d00ca024465b83611e162f7a048c54f0c65022e244835d0af60194469810b13e502062c480650b0e2362038c5af00c901ae706887880cb21fc032806b0386151c76880290d9a27dc34c406b907a21fc038806b10f101c607e80658102063401d807110f202040c6887f00521b3431d883d11a6209c7a680d500ca08da040c87f0102151c76880290d9a1a6443e84f1104d020643f807110f2151c768802500521b3431d869910fa13bc040802f13b2316c4cb4081808e0204043c0932209020641e887f00c200a4366863b1102214472d8141135a218406d887a80e321fc2a38ed100521b3c03889f70b8101c6038887e80ff155401486cb1b6e1b3431d81251cb6382c6fd803701ae051c3114071907a01ae3f6880e80cb052440740619b4601840c680650ade01441df884880cb368c03080290d9a18ec0c685470d32) (q (ReplayFast.packedGroup 6 0x8c019800d024a0114016802f02823f0402c804f22020a9c0bd404f8052014c366402d804600a43668547005a1a6403189e2805b00cc016818c808b00a4366855d0a8e009402589e30d32063401fcedf010d00ce07e800c805b0034882842d00c60aaa006c00d005a008c4568125006600345b8819500c62164422905b216100ce0928023001a00cc0948023006600fc0068cba807f04940c6800d025100ce016800d105e13c4454402d804600b400688ac805b00b400688a8805b03fc27e8065001a2274092800d005a3cf4019806310b100ce73086cd0c7600344228e5d00763ff2016c00d024a39843658db7005a21645de800d0fc208ac3648868805b04940068bbd00c61912011c06100760184495842d098a0654169802d00e5004e01182d3103e008c00980250065004e01980630026113c4fc8807102213dc0928bbc8067003440b8809006600a4366863b1016001672d8141000900ce0198809101601142aa803f1fa50116030881e8067004c1fc878e8027004c011c00d102d0016002802e802703f440a400d808a004c09280290d9a1a7c01181412066003450f8125073600a4366800d0a8e13cc3e480808027004c011c00d0329004e0a0800d024a00a4366801305c61a7c8198109205e03643f240138d3e40cc3e58848801b018c006803b0026015c01486cd0d3e0e9c02e90c110a9004e02b80290d9a013c2ba800d00460494512869f1fde0b541d3805d2182051c0a882d70c8e18ec1ae8e5d01aa2f24030818d0066219438e80131cba033c6aa889a8027063422784290025013e0278057804600a4366863b10b60efc72d404f805232e4366404580760032011c0290da6049400685031092013c0f5804f004604ec030402380ae210c01486cd0d3e042442484ed024a3fbc16a848900c6008c02283e70561015e027800d0a060192027c0ff0019008e41d807d08a620e2006c00d0912008c07981f6804720cc09280290d9a1a7c12b9032801b008c22781f71042008c00680290d9a02242b883d501163b7c02e83f5010609e421a804f089e07dc09288250e0e20dc6fd807f00ae114a044c0830046113c0fb8822801b008c22781f70106208c011844f03ee018441b8023089e07dc04180290d9a151c0308449031a1a64276882100521b3431d8023089e07dc1118e5b1c52003441240458a8e1a645de898c8047008c044808304f20112044c0290d9a18ec34f8125032a05041cd808b09e6123c24a853905c608c40448a15042e24c2045c125032a05041cd80290d9a18ec34f80830912022c2478539046224bc10b8b711429022e27a911b0631008e2448083004600a2044c2d505be103402e4083891200b2040ca150d3101f63bc884c80ef0cb419a8b7f03022e3a039c279009d00ce28184330065005e00b80890ad501c6000815c80d7161c49f4003800637e2018c003006101a6001863280cf000c769406580060f1202fc0031859013e001867e809b000c516404980062972022c003075d00f600189ea8073000c89a4033800616d2015c0030b19009e001854480471b3431d803c801f0b8402e400d8dae196c366864721b639e42ec8254800b049411691571e99000e01580030b021614002855102ba00e4783812f1b9900160068003069a003c1088b3f001e0014013854f0aa6008c5818ac7030e246446e80d90f4d008e108800f8aa603942c080270b0a003c0eb80050aa2153c038400f917e000a006c0050006009c2a885850a9e154c2c080671c26075c089800d00e10016001800f000a04941a68b3e800b000c35e8004801f003c0018e6f07ce38ac001400f8006001475380c30a0a009c2c28581086e38ec0e7800f1326119c032400f804e16142c08003000a3a9c0618e3b039e154c01180331b9e003a019c0610f8e0fcc4b740238046000c00280331cea2a6a019c003008a0012011c003000a3a9c0618e3b086e00cc011804588ca0d3402440338a0a08444c94023804e16142c081cf0aa601841088b03158e2bb40d787c712de036449e4005824a008c00284370aa6018428286f10aa61e52011c125001a160c2c285790b020af2002c003000a0d34715400d8aa60392002c0050aa601741318003081e153c2a98411167e01cc54d40058006160c2bc8ef908dd000e00680050006160c1d3841d07be0d3a006c00d00ee001400180270af2160429383b120f500362c28541001a14fc01184bd000600ac0198269020100ae01385790b02149a011c0270b0215e429380050762000c0ff802300f23a62011c003000a0ec40ff8505086e009c2c285810126073c01186f91d31008e56585510a9e154c2e180610de2023a006c3e300050016002802b00460ea40064005800a01740228022805700ac0024045867a0112015c5530a9e1f72011c0af000b001453c802300ba01f42a88553000a0134015873b004e29bc534818714f901362a8855306e60c22015c5530aa20c241ae80050e76298c0138a6f0b0a160453481d7010607740ed8a6b026a29b2002c00307c60012011c3dd00050016002800d80ba15442a98309009d0016001854f0aa600145998463082100161d4854f0aa6017419a8411167d000e01583e5005600140268003075201742a8855306120032001c04d000a01740158003001b022c040400380d200ac0068005009a) (ReplayFast.packedGroup 6 0x240a08d791269005e01b8025005200dc0098003004a1bac07f8017004600b413e8051217225d47c68086801b00940308021000e010c002800b09da006400685f1011100ce0188596804310ac024401180320084019801d000601840088037801613c401f40118a9a001c3638dd50dbe1a0c29d8141002226241e34033803a020c019807f0dbd00ce001806080430194003c0070042132410f4021800e43f418389b2800f10b4003815b003200ec84c803f0006007400284f5029e3fc401940079ff20f64002909905aa000c01b84f5003a008400384710032053c24986a31e46008a010c01d0032000c03e8020806f3fe401d803e806701842e04011806e00cc0a4801080831524135403d867e017201cc05500b900c6268805c805f0cec02e402b87d2017200bc159002d009e020808080434144002401d804209fc00e402180e60ea400ec02100b206340058f4d01aa00742ba806316f200a41b3808706a242343598df51cba0062010c05900c6001402c818d0052012c00c8edf00ba13445ff800a803b000c011401b8b563be46fb401585be0172004ce5b0051000e225800309f6161c2d290a51226019a001c2d3001200542d287d101fe1484001805f1e71002600a8299001216940b287d11f563cac28285211d221ea405480c1018e0574018801b0ad2038c11c80688037162c01040158012005414c8038802b0a5c0048da30b4a27443d48e9100ba27ec00d84fd05a601340138d3d0a4e0304063850519ca01ac0c88141003a0054043800b000a130c32a40158282108402e80091b4616946fb90cd07ba067c00a401d809a13f42d28da31a7a0304035814119ca064413a80850a4e1414063842105a60174004801d04c201b401e8015805e3cf400a8845099a229a00ac0150ca9009e2d28e550a42182400e85a08037006c4e88e911b461ea402e8009004e0004304802b005f222c45088a9115e21b40b087a4805700044ae8da300ba00242b7802b114e22242e285bf08ea05ba015c0011b46017403889bd102e27e482d84c31bad009e6d189d10f5201747488009010e002c1698059000a130c0418dd68037368c4e88e910f521694063851519c6166a00ac62500ee05fa004ce11051e169428780450e5a002427e85268013009c00d801502c61be4053809f00f601d403c80450056368c1da80090e9600bc7038e43069209bc3474027808a38440ae80471ec2020c02787a9052e07f40fc8cb5195a002c0108193004d013e023805d1ec2020c002815d0116330a023c23f049d01160228f57040a00ac708827b1b46011c0e8805300ae002c2a6856f09de0a3c6e2804e808b0114023ce111dc21d32022c02b1b4605f2015c4fb1b46169411f802b002603fc71c806e8057384414785a509f6384401581f30a1e0252015c4fb0a1e048200ec03b04ea13f40158045039e0814031801d04f6002c0128081008d01160a0806300160094002804515120032015c063004a020401582050016007413d8047802615bc84c80591b8a00b2015c00b04ca064400e8063004a001402c84b9211e14141a88eff0839007613a804906ea08a47c2401389fa09dc0098fb9043244241d48f39074a0ecc83c40138076007402e8047000a09dc2d984fd011210443ee81a1005601940728b5b00aa004c008805b05c205046238bd906f20c2200ec3a72212023c13b8fb9043213f41d183b105223ed405e808d033a0074756408f876244242898fb9074602aa045c4d10095001600288aa80df00140374041800a0102044c0050f4d021e00288b0810700142e14081800a147a03fc005130901f600289e480e7001452b4065800a044a030c00514c101660028dd880af00143b74053800a1d6a028c0050e65013e00287628097001440e4045800a2232021c005114500fe0028834806f00144dc4033800a25b2017c0050ea900b6002886e8053001442e4027800a23a2011c0051171008600288cc803300144254013800a2372008c0051231003600288988017001445a40078452009a002c007000a00340058f69050e43f40238e848017001c00680e1000e10b4006800b055608b2005c0071f96003470b80dc800f001400680290d9a18ec019818d0046004c00580190292014411b8047031a00441d3805d04c6001a00cc00b001a001402380290d9636dc36986a70d9a18ec019818d004604942ae8011074e20cc2b780630032396c0a089ad106e20c42aa84790b26141c2568437062a432a00cc54700321a62008c5b3008e00a4366863b0a8e00bc0a081bf1cb6278c296869880170014006804700521b34019818d0046151c7f9800b0d3100160118045000a213441c800d005a00a436b865b000a002c00888490d9a191c41d80371cf2141426e82051dfe274c12c400580460034019802d008a0014009855d008600fc011800d006600b402280050026010c010871302e1008601180290d9a18ec72e87950066008c006802d008a001401486cd0c76396c0a082f700ba098c009804312d6150c4d68143035a1b4c35381250aba012c436886b21560084257404b80521b3431d8e5d17763b0c01b8dfb221e17ec0cc404380521b3431d8019217e396c4198141135a209441b80db1061001601486cd0c76151c025852d127200140214045805a00340128063128213c427b888a805b))) (q (q (ReplayFast.packedGroup 3 0xf9c01340118022202201dc3c90cfa0a4a008c011001a005c003818d006221245e0800f108100de018800f00723fbc339803c802700c4009403581be14cc29a8fc4805b001c3ce401b802e3862002c01b0009002e0058a5e80533fb400240279c0e0012012c00b10cd008e00588648043002c406401f801621a200ec00b0f2d0066005886c802f40d4002400180020012009c00f04a500460028001108900367ab8004801716bc002400981b2007c0764005800a004c0084005805a0044001800d00fa006427e801d000a00a401a8022800b00dc0138009000a13b40054009801600dc07f8019004a13ac00b86ef0c76) (ReplayFast.packedGroup 2 0x6c00c8011112600f47fe87a101ca002c0048c23005e00ea001c017000e000c008818d003a225c52384ed0066204a00ec0110026206c003800f031a009c1f380110ade13b40208035029e10bc01480ff0bc5004e003818d0062004c2208e668033003400b8025003e001c011802b0032007401b8020807b)) (q (ReplayFast.packedGroup 1 0xc401c80051755002e00380e50022002c00b80130f1d002e003800f002203646248031121614241334009800e0022001c0070006002600b889d031a) (ReplayFast.packedGroup 0 0x3400080070012000c18480070016220c0168813002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24672 : (runProg 6 (evenMask 217) (s24672,get4 s24672 0) p24672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h75 h78 h84 h90 h91 h104 h107 h109 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24672 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4896 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1175 71),Z5667,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2267 u43 43),(R (R Z6999 u28 28) u116 116),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3470⟩,⟨⟨(R Z269 u14 14),(R (R Z5001 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1574 u27 27),Z6042,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2542 121),(R Z7442 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3712⟩,⟨⟨(R (R (R Z646 u73 73) u78 78) u79 79),(R (R Z5134 u84 84) u117 117),(R (R (R Z646 u73 73) u78 78) u79 79),(R (R (R Z646 u73 73) u78 78) u79 79)⟩,⟨Z1755,Z6507,Z1755,Z1755⟩,⟨(R u126 Z2816 126),Z7615,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4047 u76 76)⟩,⟨⟨Z977,Z5302,Z977,Z977⟩,⟨(R u7 Z1992 7),Z6811,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3204 126),Z7783,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4671⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R Z4921 u14 14) u78 78) u90 90),(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1235,(R Z5734 u117 117),Z1235,Z1235⟩,⟨Z2348,Z7074,Z2348,Z2348⟩,Z3522⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5038 u14 14) u78 78) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6294,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u116 116),(R Z7486 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3778⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R Z5176 u84 84),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R u107 Z1799 107),Z6586,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R (R Z7650 u28 28) u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R (R Z4084 u14 14) u78 78)⟩,⟨⟨Z1060,(R (R Z5359 u90 90) u117 117),Z1060,Z1060⟩,⟨(R u104 Z2061 104),Z6849,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z3261 u125 125),Z7829,(R Z3261 u125 125),(R Z3261 u125 125)⟩,(R (R (R Z4745 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 (R u75 Z1373 75) 91),(R Z5779 u117 117),(R u91 (R u75 Z1373 75) 91),(R u91 (R u75 Z1373 75) 91)⟩,⟨(R u109 (R u107 Z2428 107) 109),(R Z7133 u28 28),(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,Z3569⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5061 u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u1 Z1663 1),Z6367,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,(R Z7527 u28 28),Z2668,Z2668⟩,Z3830⟩,⟨⟨Z864,(R Z5231 u117 117),Z864,Z864⟩,⟨(R u104 Z1845 104),Z6698,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2953 121),Z7708,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4168 u84 84)⟩,⟨⟨Z1104,(R (R Z5399 u90 90) u117 117),Z1104,Z1104⟩,⟨Z2157,Z6889,Z2157,Z2157⟩,Z3327,(R Z4779 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4979 u14 14) u78 78),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1484,(R Z5871 u117 117),Z1484,Z1484⟩,⟨(R u104 Z2482 104),(R Z7358 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3633⟩,⟨⟨(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90),(R Z5102 u84 84),(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90),(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90)⟩,⟨Z1726,Z6450,Z1726,Z1726⟩,⟨Z2740,Z7584,Z2740,Z2740⟩,Z3875⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5264 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,Z6780,Z1931,Z1931⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7747 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4407 u117 117)⟩,⟨⟨(R u7 Z1139 7),(R Z5582 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 (R u75 Z2224 75) 107),Z6953,(R u107 (R u75 Z2224 75) 107),(R u107 (R u75 Z2224 75) 107)⟩,Z3385,(R Z4849 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1193,Z5687,Z1193,Z1193⟩,⟨(R u107 Z2274 107),Z7016,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3491⟩,⟨⟨Z292,(R (R Z5007 u14 14) u78 78),Z292,Z292⟩,⟨Z1581,(R Z6062 u28 28),Z1581,Z1581⟩,⟨Z2560,(R Z7450 u28 28),Z2560,Z2560⟩,Z3749⟩,⟨⟨(R u7 Z719 7),(R Z5142 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1759,(R Z6526 u116 116),Z1759,Z1759⟩,⟨Z2839,(R Z7628 u116 116),Z2839,Z2839⟩,(R (R Z4055 u14 14) u78 78)⟩,⟨⟨Z986,(R Z5333 u90 90),Z986,Z986⟩,⟨(R u7 Z1997 7),(R Z6819 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3208 126),Z7799,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4926 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5741,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2370 u14 14) u45 45),Z7091,(R (R Z2370 u14 14) u45 45),(R (R Z2370 u14 14) u45 45)⟩,Z3530⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5043 u14 14) u78 78) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1637,Z6318,Z1637,Z1637⟩,⟨Z2623,(R Z7499 u116 116),Z2623,Z2623⟩,Z3793⟩,⟨⟨(R u1 Z817 1),(R Z5182 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z6602,Z1818,Z1818⟩,⟨(R u57 Z2938 57),Z7669,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4099 u14 14) u78 78)⟩,⟨⟨(R Z1074 u117 117),(R Z5367 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6859,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u126 Z3294 126),Z7837,(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R (R (R Z4750 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 (R u75 Z1384 75) 91),Z5788,(R u91 (R u75 Z1384 75) 91),(R u91 (R u75 Z1384 75) 91)⟩,⟨(R u109 (R u107 Z2438 107) 109),(R Z7150 u116 116),(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,Z3593⟩,⟨⟨(R u71 Z368 71),(R Z5067 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1692 65),Z6390,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2675,Z7548,Z2675,Z2675⟩,Z3854⟩,⟨⟨Z875,Z5245,Z875,Z875⟩,⟨(R u104 Z1855 104),Z6717,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7717,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4211⟩,⟨⟨Z1118,(R (R Z5404 u90 90) u117 117),Z1118,Z1118⟩,⟨Z2162,Z6893,Z2162,Z2162⟩,Z3351,(R (R Z4787 u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4985 u14 14) u78 78),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R Z1495 u125 125),Z5974,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u104 Z2495 104),(R Z7393 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3644⟩,⟨⟨(R (R (R Z491 u73 73) u78 78) u90 90),(R Z5113 u84 84),(R (R (R Z491 u73 73) u78 78) u90 90),(R (R (R Z491 u73 73) u78 78) u90 90)⟩,⟨Z1736,Z6462,Z1736,Z1736⟩,⟨Z2745,(R Z7588 u28 28),Z2745,Z2745⟩,Z3879⟩,⟨⟨(R Z938 u27 27),Z5271,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u104 Z1951 104),Z6786,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z3119 u116 116) u123 123),(R Z7753 u28 28),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩,Z4511⟩,⟨⟨(R u7 Z1146 7),Z5602,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2253,(R Z6961 u28 28),Z2253,Z2253⟩,Z3413,(R Z4862 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1210,Z5693,Z1210,Z1210⟩,⟨(R Z2294 u76 76),Z7023,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3505⟩,⟨⟨(R Z297 u78 78),(R (R Z5014 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1588,Z6114,Z1588,Z1588⟩,⟨Z2584,Z7461,Z2584,Z2584⟩,Z3756⟩,⟨⟨Z777,(R Z5150 u84 84),Z777,Z777⟩,⟨Z1763,(R Z6542 u28 28),Z1763,Z1763⟩,⟨(R u120 Z2857 120),(R Z7632 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z4067 u14 14) u78 78)⟩,⟨⟨Z1023,(R Z5347 u90 90),Z1023,Z1023⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6832,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3231,Z7814,Z3231,Z3231⟩,(R (R (R Z4734 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4932 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5749 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2386 126),Z7098,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3545⟩,⟨⟨(R u7 Z336 7),(R (R Z5049 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1646,(R Z6342 u116 116),Z1646,Z1646⟩,⟨Z2636,Z7508,Z2636,Z2636⟩,Z3803⟩,⟨⟨(R u65 Z845 65),(R Z5198 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1826,Z6630,Z1826,Z1826⟩,⟨(R u57 Z2942 57),(R Z7683 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4115 u14 14) u78 78)⟩,⟨⟨Z1079,(R Z5375 u90 90),Z1079,Z1079⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6868,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7852 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,(R (R Z4758 u76 76) u84 84)⟩⟩,⟨⟨⟨Z158,(R (R Z4967 u14 14) u78 78),Z158,Z158⟩,⟨Z1447,Z5845,Z1447,Z1447⟩,⟨Z2455,Z7159,Z2455,Z2455⟩,Z3609⟩,⟨⟨(R u1 Z395 1),(R (R Z5075 u84 84) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u65 Z1704 65),Z6406,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2682,Z7563,Z2682,Z2682⟩,Z3861⟩,⟨⟨Z884,Z5253,Z884,Z884⟩,⟨Z1871,(R Z6729 u116 116),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7730 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4239 u117 117)⟩,⟨⟨Z1125,(R Z5410 u90 90),Z1125,Z1125⟩,⟨Z2180,Z6898,Z2180,Z2180⟩,Z3357,(R (R Z4797 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4990 u14 14) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1499 u125 125),(R Z5990 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2507,Z7412,Z2507,Z2507⟩,Z3651⟩,⟨⟨Z564,(R Z5122 u84 84),Z564,Z564⟩,⟨Z1744,Z6491,Z1744,Z1744⟩,⟨(R u62 Z2781 62),(R Z7593 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3883⟩,⟨⟨(R u91 Z954 91),Z5292,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u104 Z1962 104),Z6795,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7765 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4567⟩,⟨⟨(R u71 Z1161 71),Z5638,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2257,Z6975,Z2257,Z2257⟩,Z3437,(R Z4867 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u120 Z1223 120),Z5700,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),(R Z7066 u116 116),(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,Z3515⟩,⟨⟨(R u7 Z315 7),(R (R Z5019 u14 14) u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1597 91),Z6139,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2607 u116 116),Z7473,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3763⟩,⟨⟨Z783,(R Z5155 u84 84),Z783,Z783⟩,⟨Z1788,(R (R Z6562 u28 28) u116 116),Z1788,Z1788⟩,⟨(R Z2877 u117 117),(R Z7641 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R Z4079 u14 14) u78 78)⟩,⟨⟨Z1046,(R Z5353 u90 90),Z1046,Z1046⟩,⟨(R u71 Z2021 71),(R Z6841 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3257,Z7820,Z3257,Z3257⟩,(R (R (R Z4739 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1368 91),Z5774,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2409,(R Z7116 u116 116),Z2409,Z2409⟩,Z3563⟩,⟨⟨(R u7 Z342 7),(R (R Z5056 u14 14) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1655,Z6358,Z1655,Z1655⟩,⟨(R (R Z2660 u116 116) u123 123),Z7518,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3809⟩,⟨⟨(R u65 Z853 65),(R (R Z5204 u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,Z6650,Z1833,Z1833⟩,⟨(R u57 Z2946 57),(R (R Z7695 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4124 u84 84)⟩,⟨⟨(R Z1098 u30 30),(R Z5380 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2140,(R Z6883 u116 116),Z2140,Z2140⟩,Z3318,(R Z4772 u76 76)⟩⟩,⟨⟨⟨Z163,(R (R Z4973 u14 14) u78 78),Z163,Z163⟩,⟨(R Z1471 u30 30),Z5855,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7172 u116 116),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3616⟩,⟨⟨Z456,(R (R Z5081 u84 84) u90 90),Z456,Z456⟩,⟨Z1717,Z6422,Z1717,Z1717⟩,⟨(R Z2691 u56 56),Z7571,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3866⟩,⟨⟨Z909,Z5258,Z909,Z909⟩,⟨(R u109 Z1902 109),Z6739,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u57 Z3029 57),(R Z7742 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4291 u90 90)⟩,⟨⟨Z1129,Z5521,Z1129,Z1129⟩,⟨(R Z2187 u105 105),(R Z6944 u116 116),(R Z2187 u105 105),(R Z2187 u105 105)⟩,Z3375,(R Z4843 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4996 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1547 u78 78) u90 90),Z6014,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u57 Z2518 57),(R Z7421 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3675⟩,⟨⟨Z599,(R Z5128 u84 84),Z599,Z599⟩,⟨Z1751,Z6498,Z1751,Z1751⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7598,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R (R Z3976 u14 14) u76 76) u78 78)⟩,⟨⟨Z971,Z5297,Z971,Z971⟩,⟨Z1968,Z6807,Z1968,Z1968⟩,⟨(R u126 Z3200 126),(R Z7774 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4584⟩,⟨⟨(R u71 Z1169 71),(R Z5659 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2261,Z6988,Z2261,Z2261⟩,Z3445,(R Z4888 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4897 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1177,(R Z5668 u117 117),Z1177,Z1177⟩,⟨(R u107 Z2269 107),Z7002,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3471⟩,⟨⟨Z270,(R (R Z5002 u14 14) u78 78),Z270,Z270⟩,⟨Z1577,Z6046,Z1577,Z1577⟩,⟨(R u121 Z2547 121),(R Z7444 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3713⟩,⟨⟨(R u7 Z707 7),(R Z5136 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1756,Z6518,Z1756,Z1756⟩,⟨(R u126 Z2818 126),(R Z7616 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4051 u14 14) u78 78) u84 84)⟩,⟨⟨Z980,Z5306,Z980,Z980⟩,⟨(R u7 Z1993 7),Z6815,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3205 126),(R Z7792 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z4923 u14 14) u78 78),Z35,Z35⟩,⟨(R u57 Z1242 57),Z5736,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2360 62),(R Z7080 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3525⟩,⟨⟨(R u71 Z322 71),(R (R Z5040 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6306,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z7488 u116 116),Z2613,Z2613⟩,Z3780⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z5177 u84 84),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u107 Z1805 107),Z6590,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z7653,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,(R (R Z4093 u14 14) u78 78)⟩,⟨⟨Z1070,(R Z5361 u90 90),Z1070,Z1070⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z6854 u116 116),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u126 Z3291 126),(R Z7830 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R (R (R Z4746 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 (R u75 Z1375 75) 91),Z5781,(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨(R u109 Z2429 109),(R (R Z7135 u28 28) u116 116),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3570⟩,⟨⟨(R u71 Z365 71),(R Z5062 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u1 Z1666 1),Z6370,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2669,(R (R Z7529 u28 28) u116 116),Z2669,Z2669⟩,Z3833⟩,⟨⟨Z866,Z5234,Z866,Z866⟩,⟨Z1848,(R Z6702 u116 116),Z1848,Z1848⟩,⟨(R u121 Z2962 121),Z7712,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4172 u84 84)⟩,⟨⟨Z1105,(R Z5401 u90 90),Z1105,Z1105⟩,⟨Z2159,Z6890,Z2159,Z2159⟩,Z3333,(R (R Z4780 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4980 u14 14) u78 78),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1485,Z5954,Z1485,Z1485⟩,⟨(R u104 Z2485 104),(R (R Z7360 u28 28) u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3635⟩,⟨⟨(R (R (R Z488 u73 73) u76 76) u78 78),(R Z5104 u84 84),(R (R (R Z488 u73 73) u76 76) u78 78),(R (R (R Z488 u73 73) u76 76) u78 78)⟩,⟨Z1729,Z6451,Z1729,Z1729⟩,⟨Z2741,Z7585,Z2741,Z2741⟩,Z3876⟩,⟨⟨(R Z915 u90 90),Z5266,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1945 u40 40),Z6782,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7748 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4464⟩,⟨⟨(R u7 Z1141 7),(R Z5583 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6955,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,Z3386,(R Z4854 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1205 u56 56),Z5688,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2276 107),Z7018,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3498⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5008 u14 14) u78 78) u117 117),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1583,Z6074,Z1583,Z1583⟩,⟨Z2576,(R (R Z7451 u28 28) u116 116),Z2576,Z2576⟩,Z3750⟩,⟨⟨(R u7 Z720 7),(R Z5143 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1760,Z6531,Z1760,Z1760⟩,⟨(R Z2848 u56 56),Z7629,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨Z989,(R (R Z5336 u90 90) u117 117),Z989,Z989⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6829 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z3209 126),(R Z7801 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4927 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5742,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z7093 u116 116),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3531⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z5045 u14 14) u78 78),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1640,Z6322,Z1640,Z1640⟩,⟨Z2632,Z7500,Z2632,Z2632⟩,Z3799⟩,⟨⟨(R u1 Z823 1),(R Z5185 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,Z6614,Z1820,Z1820⟩,⟨(R u57 Z2939 57),Z7672,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4103 u14 14) u78 78)⟩,⟨⟨(R Z1075 u117 117),(R Z5368 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z6861 u116 116),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7838 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,(R (R Z4751 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5838,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u109 (R u107 Z2439 107) 109),Z7152,(R u109 (R u107 Z2439 107) 109),(R u109 (R u107 Z2439 107) 109)⟩,Z3594⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5068 u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u65 Z1695 65),(R Z6394 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2676,Z7551,Z2676,Z2676⟩,Z3858⟩,⟨⟨Z877,Z5247,Z877,Z877⟩,⟨(R u104 Z1857 104),Z6718,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7719,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4212⟩,⟨⟨Z1119,(R Z5406 u90 90),Z1119,Z1119⟩,⟨Z2173,Z6894,Z2173,Z2173⟩,Z3352,(R (R Z4789 u76 76) u90 90)⟩⟩,⟨⟨⟨Z194,(R (R Z4986 u14 14) u78 78),Z194,Z194⟩,⟨(R Z1496 u125 125),Z5978,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u104 Z2498 104),Z7398,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3645⟩,⟨⟨Z557,(R Z5114 u84 84),Z557,Z557⟩,⟨Z1740,Z6466,Z1740,Z1740⟩,⟨Z2772,(R Z7589 u28 28),Z2772,Z2772⟩,Z3880⟩,⟨⟨Z940,(R Z5273 u117 117),Z940,Z940⟩,⟨(R u104 Z1952 104),Z6790,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z3120 u123 123),(R Z7755 u28 28),(R Z3120 u123 123),(R Z3120 u123 123)⟩,Z4531⟩,⟨⟨(R u7 Z1148 7),Z5611,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2254,Z6964,Z2254,Z2254⟩,Z3415,(R Z4863 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u120 Z1212 120),(R Z5694 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u109 Z2325 109),(R Z7032 u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3506⟩,⟨⟨(R Z298 u78 78),(R (R Z5015 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1590 91),Z6115,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2585,(R Z7466 u116 116),Z2585,Z2585⟩,Z3759⟩,⟨⟨Z778,(R Z5151 u84 84),Z778,Z778⟩,⟨Z1764,(R Z6546 u28 28),Z1764,Z1764⟩,⟨(R u120 Z2858 120),(R Z7633 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4068 u14 14) u78 78)⟩,⟨⟨Z1032,(R (R Z5348 u90 90) u117 117),Z1032,Z1032⟩,⟨(R u71 Z2016 71),Z6836,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3232 u64 64),(R Z7815 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4933 u14 14) u78 78) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5768,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2388 126),(R Z7105 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3546⟩,⟨⟨(R u7 Z337 7),(R (R Z5050 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1649,(R Z6343 u116 116),Z1649,Z1649⟩,⟨Z2638,(R Z7510 u116 116),Z2638,Z2638⟩,Z3805⟩,⟨⟨(R u65 Z847 65),(R Z5201 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,Z6638,Z1827,Z1827⟩,⟨(R u57 Z2943 57),Z7684,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4116 u14 14) u78 78)⟩,⟨⟨Z1082,(R Z5376 u90 90),Z1082,Z1082⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6870,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,(R u126 (R u120 Z3305 120) 126),(R (R Z4761 u76 76) u84 84)⟩⟩,⟨⟨⟨Z160,(R (R Z4968 u14 14) u78 78),Z160,Z160⟩,⟨Z1461,Z5846,Z1461,Z1461⟩,⟨Z2458,(R Z7161 u116 116),Z2458,Z2458⟩,Z3611⟩,⟨⟨(R u1 Z396 1),(R (R Z5076 u84 84) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1706 u105 105),Z6407,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2686,(R Z7566 u116 116),Z2686,Z2686⟩,Z3862⟩,⟨⟨Z888,(R Z5254 u117 117),Z888,Z888⟩,⟨(R Z1893 u45 45),Z6733,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7732 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4240 u117 117)⟩,⟨⟨Z1126,(R (R Z5413 u90 90) u117 117),Z1126,Z1126⟩,⟨(R Z2183 u105 105),(R Z6899 u116 116),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3359,(R Z4826 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4991 u14 14) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u126 Z1530 126),Z5994,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2509 57),(R Z7413 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3658⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R (R Z5123 u84 84) u117 117),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨Z1746,(R Z6493 u28 28),Z1746,Z1746⟩,⟨(R u62 Z2789 62),(R Z7594 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3886⟩,⟨⟨(R u91 Z958 91),Z5293,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u104 Z1963 104),(R Z6796 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 Z3181 62),(R (R Z7766 u28 28) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4568⟩,⟨⟨(R u71 Z1163 71),Z5653,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2258,Z6978,Z2258,Z2258⟩,Z3439,(R Z4883 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u120 Z1224 120),(R Z5703 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),Z7068,(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,Z3517⟩,⟨⟨(R u7 Z316 7),(R (R Z5020 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1603 u79 79),Z6154,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R Z2608 u116 116),Z7475,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3765⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),(R Z5156 u84 84),(R (R (R Z805 u76 76) u78 78) u79 79),(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨(R Z1789 u43 43),(R Z6567 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u120 Z2908 120),(R Z7644 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R Z4080 u14 14) u78 78)⟩,⟨⟨Z1049,(R Z5356 u90 90),Z1049,Z1049⟩,⟨(R u71 Z2022 71),(R Z6844 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3258 u123 123) u125 125),(R Z7821 u116 116),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩,(R (R (R Z4740 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1369 91),(R Z5775 u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2423 u43 43) u45 45),Z7121,(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,Z3564⟩,⟨⟨(R u71 Z361 71),(R (R Z5057 u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1656,(R Z6362 u28 28),Z1656,Z1656⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7520 u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3823⟩,⟨⟨(R u65 Z854 65),(R Z5206 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,Z6658,Z1834,Z1834⟩,⟨(R u57 Z2947 57),(R Z7696 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4152 u84 84)⟩,⟨⟨(R Z1101 u30 30),(R Z5381 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2149,Z6886,Z2149,Z2149⟩,Z3319,(R Z4774 u76 76)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4975 u14 14) u78 78) u117 117),Z164,Z164⟩,⟨(R Z1472 u30 30),Z5856,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2477 u64 64),(R Z7297 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3619⟩,⟨⟨(R Z461 u14 14),(R (R Z5083 u84 84) u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1718,(R Z6442 u116 116),Z1718,Z1718⟩,⟨(R Z2692 u56 56),(R Z7578 u28 28),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3868⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5261,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z6744,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z3043 u27 27) u43 43),(R Z7744 u28 28),(R (R Z3043 u27 27) u43 43),(R (R Z3043 u27 27) u43 43)⟩,(R Z4308 u90 90)⟩,⟨⟨(R u7 Z1132 7),Z5532,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2188,Z6946,Z2188,Z2188⟩,Z3376,(R (R Z4845 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4997 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1553,Z6018,Z1553,Z1553⟩,⟨Z2530,Z7422,Z2530,Z2530⟩,Z3677⟩,⟨⟨(R Z620 u14 14),(R Z5131 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1752,Z6499,Z1752,Z1752⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7601,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R Z4004 u76 76)⟩,⟨⟨Z973,Z5298,Z973,Z973⟩,⟨Z1975,(R Z6808 u28 28),Z1975,Z1975⟩,⟨(R u126 Z3201 126),Z7776,(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4587⟩,⟨⟨(R u71 Z1171 71),Z5661,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2262,(R Z6990 u116 116),Z2262,Z2262⟩,Z3446,(R Z4889 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4903 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1182,Z5670,Z1182,Z1182⟩,⟨(R u107 Z2270 107),Z7009,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3472⟩,⟨⟨Z285,(R (R Z5005 u14 14) u78 78),Z285,Z285⟩,⟨(R Z1579 u27 27),Z6054,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 Z2548 121),(R Z7446 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3715⟩,⟨⟨(R u7 Z713 7),(R Z5138 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1757,Z6519,Z1757,Z1757⟩,⟨Z2825,Z7617,Z2825,Z2825⟩,(R (R (R Z4052 u14 14) u78 78) u84 84)⟩,⟨⟨Z982,(R Z5308 u117 117),Z982,Z982⟩,⟨(R u7 Z1995 7),(R Z6816 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3206 126),(R Z7794 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4688⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4924 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1244 57),Z5738,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 Z2362 62),Z7082,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3527⟩,⟨⟨(R u71 Z325 71),(R (R Z5041 u14 14) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6310 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2619,Z7490,Z2619,Z2619⟩,Z3782⟩,⟨⟨Z811,(R Z5178 u84 84),Z811,Z811⟩,⟨(R u107 Z1808 107),(R Z6594 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z7663,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,(R (R Z4095 u14 14) u78 78)⟩,⟨⟨(R Z1072 u117 117),(R Z5363 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6855,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7831,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩,(R (R (R (R Z4747 u14 14) u76 76) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 (R u75 Z1379 75) 91),(R Z5784 u117 117),(R u91 (R u75 Z1379 75) 91),(R u91 (R u75 Z1379 75) 91)⟩,⟨(R u109 Z2430 109),Z7145,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3589⟩,⟨⟨(R u71 Z366 71),(R Z5063 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u1 Z1672 1),Z6374,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2670,Z7532,Z2670,Z2670⟩,Z3835⟩,⟨⟨Z869,Z5237,Z869,Z869⟩,⟨(R u104 Z1849 104),(R Z6710 u116 116),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u123 123) u125 125),Z7714,(R (R (R u121 (R Z2964 u105 105) 121) u123 123) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u123 123) u125 125)⟩,(R Z4184 u84 84)⟩,⟨⟨Z1108,(R Z5402 u90 90),Z1108,Z1108⟩,⟨Z2160,(R Z6891 u28 28),Z2160,Z2160⟩,Z3337,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4981 u14 14) u78 78),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1487,Z5958,Z1487,Z1487⟩,⟨Z2487,Z7377,Z2487,Z2487⟩,Z3637⟩,⟨⟨(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90),(R Z5105 u84 84),(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90),(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90)⟩,⟨Z1734,(R Z6455 u28 28),Z1734,Z1734⟩,⟨Z2743,(R Z7586 u116 116),Z2743,Z2743⟩,Z3877⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5267,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1948 u40 40),(R Z6783 u28 28),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7750 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4488⟩,⟨⟨(R u7 Z1143 7),Z5586,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u123 123),(R Z6957 u116 116),(R (R u107 (R Z2236 u105 105) 107) u123 123),(R (R u107 (R Z2236 u105 105) 107) u123 123)⟩,Z3388,(R (R Z4855 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1206 u56 56),Z5691,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2279,(R Z7020 u116 116),Z2279,Z2279⟩,Z3501⟩,⟨⟨(R Z295 u78 78),(R (R Z5010 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u91 Z1584 91),Z6086,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2581,(R Z7452 u28 28),Z2581,Z2581⟩,Z3752⟩,⟨⟨(R u7 Z725 7),(R (R Z5144 u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1761,(R Z6534 u28 28),Z1761,Z1761⟩,⟨(R Z2850 u56 56),(R Z7630 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z992 u28 28),(R Z5339 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6830,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7802,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩,(R Z4719 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4930 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1279 121),Z5746,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7096,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3533⟩,⟨⟨Z334,(R (R Z5046 u14 14) u78 78),Z334,Z334⟩,⟨Z1641,Z6334,Z1641,Z1641⟩,⟨Z2634,(R Z7502 u28 28),Z2634,Z2634⟩,Z3800⟩,⟨⟨(R u65 Z840 65),(R Z5196 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,Z6618,Z1821,Z1821⟩,⟨(R u57 Z2940 57),Z7674,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4104 u14 14) u78 78)⟩,⟨⟨Z1076,(R (R Z5369 u90 90) u117 117),Z1076,Z1076⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6865,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u126 Z3302 126),Z7839,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R (R Z4752 u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z1427 91),Z5841,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u107 Z2444 107),(R Z7156 u116 116),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3596⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5071 u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u65 Z1698 65),Z6398,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2680,Z7553,Z2680,Z2680⟩,Z3859⟩,⟨⟨Z879,Z5248,Z879,Z879⟩,⟨(R u104 Z1862 104),Z6720,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7728 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4231⟩,⟨⟨Z1123,(R Z5407 u90 90),Z1123,Z1123⟩,⟨Z2175,Z6895,Z2175,Z2175⟩,Z3353,(R (R Z4792 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4987 u14 14) u78 78) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1497 u125 125),Z5982,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u104 Z2500 104),Z7408,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3647⟩,⟨⟨Z559,(R Z5116 u84 84),Z559,Z559⟩,⟨Z1741,Z6478,Z1741,Z1741⟩,⟨(R u62 Z2777 62),(R Z7590 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3881⟩,⟨⟨(R Z942 u27 27),Z5275,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u104 Z1953 104),(R Z6791 u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7757 u28 28) u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4539 u117 117)⟩,⟨⟨(R u7 Z1149 7),Z5632,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2255,(R Z6969 u116 116),Z2255,Z2255⟩,Z3417,(R (R Z4864 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u120 Z1217 120),Z5696,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u109 Z2330 109),Z7033,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3509⟩,⟨⟨(R u7 Z305 7),(R (R Z5016 u14 14) u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 Z1592 91),Z6126,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2586,Z7468,Z2586,Z2586⟩,Z3760⟩,⟨⟨(R Z779 u14 14),(R Z5152 u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1765,(R Z6554 u28 28),Z1765,Z1765⟩,⟨(R u120 Z2859 120),Z7636,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R Z4071 u14 14) u78 78)⟩,⟨⟨Z1038,(R Z5351 u90 90),Z1038,Z1038⟩,⟨(R u71 Z2018 71),(R Z6837 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3233 u64 64),(R Z7817 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R (R Z4737 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4935 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1312 u28 28),Z5769,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2391 126),Z7111,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3547⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5052 u14 14) u78 78) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1650,Z6350,Z1650,Z1650⟩,⟨Z2651,(R Z7512 u28 28),Z2651,Z2651⟩,Z3806⟩,⟨⟨(R u65 Z849 65),(R Z5202 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1828,Z6642,Z1828,Z1828⟩,⟨(R u57 Z2944 57),(R Z7690 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4119 u14 14) u78 78)⟩,⟨⟨Z1088,(R Z5377 u90 90),Z1088,Z1088⟩,⟨(R u104 Z2078 104),(R Z6879 u116 116),(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R u126 Z3306 126),(R (R Z4762 u76 76) u84 84)⟩⟩,⟨⟨⟨Z161,(R (R Z4969 u14 14) u78 78),Z161,Z161⟩,⟨(R Z1469 u30 30),(R Z5849 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2461,(R Z7168 u116 116),Z2461,Z2461⟩,Z3613⟩,⟨⟨Z440,(R (R Z5077 u84 84) u90 90),Z440,Z440⟩,⟨Z1712,(R Z6410 u28 28),Z1712,Z1712⟩,⟨(R Z2687 u56 56),Z7567,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3863⟩,⟨⟨Z889,Z5256,Z889,Z889⟩,⟨(R Z1897 u45 45),Z6735,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z3019 57),(R Z7733 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4248⟩,⟨⟨Z1127,(R (R Z5414 u90 90) u117 117),Z1127,Z1127⟩,⟨(R Z2185 u105 105),Z6900,(R Z2185 u105 105),(R Z2185 u105 105)⟩,Z3372,(R Z4839 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4992 u14 14) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u126 Z1535 126),Z5998,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2512 57),Z7416,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩,⟨⟨(R (R Z570 u11 11) u28 28),(R Z5126 u84 84),(R (R Z570 u11 11) u28 28),(R (R Z570 u11 11) u28 28)⟩,⟨Z1749,(R Z6494 u28 28),Z1749,Z1749⟩,⟨(R u62 Z2790 62),(R (R Z7595 u28 28) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z3898 u14 14) u78 78)⟩,⟨⟨(R u91 Z961 91),(R Z5294 u117 117),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u104 Z1965 104),(R Z6804 u116 116),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u62 Z3191 62),(R (R Z7768 u28 28) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4572⟩,⟨⟨(R u71 Z1165 71),Z5657,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,(R Z6980 u116 116),Z2259,Z2259⟩,Z3441,(R Z4884 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u120 Z1228 120),Z5711,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z7072 u28 28),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3519⟩,⟨⟨(R u7 Z317 7),(R (R Z5036 u14 14) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1606,(R Z6162 u116 116),Z1606,Z1606⟩,⟨(R Z2610 u116 116),(R Z7477 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3775⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),(R Z5172 u84 84),(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨(R Z1790 u43 43),Z6570,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z7645 u28 28),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,(R (R Z4081 u14 14) u78 78)⟩,⟨⟨Z1051,(R Z5357 u90 90),Z1051,Z1051⟩,⟨(R u71 Z2023 71),(R (R Z6846 u28 28) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3259 u123 123) u125 125),Z7822,(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩,(R (R (R Z4741 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 (R u75 Z1370 75) 91),Z5777,(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,⟨(R Z2426 u43 43),Z7124,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3566⟩,⟨⟨(R u71 Z362 71),(R Z5059 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1658,(R Z6363 u28 28),Z1658,Z1658⟩,⟨(R (R Z2663 u116 116) u123 123),Z7521,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3824⟩,⟨⟨(R u65 Z856 65),(R Z5207 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1838,Z6690,Z1838,Z1838⟩,⟨(R u57 Z2948 57),(R Z7703 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4163 u84 84)⟩,⟨⟨(R Z1102 u30 30),(R Z5397 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2151,Z6887,Z2151,Z2151⟩,Z3321,(R Z4777 u76 76)⟩⟩,⟨⟨⟨Z165,(R (R Z4977 u14 14) u78 78),Z165,Z165⟩,⟨Z1476,(R Z5858 u117 117),Z1476,Z1476⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z7322 u28 28),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3620⟩,⟨⟨(R Z462 u14 14),(R (R Z5086 u84 84) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1723,Z6446,Z1723,Z1723⟩,⟨Z2723,Z7579,Z2723,Z2723⟩,Z3873⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5262,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1924,(R Z6746 u116 116),Z1924,Z1924⟩,⟨Z3071,(R Z7745 u28 28),Z3071,Z3071⟩,(R Z4311 u90 90)⟩,⟨⟨(R u7 Z1135 7),(R Z5538 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2220 107),Z6947,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3382,(R Z4847 u76 76)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4998 u14 14) u78 78) u117 117),Z247,Z247⟩,⟨Z1557,(R Z6022 u116 116),Z1557,Z1557⟩,⟨(R u121 Z2535 121),Z7427,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z5132 u84 84),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1753,Z6502,Z1753,Z1753⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7603 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4024 u76 76)⟩,⟨⟨Z974,(R Z5299 u117 117),Z974,Z974⟩,⟨Z1977,Z6809,Z1977,Z1977⟩,⟨(R u126 Z3202 126),(R Z7780 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4656⟩,⟨⟨(R u71 Z1172 71),Z5665,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2264 u43 43),(R Z6994 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3447,(R Z4893 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1184,Z5671,Z1184,Z1184⟩,⟨(R u107 Z2271 107),Z7012,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3489⟩,⟨⟨Z289,(R (R Z5006 u14 14) u78 78),Z289,Z289⟩,⟨(R u91 Z1580 91),Z6058,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2556 u117 117),(R Z7449 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3729⟩,⟨⟨(R u7 Z714 7),(R Z5141 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,Z6522,Z1758,Z1758⟩,⟨Z2836,Z7619,Z2836,Z2836⟩,(R (R Z4053 u14 14) u78 78)⟩,⟨⟨Z983,(R Z5309 u117 117),Z983,Z983⟩,⟨(R u7 Z1996 7),Z6817,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3207 126),(R Z7796 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4691⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4925 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1245 57),(R Z5739 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2365 62),Z7086,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3528⟩,⟨⟨(R u71 Z326 71),(R (R Z5042 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1634,Z6314,Z1634,Z1634⟩,⟨Z2620,(R Z7491 u28 28),Z2620,Z2620⟩,Z3789⟩,⟨⟨(R u1 Z814 1),(R Z5181 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1814 u67 67),Z6599,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u120 (R Z2926 u116 116) 120),Z7667,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,(R (R Z4096 u14 14) u78 78)⟩,⟨⟨(R Z1073 u117 117),(R Z5366 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6856,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u126 Z3293 126),(R Z7832 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R (R (R Z4749 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 (R u75 Z1381 75) 91),(R Z5785 u117 117),(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨(R u107 Z2433 107),Z7148,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3591⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5066 u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u65 Z1689 65),Z6386,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2674,Z7546,Z2674,Z2674⟩,Z3850⟩,⟨⟨Z873,Z5240,Z873,Z873⟩,⟨(R u104 Z1851 104),Z6713,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7716 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4187 u84 84)⟩,⟨⟨Z1114,(R Z5403 u90 90),Z1114,Z1114⟩,⟨Z2161,Z6892,Z2161,Z2161⟩,Z3341,(R Z4783 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4984 u14 14) u78 78),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1490,Z5970,Z1490,Z1490⟩,⟨(R u104 Z2489 104),Z7384,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3642⟩,⟨⟨(R (R (R Z490 u73 73) u76 76) u90 90),(R (R Z5111 u84 84) u117 117),(R (R (R Z490 u73 73) u76 76) u90 90),(R (R (R Z490 u73 73) u76 76) u90 90)⟩,⟨Z1735,Z6459,Z1735,Z1735⟩,⟨Z2744,Z7587,Z2744,Z2744⟩,Z3878⟩,⟨⟨Z917,Z5270,Z917,Z917⟩,⟨Z1949,Z6785,Z1949,Z1949⟩,⟨(R (R Z3118 u116 116) u123 123),(R (R Z7752 u28 28) u116 116),(R (R Z3118 u116 116) u123 123),(R (R Z3118 u116 116) u123 123)⟩,(R Z4499 u117 117)⟩,⟨⟨(R u7 Z1145 7),Z5597,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,Z6960,Z2242,Z2242⟩,Z3390,(R Z4861 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1207 u56 56),Z5692,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2282,Z7021,Z2282,Z2282⟩,Z3503⟩,⟨⟨Z296,(R (R Z5011 u14 14) u78 78),Z296,Z296⟩,⟨(R u91 Z1586 91),(R Z6094 u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2582,Z7460,Z2582,Z2582⟩,Z3754⟩,⟨⟨Z758,(R Z5147 u84 84),Z758,Z758⟩,⟨Z1762,(R Z6538 u28 28),Z1762,Z1762⟩,⟨(R u120 Z2856 120),Z7631,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z4065 u14 14) u78 78)⟩,⟨⟨(R Z996 u28 28),(R Z5345 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6831,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3211,(R Z7813 u116 116),Z3211,Z3211⟩,(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4931 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1296,(R Z5748 u117 117),Z1296,Z1296⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7097 u28 28),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3534⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5047 u14 14) u78 78) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1643,Z6338,Z1643,Z1643⟩,⟨Z2635,Z7505,Z2635,Z2635⟩,Z3801⟩,⟨⟨(R u65 Z843 65),(R Z5197 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,(R Z6622 u116 116),Z1822,Z1822⟩,⟨(R u57 Z2941 57),(R Z7676 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4107 u14 14) u78 78) u117 117)⟩,⟨⟨Z1077,(R Z5372 u90 90),Z1077,Z1077⟩,⟨(R u104 Z2074 104),(R Z6867 u116 116),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 Z3303 126),(R Z7851 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R Z4756 u76 76) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z4966 u14 14) u78 78),Z141,Z141⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5842,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2454,Z7157,Z2454,Z2454⟩,Z3606⟩,⟨⟨(R u1 Z392 1),(R Z5072 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1701 65),Z6399,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2681,(R Z7562 u116 116),Z2681,Z2681⟩,Z3860⟩,⟨⟨Z882,Z5252,Z882,Z882⟩,⟨(R Z1868 u116 116),(R Z6721 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7729,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4236⟩,⟨⟨Z1124,(R (R Z5408 u90 90) u117 117),Z1124,Z1124⟩,⟨Z2177,Z6897,Z2177,Z2177⟩,Z3355,(R (R Z4793 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4989 u14 14) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1498 u125 125),Z5986,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2503,(R Z7409 u116 116),Z2503,Z2503⟩,Z3649⟩,⟨⟨Z561,(R Z5117 u84 84),Z561,Z561⟩,⟨Z1743,(R Z6486 u116 116),Z1743,Z1743⟩,⟨(R u62 Z2780 62),(R Z7591 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3882⟩,⟨⟨(R Z943 u27 27),Z5276,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u104 Z1954 104),Z6793,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7764 u28 28) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4548⟩,⟨⟨(R u71 Z1158 71),Z5633,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2256,(R Z6972 u28 28),Z2256,Z2256⟩,Z3433,(R Z4866 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1222,(R Z5698 u117 117),Z1222,Z1222⟩,⟨(R u109 Z2336 109),(R Z7036 u116 116),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3510⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5017 u14 14) u78 78) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1594,(R Z6130 u28 28),Z1594,Z1594⟩,⟨Z2596,(R Z7472 u116 116),Z2596,Z2596⟩,Z3762⟩,⟨⟨(R Z780 u14 14),(R (R Z5153 u84 84) u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1787 u43 43),(R Z6558 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 Z2860 120),Z7639,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z4076 u14 14) u78 78)⟩,⟨⟨Z1044,(R Z5352 u90 90),Z1044,Z1044⟩,⟨(R u71 Z2019 71),Z6838,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3234 u64 64),Z7819,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R (R Z4738 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4936 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5772,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2401,Z7114,Z2401,Z2401⟩,Z3550⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5053 u14 14) u78 78) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1652,Z6354,Z1652,Z1652⟩,⟨Z2652,Z7516,Z2652,Z2652⟩,Z3808⟩,⟨⟨(R u65 Z851 65),(R Z5203 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1832,(R Z6646 u116 116),Z1832,Z1832⟩,⟨(R u57 Z2945 57),(R Z7693 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4123 u84 84)⟩,⟨⟨(R Z1097 u30 30),(R (R Z5378 u90 90) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2136,(R Z6881 u116 116),Z2136,Z2136⟩,Z3317,(R (R Z4768 u76 76) u90 90)⟩⟩,⟨⟨⟨Z162,(R (R Z4972 u14 14) u78 78),Z162,Z162⟩,⟨(R Z1470 u30 30),Z5852,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2467,Z7169,Z2467,Z2467⟩,Z3615⟩,⟨⟨Z450,(R (R Z5078 u84 84) u90 90),Z450,Z450⟩,⟨Z1715,Z6418,Z1715,Z1715⟩,⟨(R Z2689 u56 56),(R Z7568 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3864⟩,⟨⟨Z897,Z5257,Z897,Z897⟩,⟨(R u109 Z1899 109),Z6737,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u57 Z3020 57),(R (R Z7739 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4252⟩,⟨⟨Z1128,Z5516,Z1128,Z1128⟩,⟨(R Z2186 u105 105),Z6939,(R Z2186 u105 105),(R Z2186 u105 105)⟩,Z3373,(R Z4842 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4995 u14 14) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u126 Z1541 126),Z6002,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2515 57),Z7420,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3663⟩,⟨⟨(R Z572 u28 28),(R Z5127 u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1750,(R Z6495 u28 28),Z1750,Z1750⟩,⟨(R u62 Z2792 62),(R Z7596 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R (R Z3975 u14 14) u76 76) u78 78)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5296,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u104 Z1966 104),Z6805,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7769,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4575 u117 117)⟩,⟨⟨(R u71 Z1167 71),Z5658,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2260,Z6985,Z2260,Z2260⟩,Z3443,(R Z4887 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1229 u84 84),(R Z5713 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z7073,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3521⟩,⟨⟨(R u71 Z318 71),(R (R Z5037 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1614,Z6291,Z1614,Z1614⟩,⟨Z2611,Z7485,Z2611,Z2611⟩,Z3776⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u79 79),(R (R Z5174 u84 84) u117 117),(R (R (R Z807 u76 76) u78 78) u79 79),(R (R (R Z807 u76 76) u78 78) u79 79)⟩,⟨(R Z1791 u43 43),Z6574,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 Z2913 120),(R Z7648 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R (R Z4083 u14 14) u78 78)⟩,⟨⟨Z1054,(R Z5358 u90 90),Z1054,Z1054⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6848,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R (R Z3260 u123 123) u125 125),(R Z7828 u116 116),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩,(R (R (R Z4744 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1372 91),Z5778,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2427 u43 43) u45 45),(R Z7126 u116 116),(R (R Z2427 u43 43) u45 45),(R (R Z2427 u43 43) u45 45)⟩,Z3568⟩,⟨⟨(R u71 Z363 71),(R Z5060 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1659,Z6366,Z1659,Z1659⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7524 u28 28),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3825⟩,⟨⟨Z859,Z5224,Z859,Z859⟩,⟨(R Z1844 u40 40),(R Z6694 u116 116),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z2951 121),Z7705,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4167 u84 84)⟩,⟨⟨Z1103,(R Z5398 u90 90),Z1103,Z1103⟩,⟨Z2154,Z6888,Z2154,Z2154⟩,Z3326,(R Z4778 u76 76)⟩⟩,⟨⟨⟨Z166,(R (R Z4978 u14 14) u78 78),Z166,Z166⟩,⟨Z1479,(R Z5865 u117 117),Z1479,Z1479⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z7355 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3632⟩,⟨⟨(R Z466 u14 14),(R (R Z5087 u84 84) u90 90),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1724,Z6447,Z1724,Z1724⟩,⟨Z2735,Z7581,Z2735,Z2735⟩,Z3874⟩,⟨⟨(R Z913 u84 84),Z5263,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1929,Z6779,Z1929,Z1929⟩,⟨(R Z3092 u64 64),(R (R Z7746 u28 28) u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4399⟩,⟨⟨(R u7 Z1137 7),(R Z5573 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 (R u75 Z2222 75) 107),Z6948,(R u107 (R u75 Z2222 75) 107),(R u107 (R u75 Z2222 75) 107)⟩,Z3384,(R Z4848 u76 76)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z5000 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1563,Z6030,Z1563,Z1563⟩,⟨(R u121 Z2541 121),Z7437,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3710⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R Z5133 u84 84),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨Z1754,Z6506,Z1754,Z1754⟩,⟨(R u126 Z2815 126),(R Z7610 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨Z976,Z5301,Z976,Z976⟩,⟨(R u7 Z1990 7),Z6810,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3203 126),Z7781,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4659 u117 117)⟩,⟨⟨(R u71 Z1174 71),Z5666,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2266 u43 43),(R Z6997 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3469,(R (R Z4894 u76 76) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24672 ok24672)
