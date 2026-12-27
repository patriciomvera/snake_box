import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s39991 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 5534689831825006821388) (lf 90117)) (node (lf 2886000675) (lf 1008922874092453972) (lf 1071971072872398928) (lf 2886000675)) (node (lf 12027736542807803314182) (lf 900814490588217388) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029942616103) (lf 9150593983432754987092) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 79791760605864921497911300) (lf 837753102903230488) (lf 738678309751390228) (lf 79791760605864921497911300)) (node (lf 6862972516324592599178) (lf 83567179104280) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132676) (lf 109958276907060) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960177) (lf 134699570495500) (lf 16040960177) (lf 16040960177))) (node (node (lf 9731940489) (lf 918828891312324652) (lf 7453367393773962166294) (lf 9731940489)) (node (lf 3691421747) (lf 8486511163792654336024) (lf 3691421747) (lf 3691421747)) (node (lf 1531287650685304852) (lf 8486529194683838267446) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3187075) (lf 1103490771766001706) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462613) (lf 918836583665713159) (lf 747687705076613156) (lf 101715094462613)) (node (lf 12685099180) (lf 1035937872303685672) (lf 12685099180) (lf 12685099180)) (node (lf 14832853205) (lf 116555346772032) (lf 14832853205) (lf 14832853205)) (node (lf 3375405) (lf 7305604282303086018568) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597573) (lf 3506533) (lf 720658413146783756) (lf 1597573)) (node (lf 55528894341157) (lf 119856096428122) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259970569) (lf 8486484153190006341676) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498697) (lf 8486529217773582450784) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1269899) (lf 1008889885857349643) (lf 747678908983590932) (lf 1269899)) (node (lf 90673421184014633310388236) (lf 8264961083723387158552) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7449862223) (lf 1026940568519524404) (lf 7449862223) (lf 7449862223)) (node (lf 1007699) (lf 1103486372377247766) (lf 1007699) (lf 1007699))) (node (node (lf 10403094675) (lf 4295393291) (lf 792721505682587674) (lf 10403094675)) (node (lf 34638307680295) (lf 1008900880973791272) (lf 34638307680295) (lf 34638307680295)) (node (lf 14967005335) (lf 8265042167208377647162) (lf 14967005335) (lf 14967005335)) (node (lf 3326217) (lf 1103490773108179006) (lf 3326217) (lf 3326217))) (node (node (lf 6789122479188201341064) (lf 1116994971498381370) (lf 7674728330355460833316) (lf 6789122479188201341064)) (node (lf 21475369022) (lf 1035947767908483112) (lf 21475369022) (lf 21475369022)) (node (lf 14967070927) (lf 8412634141893413404744) (lf 14967070927) (lf 14967070927)) (node (lf 3408183) (lf 828752500516749320) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3342703) (lf 891800696545394700) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 126453166194790) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979607107) (lf 954863182198259764) (lf 58829979607107) (lf 58829979607107)) (node (lf 59930564976683) (lf 87970058035208) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 253969) (lf 9328558120) (lf 999880488116797460) (lf 253969)) (node (lf 8707709974640019669132) (lf 918817891968090136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396576851988690042896) (lf 837769593363054646) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958549) (lf 16443179168) (lf 958549) (lf 958549))) (node (node (lf 5704687637) (lf 125351036878855) (lf 747687708834709540) (lf 5704687637)) (node (lf 855785096552530070) (lf 100059853537320) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 15101239449) (lf 8265123232001670463546) (lf 15101239449) (lf 15101239449)) (node (lf 3293463) (lf 134706147213416) (lf 3293463) (lf 3293463))) (node (node (lf 19059130388) (lf 136348770959424) (lf 891813892429758502) (lf 19059130388)) (node (lf 14161633475) (lf 900814488306352172) (lf 14161633475) (lf 14161633475)) (node (lf 15101206689) (lf 8486511190180933402696) (lf 15101206689) (lf 15101206689)) (node (lf 3522881) (lf 6494019600652427411464) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 936849886958714892) (lf 13221798021)) (node (lf 57727649128485) (lf 1035911484024356888) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336231399437) (lf 1116994970222805044) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941709) (lf 1103463281961631756) (lf 1941709) (lf 1941709))) (node (node (lf 1433739) (lf 123151745089547) (lf 8781388851895389683734) (lf 1433739)) (node (lf 16040468655) (lf 8043699234030272217112) (lf 16040468655) (lf 16040468655)) (node (lf 8265082710607389065360) (lf 8043699250522946633782) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007675) (lf 101166076616740) (lf 1007675) (lf 1007675))) (node (node (lf 87421443301523) (lf 918834384642424839) (lf 108864000491590) (lf 87421443301523)) (node (lf 11585104751532957843482) (lf 1035930175722176552) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12765696388194831515674) (lf 981894675969933376) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3490077) (lf 7453151213295266594824) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 1117002667811340360) (lf 101166881767472) (lf 12819095707)) (node (lf 125907840344261) (lf 7379535393577343860780) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139018789) (lf 9150566957436944203852) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457357) (lf 101164197412872) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286727) (lf 3277151) (lf 6124985642184786214924) (lf 286727)) (node (lf 15235063971) (lf 116557561544788) (lf 8781541999571487998020) (lf 15235063971)) (node (lf 15503777987) (lf 8412634126500250615852) (lf 15503777987) (lf 15503777987)) (node (lf 108203214782563847118798886) (lf 1035944469642133588) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 684626317392527492) (lf 900803497418096664) (lf 101165808386068) (lf 684626317392527492)) (node (lf 837765199679471754) (lf 981868287690702872) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707854107422429315212) (lf 1008918473160097844) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15973843120) (lf 87970863341588) (lf 15973843120) (lf 15973843120))) (node (node (lf 10805715081) (lf 1026915282369413164) (lf 8191246163922941165590) (lf 10805715081)) (node (lf 3959873587) (lf 1026904285038542872) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 1116992771199942710) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 1103490772168654896) (lf 3260675) (lf 3260675))) (node (node (lf 10805780631) (lf 954865384912748602) (lf 765702103586127908) (lf 10805780631)) (node (lf 35738356244511) (lf 1026932871938015272) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832804045) (lf 1035947767908483136) (lf 14832804045) (lf 14832804045)) (node (lf 3522861) (lf 792721504474628104) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597575) (lf 3457383) (lf 828744804203675660) (lf 1597575)) (node (lf 94569074278532) (lf 1035951068658057312) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027399367) (lf 8486511174787770613804) (lf 14027399367) (lf 14027399367)) (node (lf 57731273269289) (lf 1117015860944126048) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5167489029) (lf 1026904287253135384) (lf 891813891221798932) (lf 5167489029)) (node (lf 103915728511147) (lf 9150404799263056248856) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040730831) (lf 1026943867054456884) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 1103503964563554326) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 109960491499572) (lf 891800697484918810) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 1116987273641295912) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843413) (lf 9150485882748046737466) (lf 1843413) (lf 1843413)) (node (lf 3293453) (lf 1103503967650562116) (lf 3293453) (lf 3293453))) (node (node (lf 6107389979) (lf 116557292929088) (lf 891802893152731172) (lf 6107389979)) (node (lf 1597507) (lf 1035951066443415592) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 8043735289215570313288) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 738665112659066888) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483200005) (lf 3424627) (lf 6272631652368769122316) (lf 2483200005)) (node (lf 819750800901554310) (lf 136348770959466) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113813212455107) (lf 1035927976698888244) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288176133265261412394) (lf 1103475376321282056) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 385035) (lf 9060220968) (lf 792721505414152214) (lf 385035)) (node (lf 3288719399) (lf 1026904284635594776) (lf 3288719399) (lf 3288719399)) (node (lf 14027448525) (lf 954863182198341686) (lf 14027448525) (lf 14027448525)) (node (lf 2007253) (lf 134703463268422) (lf 2007253) (lf 2007253))) (node (node (lf 954846693886673028) (lf 126453166161972) (lf 90170691747876) (lf 954846693886673028)) (node (lf 136901614297241) (lf 981884780365135912) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711950537) (lf 9150566947541339553850) (lf 16711950537) (lf 16711950537)) (node (lf 3490073) (lf 6124949611188743929864) (lf 3490073) (lf 3490073))) (node (node (lf 1302559) (lf 954873077803057163) (lf 101166210678822) (lf 1302559)) (node (lf 46734143692867) (lf 1008900880973856812) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181475939) (lf 1026930673317609544) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 7305676339897124077576) (lf 3162439) (lf 3162439)))) (node (node (node (lf 188423) (lf 3473789) (lf 5682272796012252938260) (lf 188423)) (node (lf 10920940888539839889416) (lf 6715389545532692463640) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 59928551661581) (lf 119852807749684) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 1103472078054785036) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695879) (lf 126452897726504) (lf 8781397859094644441110) (lf 1695879)) (node (lf 12819226791) (lf 8043735262827291246616) (lf 12819226791) (lf 12819226791)) (node (lf 1745107) (lf 9150503894947532996662) (lf 1745107) (lf 1745107)) (node (lf 2007261) (lf 1103492970386636836) (lf 2007261) (lf 2007261))) (node (node (lf 10671562903) (lf 954863182198259723) (lf 130854233047150) (lf 10671562903)) (node (lf 105016045559963) (lf 112155286831144) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733439131) (lf 109958276907072) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162407) (lf 720658412878348296) (lf 3162407) (lf 3162407))) (node (node (lf 14966841503) (lf 1008918475777507404) (lf 891817192172601406) (lf 14966841503)) (node (lf 117111747289221) (lf 900814488306450476) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678058756990325784612) (lf 9150611993433217990732) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244369) (lf 855758702970912776) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286739) (lf 3440993) (lf 7010429357724455305228) (lf 286739)) (node (lf 12013887651) (lf 1117009265149542484) (lf 7674755370644922777670) (lf 12013887651)) (node (lf 44535120453701) (lf 8043735273822407524396) (lf 44535120453701) (lf 44535120453701)) (node (lf 127008828350631) (lf 8486511200076538052698) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 900803498022609030) (lf 954846692946640920) (lf 909815095591780372) (lf 900803498022609030)) (node (lf 24741897609229) (lf 83569997676568) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1117004865827602484) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 1103486372243030036) (lf 958563) (lf 958563))) (node (node (lf 14027071633) (lf 94567328989228) (lf 909809595080851478) (lf 14027071633)) (node (lf 12550824099) (lf 1116976278525526040) (lf 12550824099) (lf 12550824099)) (node (lf 9003002017000365523092) (lf 1008908577555349562) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3449251) (lf 134703329247300) (lf 3449251) (lf 3449251))) (node (node (lf 88520954912905) (lf 1008908580441292858) (lf 7453277329477995986980) (lf 88520954912905)) (node (lf 105015911309471) (lf 981901273039798312) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690034719) (lf 1117015860944044096) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309873) (lf 891800696276959240) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3391851) (lf 8781325796003048243212) (lf 1335443)) (node (lf 1026915284114751620) (lf 1035953267681312868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455598217) (lf 1026915280154820652) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500509225) (lf 1117019159479009382) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112709673787525) (lf 83569997447179) (lf 7305793440084505690132) (lf 112709673787525)) (node (lf 103915728511141) (lf 7822257240352062128152) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 1035953265466703924) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 1103472078994309146) (lf 2007219) (lf 2007219))) (node (node (lf 7748434236364146507923) (lf 116553870114827) (lf 6493992588950267789338) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 109955995041832) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843401) (lf 8486421110491804434490) (lf 1843401) (lf 1843401)) (node (lf 3244303) (lf 1103496271203270726) (lf 3244303) (lf 3244303))) (node (node (lf 120409073868947) (lf 123154362794048) (lf 1071946878650482724) (lf 120409073868947)) (node (lf 5570617411) (lf 125351439925288) (lf 5570617411) (lf 5570617411)) (node (lf 193520556818512) (lf 954873079279550536) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244351) (lf 828753600028393480) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 738667311682322444) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 837753097467265048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927853687049044106) (lf 900822184887795764) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742821) (lf 891787500862357512) (lf 7315742821) (lf 7315742821))) (node (node (lf 647215) (lf 109960223064104) (lf 936836693490270230) (lf 647215)) (node (lf 4228243499) (lf 7822320290746845429784) (lf 4228243499) (lf 4228243499)) (node (lf 14027432137) (lf 7822320307239519846454) (lf 14027432137) (lf 14027432137)) (node (lf 2039929) (lf 10738376808) (lf 2039929) (lf 2039929))) (node (node (lf 116558434312324) (lf 136347495333899) (lf 936839992696242214) (lf 116558434312324)) (node (lf 136351858475160) (lf 1116992771199516712) (lf 136351858475160) (lf 136351858475160)) (node (lf 1117015867118911640) (lf 9150593969139103825978) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3244315) (lf 7010393326728413020168) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 1008916276754251848) (lf 7453277332776530870314) (lf 4228112407)) (node (lf 46734143692805) (lf 1116987273641361452) (lf 46734143692805) (lf 46734143692805)) (node (lf 15369789635) (lf 1117002666804592712) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 7305703361494888349704) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1237127) (lf 136348770959367) (lf 828744804740546580) (lf 1237127)) (node (lf 58827831877675) (lf 7822194189957278826520) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 7114063924) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648378493627121710) (lf 1103478675124649996) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 7600842271574581133446) (lf 136348770959400) (lf 7453250300183650320406) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 954846691000483864) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794259) (lf 8486457137089800208438) (lf 1794259) (lf 1794259)) (node (lf 1810621) (lf 1103512761596231716) (lf 1810621) (lf 1810621))) (node (node (lf 12282224791) (lf 1008906378532012043) (lf 107762877792324) (lf 12282224791)) (node (lf 105015911211163) (lf 126450682822696) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 1008918473160097856) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 7305586267904576503816) (lf 3309863) (lf 3309863))) (node (node (lf 1008894837821472912) (lf 1035940073810214988) (lf 936856486981271620) (lf 1008894837821472912)) (node (lf 7822338331541218279556) (lf 1035922479140831276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 125909316706469) (lf 8265123246295321624660) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424597) (lf 882780300735184904) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 7674512144379207122956) (lf 1106053)) (node (lf 55528894275619) (lf 1035947770123173978) (lf 8781587036667273412678) (lf 55528894275619)) (node (lf 44535120453641) (lf 954857686116761644) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008761233574) (lf 9150612001129799385178) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 221195) (lf 981868287690473483) (lf 6272631656766815633428) (lf 221195)) (node (lf 59926672416781) (lf 7379517368183718068248) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989323) (lf 1035944469373550644) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 1103496267847827476) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 100064618266676) (lf 1071939182069088278) (lf 1543675923)) (node (lf 1387172460461703188) (lf 94562295316520) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1827015) (lf 1116994970222854202) (lf 1827015) (lf 1827015)) (node (lf 3211529) (lf 134705074077790) (lf 3211529) (lf 3211529))) (node (node (lf 101715631349897) (lf 1035930178205564986) (lf 909828290805055524) (lf 101715631349897)) (node (lf 12819292335) (lf 116555346772008) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 1117019159478976576) (lf 1843423) (lf 1843423)) (node (lf 3473717) (lf 1071944681372106760) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1089541) (lf 3342701) (lf 792721504743063564) (lf 1089541)) (node (lf 56628540153895) (lf 125353654567012) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 1116987273641803820) (lf 1663051) (lf 1663051)) (node (lf 61030211084363) (lf 1103464381204840456) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 918813498284261508) (lf 94560953106443) (lf 891794097059708948) (lf 918813498284261508)) (node (lf 6936768500368374268044) (lf 8486340027006813945880) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412361) (lf 1117019159478976564) (lf 53331750412361) (lf 53331750412361)) (node (lf 134155586912434) (lf 134701181567012) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 3556974613) (lf 119852807651339) (lf 855785094605422618) (lf 3556974613)) (node (lf 105015642841239) (lf 125351036878888) (lf 105015642841239) (lf 105015642841239)) (node (lf 1646745) (lf 8412670162993851039802) (lf 1646745) (lf 1646745)) (node (lf 3162391) (lf 1103503968053215306) (lf 3162391) (lf 3162391))) (node (node (lf 981886983751221386) (lf 126450682822667) (lf 828759099599880230) (lf 981886983751221386)) (node (lf 15235326147) (lf 136347495776296) (lf 15235326147) (lf 15235326147)) (node (lf 15101321377) (lf 8486484168583169130568) (lf 15101321377) (lf 15101321377)) (node (lf 3375425) (lf 7453232278088559411208) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 792710507210866700) (lf 11074117765)) (node (lf 26940786663433) (lf 954846689523728408) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 1008908577555300404) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 1103503963624030216) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302673) (lf 116557292929064) (lf 828752501456273430) (lf 1302673)) (node (lf 7449600047) (lf 8486403077401597247512) (lf 7449600047) (lf 7449600047)) (node (lf 15101206729) (lf 8486403093894271664182) (lf 15101206729) (lf 15101206729)) (node (lf 206716307144808) (lf 1103473179177041956) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 10256524826167014998022) (lf 100059853537291) (lf 93469226631210) (lf 10256524826167014998022)) (node (lf 34638576050203) (lf 954865381221548072) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 9150620990736868098106) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375389) (lf 6124985639985762959368) (lf 3375389) (lf 3375389))) (node (node (lf 10805829783) (lf 1035937874518523976) (lf 7453376411968333201450) (lf 10805829783)) (node (lf 117111747289283) (lf 8412535047308448284716) (lf 117111747289283) (lf 117111747289283)) (node (lf 1035953273856082082) (lf 954875278302806092) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3293515) (lf 882806691161735176) (lf 3293515) (lf 3293515)))) (node (node (node (lf 22541666230281) (lf 774702701744422923) (lf 7010456383720266088468) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 774702705905336344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301381) (lf 981894675969933364) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 1103490769752735756) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 94562295316491) (lf 7453277321781414592534) (lf 5435957261)) (node (lf 11879702701) (lf 8486484142194890063896) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 8412697182392592056374) (lf 14698569875) (lf 14698569875)) (node (lf 1949886) (lf 1103512761730449446) (lf 1949886) (lf 1949886))) (node (node (lf 153933305790484) (lf 102258876825611) (lf 111061412675658) (lf 153933305790484)) (node (lf 855787295844155546) (lf 954873077803057192) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253801626) (lf 981901273039798336) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162411) (lf 6051225685288554807304) (lf 3162411) (lf 3162411))) (node (node (lf 123156108083344) (lf 1117004867103031372) (lf 1071965575314260038) (lf 123156108083344)) (node (lf 8412670172896167501956) (lf 8043681230626878980140) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9003074083391570215076) (lf 9150566961834990714964) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359067) (lf 891787499989942280) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 5682263784414951669772) (lf 155653)) (node (lf 11208532131) (lf 1026937272601968724) (lf 130854232637544) (lf 11208532131)) (node (lf 12027736546106405347334) (lf 9150485875051465343020) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 57731273252903) (lf 8486529211176512684116) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 79791760605869319544422404) (lf 83571943931928) (lf 747685509006147604) (lf 79791760605869319544422404)) (node (lf 783720904639398026) (lf 900803493190074392) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8117504253868195217548) (lf 1117002666804314164) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040730801) (lf 1103512759985618956) (lf 16040730801) (lf 16040730801))) (node (node (lf 10805715085) (lf 954857684640038923) (lf 7674728322658879438870) (lf 10805715085)) (node (lf 3959857203) (lf 1008889886529028120) (lf 3959857203) (lf 3959857203)) (node (lf 12544308434414017740820) (lf 1026920777712959542) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195139) (lf 1103492970789290026) (lf 3195139) (lf 3195139))) (node (node (lf 10268893333) (lf 918836587893719098) (lf 6494019616045590200356) (lf 10268893333)) (node (lf 1564735) (lf 109958276907048) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 1117009263874179136) (lf 14832853197) (lf 14832853197)) (node (lf 3440941) (lf 738678308946083848) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1138823) (lf 3539301) (lf 6051207673089068548108) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 1117012562409111563) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874249) (lf 981879283881033772) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498665) (lf 9150612004428334268512) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1400971) (lf 1008889888743620632) (lf 6494019607249497178132) (lf 1400971)) (node (lf 11068532857727317475340) (lf 8412535036313332006936) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448523) (lf 1035947767908483124) (lf 14027448523) (lf 14027448523)) (node (lf 1007667) (lf 1103489670912180246) (lf 1007667) (lf 1007667))) (node (node (lf 12013707411) (lf 9328656436) (lf 101165808435226) (lf 12013707411)) (node (lf 34638307581975) (lf 1026915279751708712) (lf 34638307581975) (lf 34638307581975)) (node (lf 14161600663) (lf 8412616119798322495546) (lf 14161600663) (lf 14161600663)) (node (lf 3178765) (lf 134702925938750) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 109960223064128) (lf 882795693897973796) (lf 1269787)) (node (lf 175926223028272) (lf 119853881704488) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070879) (lf 8486421118188385828936) (lf 14967070879) (lf 14967070879)) (node (lf 3424567) (lf 7231862342004387381256) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 909815095054909452) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 1117019160485757030) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 981884780365135924) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 1103472077786349576) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385041) (lf 100059182333963) (lf 1071938082557460500) (lf 385041)) (node (lf 8707709976289488437388) (lf 954846689523925016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644407632502292496) (lf 9150422830154240180278) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958517) (lf 12349341819) (lf 958517) (lf 958517))) (node (node (lf 117108257235091) (lf 125351036878859) (lf 792723705108496420) (lf 117108257235091)) (node (lf 828762948696850582) (lf 900819985864507432) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16711852233) (lf 8412697184591615311930) (lf 16711852233) (lf 16711852233)) (node (lf 3326231) (lf 5460866824533992112136) (lf 3326231) (lf 3326231))) (node (node (lf 19059130380) (lf 918844284475113544) (lf 909828290939273254) (lf 19059130380)) (node (lf 15235375299) (lf 918828887084269612) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976714698912) (lf 1008916274808094792) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3547567) (lf 828755799051681800) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 101164465848332) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 83569997578264) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710733) (lf 109955995140148) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941677) (lf 666609718919331852) (lf 1941677) (lf 1941677))) (node (node (lf 1695883) (lf 125351036780555) (lf 6494001593950499291158) (lf 1695883)) (node (lf 11745452199) (lf 8412634115505134338072) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 8265060179407863906358) (lf 1728595) (lf 1728595)) (node (lf 1007725) (lf 1103486373316771876) (lf 1007725) (lf 1007725))) (node (node (lf 100615582834835) (lf 918834384642424843) (lf 111063023747146) (lf 100615582834835)) (node (lf 11585104749883086422042) (lf 102261695397928) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350219) (lf 1008916274136809536) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522845) (lf 7674512142180183867400) (lf 3522845) (lf 3522845))) (node (node (lf 14966579355) (lf 1117002668079775816) (lf 7453376415266868084784) (lf 14966579355)) (node (lf 125908377215173) (lf 8264979109117012951084) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930162274341) (lf 1008918473831350348) (lf 59930162274341) (lf 59930162274341)) (node (lf 3490125) (lf 1071957875511640072) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 6272559594774731063308) (lf 155659)) (node (lf 11476983971) (lf 1117009263874179079) (lf 909834883848290372) (lf 11476983971)) (node (lf 15503843527) (lf 8486421102795223040044) (lf 15503843527) (lf 15503843527)) (node (lf 108203214755541699262988326) (lf 9150621005030519259220) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7379382255801213173892) (lf 900803497686532120) (lf 855771900063236116) (lf 7379382255801213173892)) (node (lf 1417261) (lf 1008889885857579032) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 1026932871938015284) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130857723101360) (lf 1103472078591655956) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 11879456905) (lf 1035922479140667403) (lf 8781541974282720559126) (lf 11879456905)) (node (lf 12550856883) (lf 9150611964845915668504) (lf 12550856883) (lf 12550856883)) (node (lf 14832804037) (lf 900822184887844922) (lf 14832804037) (lf 14832804037)) (node (lf 3293443) (lf 134701986414640) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462601) (lf 981886982677020730) (lf 828759099465662500) (lf 101715094462601)) (node (lf 35738356211743) (lf 1035940071326973992) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008927827197329612) (lf 119853881704512) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3178801) (lf 101165808287752) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204363) (lf 3309929) (lf 7305586270103599759372) (lf 1204363)) (node (lf 125355869642914) (lf 123154362876000) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912455614601) (lf 1008900881645305900) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500738633) (lf 1035953265735155812) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5167751181) (lf 1035911486239457304) (lf 909828289731313684) (lf 5167751181)) (node (lf 97318390292621) (lf 837753097870065688) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 1035951066443415604) (lf 13893198023) (lf 13893198023)) (node (lf 111830139851395718072385586) (lf 134700241584150) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161207443) (lf 112155286732811) (lf 909815095994433562) (lf 14161207443)) (node (lf 105015777091763) (lf 100059182432296) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745097) (lf 7822338323837052616762) (lf 1745097) (lf 1745097)) (node (lf 3326221) (lf 134703328591940) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897410068490) (lf 116553870213131) (lf 8781541981979301953572) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 123152416636968) (lf 4765294659) (lf 4765294659)) (node (lf 193520556818512) (lf 8265096218100487585864) (lf 193520556818512) (lf 193520556818512)) (node (lf 3506491) (lf 8781388844198808289288) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 3539315) (lf 6493992581253686394892) (lf 4630683653)) (node (lf 1035923583015338118) (lf 774702701744554008) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 100062672109620) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288167125515646877738) (lf 1103478674856214536) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 385031) (lf 4295294987) (lf 101165808402454) (lf 385031)) (node (lf 4228259887) (lf 83569997774872) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573321) (lf 1026920777310011446) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147495) (lf 134703731703882) (lf 8121147495) (lf 8121147495))) (node (node (lf 116558434312338) (lf 9060565044) (lf 792724804620124198) (lf 116558434312338)) (node (lf 12416630936) (lf 1026920777309929512) (lf 12416630936) (lf 12416630936)) (node (lf 15101141145) (lf 8412724206189379584058) (lf 15101141145) (lf 15101141145)) (node (lf 3522841) (lf 6272523563778688778248) (lf 3522841) (lf 3522841))) (node (node (lf 2080595991) (lf 954873081494143048) (lf 1071957877524906022) (lf 2080595991)) (node (lf 46734412161093) (lf 1026915279751774252) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 9150611991234194735176) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 765686710423339016) (lf 3211591) (lf 3211591)))) (node (node (node (lf 319495) (lf 3506557) (lf 6051207677487115059220) (lf 319495)) (node (lf 10920940892388331913224) (lf 6862963498122637312024) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12249124497688531386436) (lf 123151745286196) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1957999) (lf 738667312957390860) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 126453166161960) (lf 6494019608349008805910) (lf 1433759)) (node (lf 16040452263) (lf 8265096191712208519192) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 8043735279319965663286) (lf 14698586323) (lf 14698586323)) (node (lf 2007229) (lf 1103496268921569316) (lf 2007229) (lf 2007229))) (node (node (lf 12282175639) (lf 954863185889493046) (lf 891817190561988670) (lf 12282175639)) (node (lf 103916399583387) (lf 116553870213160) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733373595) (lf 1117002666804314176) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211559) (lf 6124994647185017716744) (lf 3211559) (lf 3211559))) (node (node (lf 8191210140627843104918) (lf 1026932871938015243) (lf 104465953521726) (lf 8191210140627843104918)) (node (lf 125907840311429) (lf 954857684640202796) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076771388835266596) (lf 1035940071595622476) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342673) (lf 7305793433487435923464) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 3490145) (lf 7231790286609372577804) (lf 548883)) (node (lf 15235113123) (lf 1008926169741606923) (lf 8191264204709729747014) (lf 15235113123)) (node (lf 57729259987013) (lf 8265096202707324796972) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143297191) (lf 1008926170412744794) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 900803498022609028) (lf 954846689523597323) (lf 936836693356052500) (lf 900803498022609028)) (node (lf 59926403964941) (lf 1116976278525083672) (lf 59926403964941) (lf 59926403964941)) (node (lf 6376005711) (lf 981901273039798324) (lf 6376005711) (lf 6376005711)) (node (lf 958547) (lf 1103489670777962516) (lf 958547) (lf 958547))) (node (node (lf 14027202705) (lf 1116987273641295883) (lf 8781559988681230073878) (lf 14027202705)) (node (lf 12550824083) (lf 94561490010152) (lf 12550824083) (lf 12550824083)) (node (lf 1827027) (lf 1026922976333267002) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 134703463465030) (lf 3514795) (lf 3514795))) (node (node (lf 10805780629) (lf 1026922976333217803) (lf 792723701350400036) (lf 10805780629)) (node (lf 12819325111) (lf 1008922871206674472) (lf 12819325111) (lf 12819325111)) (node (lf 1576312102422429726) (lf 1035953265466703936) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3375413) (lf 909815094786473992) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3441003) (lf 738678309214519308) (lf 1597587)) (node (lf 125355869642884) (lf 1035953265466703883) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490495625) (lf 9150611975841031946284) (lf 13490495625) (lf 13490495625)) (node (lf 13282196222757368004680) (lf 16442679400) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112711552868493) (lf 83572212711448) (lf 882786897804951572) (lf 112711552868493)) (node (lf 97318390243469) (lf 8043618169236979400728) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 125351439925300) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 134702523695130) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 116557561364532) (lf 828753601236353050) (lf 1220629)) (node (lf 105015777091735) (lf 116553870114856) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040033) (lf 9150503897146556252218) (lf 2040033) (lf 2040033)) (node (lf 3260687) (lf 134703462809670) (lf 3260687) (lf 3260687))) (node (node (lf 837756402512576650) (lf 125353386082368) (lf 828755801064947750) (lf 837756402512576650)) (node (lf 13356277955) (lf 1117018059967332392) (lf 13356277955) (lf 13356277955)) (node (lf 23623114832) (lf 9150539933640156676168) (lf 23623114832) (lf 23623114832)) (node (lf 3277119) (lf 7010510420318724866056) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 828753600296828940) (lf 11074084997)) (node (lf 26940786663461) (lf 83567179005976) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982156300426) (lf 918836583665713204) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315742797) (lf 1103490769484300296) (lf 7315742797) (lf 7315742797))) (node (node (lf 81605370723245044590002182) (lf 109955994943499) (lf 87970997403670) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 8043681219631762702360) (lf 7449468971) (lf 7449468971)) (node (lf 15101206733) (lf 8043681236124437119030) (lf 15101206733) (lf 15101206733)) (node (lf 1693419988264583272) (lf 16442982504) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1237015) (lf 136348770959412) (lf 91270203375654) (lf 1237015)) (node (lf 136351858475160) (lf 102258876825640) (lf 136351858475160) (lf 136351858475160)) (node (lf 1794139) (lf 8486529196882861523002) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 7305541231908302716936) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 1026930672914726919) (lf 792726999885283370) (lf 6375596055)) (node (lf 55531042086981) (lf 819749694476828716) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 8265096220299510841420) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 792708308187611144) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1368199) (lf 83571943735320) (lf 7674521155976508391444) (lf 1368199)) (node (lf 58827831894059) (lf 8043555118842196099096) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510062301387) (lf 136347495432244) (lf 121510062301387) (lf 121510062301387)) (node (lf 1648378493358686254) (lf 134702523580428) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1187857) (lf 94561490010123) (lf 7674611229068567592982) (lf 1187857)) (node (lf 35737416605713) (lf 9150539907251877609496) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728707) (lf 954863183674900534) (lf 1728707) (lf 1728707)) (node (lf 134156258083004) (lf 134702523793446) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 6715326495144419672198) (lf 1035927979182309430) (lf 909835987118014534) (lf 6715326495144419672198)) (node (lf 102816351084699) (lf 7114063912) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 1026932871938015296) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326247) (lf 7674521149379438624776) (lf 3326247) (lf 3326247))) (node (node (lf 123156108132504) (lf 112157300195339) (lf 107764488405060) (lf 123156108132504)) (node (lf 8412634141899923931268) (lf 1116987273641459756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820260036) (lf 8412697198885266473044) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473749) (lf 8781532959386884407304) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 8191020978444014092300) (lf 1138821)) (node (lf 29140078370853) (lf 1035947767908483083) (lf 8781650087062056714310) (lf 29140078370853)) (node (lf 57729259986953) (lf 9150539918246993887276) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857387475110) (lf 1035947768177016922) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 352267) (lf 981868290979348504) (lf 6493992585651732906004) (lf 352267)) (node (lf 59926403915789) (lf 7527091320773662916632) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731147) (lf 116555346772020) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 134700913049622) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 100059182432267) (lf 738678310154043418) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 918828887084204072) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1826967) (lf 7527172404258653405242) (lf 1826967) (lf 1826967)) (node (lf 3227913) (lf 16443179112) (lf 3227913) (lf 3227913))) (node (node (lf 10805780617) (lf 102261695397899) (lf 101166076461092) (lf 10805780617)) (node (lf 12819292319) (lf 1117009263874179112) (lf 12819292319) (lf 12819292319)) (node (lf 15101321423) (lf 136347495776320) (lf 15101321423) (lf 15101321423)) (node (lf 3506485) (lf 6125057697579801018376) (lf 3506485) (lf 3506485)))) (node (node (node (lf 872488965) (lf 3162479) (lf 101165808320524) (lf 872488965)) (node (lf 56628540203047) (lf 1117018061242564708) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033081294923) (lf 100059853537332) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030211084331) (lf 1103466580228128776) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 7527046280383705464964) (lf 94567328481320) (lf 7674755343157132083220) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 837753100688637976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750395977) (lf 136347495776308) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 134701315784742) (lf 2007157) (lf 2007157))) (node (node (lf 5704458261) (lf 119856096297012) (lf 891813891624452122) (lf 5704458261)) (node (lf 100617327796375) (lf 126450682724392) (lf 100617327796375) (lf 100617327796375)) (node (lf 2039961) (lf 8486457139288823463994) (lf 2039961) (lf 2039961)) (node (lf 3211543) (lf 134703731245130) (lf 3211543) (lf 3211543))) (node (node (lf 8043618172539877081226) (lf 126453166161984) (lf 792724800862027814) (lf 8043618172539877081226)) (node (lf 13624729795) (lf 819749693805723692) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 981894677043822664) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408193) (lf 8191102041038283653128) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 882806691430170636) (lf 13221601413)) (node (lf 57727649128487) (lf 981868287690604568) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921925) (lf 1026922976333217844) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315497005) (lf 134699302060040) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433745) (lf 116553870016523) (lf 7305649325995941199894) (lf 1433745)) (node (lf 11879702699) (lf 900803495471939608) (lf 11879702699) (lf 11879702699)) (node (lf 123709085524113) (lf 900819988146356278) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712106168) (lf 1103475378200330276) (lf 16712106168) (lf 16712106168))) (node (node (lf 10256632912558071889926) (lf 900819990092513334) (lf 891809493980594224) (lf 10256632912558071889926)) (node (lf 32439015923739) (lf 981886979388424232) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696389844703002698) (lf 1116994970223198266) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3391773) (lf 828743704423596040) (lf 3391773) (lf 3391773))) (node (node (lf 12819112095) (lf 1035937874786959432) (lf 8781541985277836836906) (lf 12819112095)) (node (lf 125907840311491) (lf 819749697295401004) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 9150539935839179931724) (lf 1876069) (lf 1876069)) (node (lf 3342667) (lf 891813890416492552) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40134926082057) (lf 83571943833624) (lf 7305604288900155785236) (lf 40134926082057)) (node (lf 90068884532267569981440010) (lf 9150359763266782461976) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 1008916274136809524) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958095) (lf 1103492968776024076) (lf 1958095) (lf 1958095))) (node (node (lf 3288473609) (lf 900814492534374444) (lf 7674638250666331865110) (lf 3288473609)) (node (lf 11879686289) (lf 981868288764755992) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 8486484158687564480566) (lf 1744981) (lf 1744981)) (node (lf 1818814) (lf 1103478677137915946) (lf 1818814) (lf 1818814))) (node (node (lf 153933305790472) (lf 102263910039610) (lf 114359947558992) (lf 153933305790472)) (node (lf 846779546229620890) (lf 981894675969933352) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 990912328639266970) (lf 1008922871206674496) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195179) (lf 6125012661583527231496) (lf 3195179) (lf 3195179))) (node (node (lf 1335331) (lf 981901273039798283) (lf 936859785516154954) (lf 1335331)) (node (lf 56629748359235) (lf 8265042159511796252716) (lf 56629748359235) (lf 56629748359235)) (node (lf 1099008066820014244) (lf 8412724220483030745172) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391835) (lf 8781541966586139164680) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3211615) (lf 720657313635139596) (lf 286725)) (node (lf 11476967587) (lf 1035944471588290644) (lf 7674737355146901635140) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 7822338316140471222316) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808136231) (lf 1026937270387376212) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 79791760605869320014209030) (lf 83567178874891) (lf 765699907515662356) (lf 79791760605869320014209030)) (node (lf 837765199746654346) (lf 918817891967991832) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8707800064226900869260) (lf 954875276826345524) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906513073) (lf 1103464382010146836) (lf 15906513073) (lf 15906513073))) (node (node (lf 11879456909) (lf 1008900883591462956) (lf 7453376400973216923670) (lf 11879456909)) (node (lf 3557187619) (lf 9150593950447406153752) (lf 3557187619) (lf 3557187619)) (node (lf 1531287650685190164) (lf 9150611981338590085174) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3227907) (lf 134701583761450) (lf 3227907) (lf 3227907))) (node (node (lf 88520954929289) (lf 954865384644313146) (lf 828755800930730020) (lf 88520954929289)) (node (lf 35738356244535) (lf 1117002666804314152) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 1008926169741606976) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 747685508200841224) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204359) (lf 3408231) (lf 6272568601973985820684) (lf 1204359)) (node (lf 125905692565667) (lf 1117012563684425818) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614661) (lf 9150566939844758159404) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500755017) (lf 1035951066711900256) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1663115) (lf 1026904286984699928) (lf 765693307493105684) (lf 1663115)) (node (lf 11068532859376786243596) (lf 8486322012608304431128) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448519) (lf 119853881704500) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 1103490770423824406) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 109960223064116) (lf 855771900465889306) (lf 14161191059)) (node (lf 65425170161703) (lf 1035922479140667432) (lf 65425170161703) (lf 65425170161703)) (node (lf 14966907031) (lf 8486403096093294919738) (lf 14966907031) (lf 14966907031)) (node (lf 3195149) (lf 1103490773510832196) (lf 3195149) (lf 3195149))) (node (node (lf 3959676955) (lf 109955995140107) (lf 7453376408669798318116) (lf 3959676955)) (node (lf 175926223028272) (lf 1117012562409111592) (lf 175926223028272) (lf 175926223028272)) (node (lf 1827023) (lf 918844282260521032) (lf 1827023) (lf 1827023)) (node (lf 3359035) (lf 7305649318299359805448) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 936836692819181580) (lf 2483134469)) (node (lf 127005875298467) (lf 1117019160754192486) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 1008906378532012084) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261609034) (lf 747672312786239496) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 647185) (lf 102263641554984) (lf 747685509140365334) (lf 647185)) (node (lf 1433647) (lf 981868287690801176) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 900819985864589366) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040053) (lf 134702926397502) (lf 2040053) (lf 2040053))) (node (node (lf 117108257235077) (lf 125353654517812) (lf 101166076919844) (lf 117108257235077)) (node (lf 855785096552431766) (lf 918834384642424872) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14295834777) (lf 8486484160886587736122) (lf 14295834777) (lf 14295834777)) (node (lf 3408153) (lf 720652915320127496) (lf 3408153) (lf 3408153))) (node (node (lf 156132396138508) (lf 954873077803057159) (lf 936849888703545382) (lf 156132396138508)) (node (lf 8338874188302428700867) (lf 954857684640104492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 9150593976835685220424) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 7010528434717234380808) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3416479) (lf 7453376395475658784780) (lf 1105927)) (node (lf 57727649128457) (lf 1116976278524985368) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388872717) (lf 112155286831156) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 1103464381473275916) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302663) (lf 125353654517800) (lf 828753600967917590) (lf 1302663)) (node (lf 12819226795) (lf 8486421091800106762264) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 8412634131997808754742) (lf 6107603027) (lf 6107603027)) (node (lf 208915397509228) (lf 1103489671851704356) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10268893331) (lf 954863182198259719) (lf 114361558630480) (lf 10268893331)) (node (lf 105016045559987) (lf 1116994970222805032) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610379350171) (lf 1026930672914726976) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195173) (lf 8191020976244990836744) (lf 3195173) (lf 3195173))) (node (node (lf 12819095703) (lf 954875276826345483) (lf 8781541988576371720240) (lf 12819095703)) (node (lf 125907571875973) (lf 837764095804915756) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304280644) (lf 8486529206778466173004) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178833) (lf 7305766411889671651336) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286731) (lf 3342687) (lf 6493920523659648335884) (lf 286731)) (node (lf 12013854883) (lf 1117009264881107028) (lf 936856481612562500) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 918828889097732140) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526599) (lf 1117009263874359380) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 900799099506311300) (lf 918817895927611416) (lf 882793497827508244) (lf 900799099506311300)) (node (lf 26941055131685) (lf 1026904284635496472) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1035940071326974004) (lf 1695823) (lf 1695823)) (node (lf 15973613744) (lf 738671711003901972) (lf 15973613744) (lf 15973613744))) (node (node (lf 14026940553) (lf 1035922481624170540) (lf 7674755344256643710998) (lf 14026940553)) (node (lf 12282388643) (lf 1035911484293300248) (lf 12282388643) (lf 12282388643)) (node (lf 14832803989) (lf 954865381221597242) (lf 14832803989) (lf 14832803989)) (node (lf 3318163) (lf 96765278486576) (lf 3318163) (lf 3318163))) (node (node (lf 10268893321) (lf 1008908580172857402) (lf 7010555471708161441828) (lf 10268893321)) (node (lf 96111964126363120197550110) (lf 112157300195368) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 1117012562409111616) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 855771899257929736) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335435) (lf 3342697) (lf 7453160222693544607756) (lf 1335435)) (node (lf 1026915284114751620) (lf 1117015861950873696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512009) (lf 9150593961442522431532) (lf 13490512009) (lf 13490512009)) (node (lf 66527500738601) (lf 9150621013826612281444) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81000834017446539126980612) (lf 1035911486507892760) (lf 936849887495585812) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 7379535382582227583000) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972619) (lf 123152416636980) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 1103512760656707606) (lf 2007267) (lf 2007267))) (node (node (lf 12013756563) (lf 112159514787892) (lf 936836693758705690) (lf 12013756563)) (node (lf 101717107957927) (lf 102258474123304) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040021) (lf 8043699252721969889338) (lf 2040021) (lf 2040021)) (node (lf 3162383) (lf 1103512763743715396) (lf 3162383) (lf 3162383))) (node (node (lf 120407194820755) (lf 116557561364544) (lf 936838889426518052) (lf 120407194820755)) (node (lf 5033730115) (lf 1117015860944044072) (lf 5033730115) (lf 5033730115)) (node (lf 23623114846) (lf 8412670170690432434248) (lf 23623114846) (lf 23623114846)) (node (lf 3522875) (lf 6272640657369000624136) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 828752500785184780) (lf 4630814725)) (node (lf 1035927981061849222) (lf 83566373699608) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221763) (lf 1116992771199516724) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288176132714901618730) (lf 134702523547656) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 385055) (lf 9328656424) (lf 882793497961725974) (lf 385055)) (node (lf 7449485359) (lf 1116976278525181976) (lf 7449485359) (lf 7449485359)) (node (lf 14027448521) (lf 100062672191542) (lf 14027448521) (lf 14027448521)) (node (lf 8121147447) (lf 134704134357072) (lf 8121147447) (lf 8121147447))) (node (node (lf 954846693886673028) (lf 7113965579) (lf 101166211137574) (lf 954846693886673028)) (node (lf 16644513974) (lf 1035927976698888232) (lf 16644513974) (lf 16644513974)) (node (lf 16711950489) (lf 8486511182484352008250) (lf 16711950489) (lf 16711950489)) (node (lf 3162395) (lf 6493884492663606050824) (lf 3162395) (lf 3162395))) (node (node (lf 4228112411) (lf 981894678989979720) (lf 8781541983078813581350) (lf 4228112411)) (node (lf 55530505183301) (lf 1035922479140732972) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181459491) (lf 1035937872572366920) (lf 7181459491) (lf 7181459491)) (node (lf 3227975) (lf 828759097586614280) (lf 3227975) (lf 3227975)))) (node (node (node (lf 581639) (lf 3539325) (lf 6272568606372032331796) (lf 581639)) (node (lf 1400875) (lf 774702703086764056) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386380) (lf 125351036977204) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 61030076833839) (lf 1103473177566429196) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695903) (lf 9329000488) (lf 828755799991205910) (lf 1695903)) (node (lf 16040583343) (lf 8412670144302153367576) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 8265096208204882935862) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 1103503965503078436) (lf 1941725) (lf 1941725))) (node (node (lf 100615985488019) (lf 981884780365135883) (lf 104464342908990) (lf 100615985488019)) (node (lf 105015911276715) (lf 119852807749672) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066955) (lf 954875276826345536) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 828744803935240200) (lf 3227943) (lf 3227943))) (node (node (lf 123705863954585) (lf 1026932874555457612) (lf 891820490707484740) (lf 123705863954585)) (node (lf 125908377182341) (lf 981879282807078956) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304034852) (lf 9150621000632472748108) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3375445) (lf 7453367386077380771848) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3514795) (lf 7305577262904345001996) (lf 548899)) (node (lf 1351717) (lf 1008926172627337306) (lf 8781560015069509140550) (lf 1351717)) (node (lf 40136939708425) (lf 8412670155297269645356) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857387704518) (lf 9150593986731289870426) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 1138699) (lf 954846693215076376) (lf 999887088139354132) (lf 1138699)) (node (lf 26941055082509) (lf 6863008534118911098904) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1008922871206674484) (lf 7449747535) (lf 7449747535)) (node (lf 958515) (lf 1103490770289606676) (lf 958515) (lf 958515))) (node (node (lf 7674638256168252833928) (lf 1116987274916986924) (lf 936831192845123606) (lf 7674638256168252833928)) (node (lf 837769598262853778) (lf 819749693805658152) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728711) (lf 1035930175722225722) (lf 1728711) (lf 1728711)) (node (lf 3383707) (lf 134703731900490) (lf 3383707) (lf 3383707))) (node (node (lf 101715094446217) (lf 1026922978950807610) (lf 8781442902787499622436) (lf 101715094446217)) (node (lf 12819325103) (lf 1026937269984591912) (lf 12819325103) (lf 12819325103)) (node (lf 15101321435) (lf 125351439925312) (lf 15101321435) (lf 15101321435)) (node (lf 3391797) (lf 936836692550746120) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3457387) (lf 747685508469276684) (lf 1597603)) (node (lf 1368103) (lf 1035953267949748324) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 1035922479409578028) (lf 14027399305) (lf 14027399305)) (node (lf 13282128667113555558440) (lf 1103458883646619656) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552835717) (lf 1116976279532273688) (lf 7674737328758622568468) (lf 112711552835717)) (node (lf 103915460010125) (lf 8264979098121896673304) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 1117018059967332404) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 1103489671180615706) (lf 1859763) (lf 1859763))) (node (node (lf 3556941843) (lf 119852807651335) (lf 7453232287984164061210) (lf 3556941843)) (node (lf 101717107859607) (lf 119852807651368) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843353) (lf 8043735281518988918842) (lf 1843353) (lf 1843353)) (node (lf 3293455) (lf 1103512763877933126) (lf 3293455) (lf 3293455))) (node (node (lf 981871590588432522) (lf 125353654517824) (lf 7453250308979743342630) (lf 981871590588432522)) (node (lf 13624713411) (lf 126450951569448) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 8265123239698251857992) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309887) (lf 7231871349203642138632) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 828755799320117260) (lf 13221568645)) (node (lf 22542605918217) (lf 900803493189976088) (lf 22542605918217) (lf 22542605918217)) (node (lf 981896882577490058) (lf 954865381221548084) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315742765) (lf 1103492968507588616) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187979) (lf 109960491499560) (lf 6272631657866327261206) (lf 1187979)) (node (lf 4228243495) (lf 8265042148516679974936) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 8265042165009354391606) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988264583272) (lf 10738425960) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 30238650343447) (lf 837769590141796363) (lf 891806195445710890) (lf 30238650343447)) (node (lf 16644513944) (lf 900822184887795752) (lf 16644513944) (lf 16644513944)) (node (lf 52232909905995) (lf 1026922976736215098) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293467) (lf 5682263782215928414216) (lf 3293467) (lf 3293467))) (node (node (lf 6375858207) (lf 1026930675263766600) (lf 891813892698193962) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 7527091331768779194412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 8412670172889455689804) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 8781442887394336833544) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1630343) (lf 83565568262155) (lf 675621314945531924) (lf 1630343)) (node (lf 58827831861283) (lf 8264916047727113371672) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724082829) (lf 918844280247222324) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958119) (lf 1103486371706159116) (lf 1958119) (lf 1958119))) (node (node (lf 1140957193) (lf 819749693805658123) (lf 8781415873493153955862) (lf 1140957193)) (node (lf 35737416572945) (lf 8265123213309972791320) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728659) (lf 9150539923744552026166) (lf 1728659) (lf 1728659)) (node (lf 16040845503) (lf 1103490771497566246) (lf 16040845503) (lf 16040845503))) (node (node (lf 1253401) (lf 1116992772475125814) (lf 936857584882286662) (lf 1253401)) (node (lf 855787295844221098) (lf 136347495432232) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253867210) (lf 1035940071326974016) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408169) (lf 675614717875765256) (lf 3408169) (lf 3408169))) (node (node (lf 123156108132496) (lf 112159515033676) (lf 936857586492899398) (lf 123156108132496)) (node (lf 8412670170696942895236) (lf 7527172396562072010796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820260004) (lf 8486484175180238897236) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490133) (lf 7453376393276635529224) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 666609717644263436) (lf 1204357)) (node (lf 55528357437477) (lf 1035947770391609434) (lf 1071965570348154950) (lf 55528357437477)) (node (lf 57729796874309) (lf 8265123224305089069100) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071983720075411622) (lf 9150621008329054142554) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 614411) (lf 1008889885857349639) (lf 828753600833699860) (lf 614411)) (node (lf 11068262641749675245580) (lf 7822239225953552613400) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989319) (lf 1117009263874179124) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 1103472078725873686) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 100064886702132) (lf 747685509408800794) (lf 1812127763)) (node (lf 1387172460461588500) (lf 954857684640038952) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1630359) (lf 7822320309438543102010) (lf 1630359) (lf 1630359)) (node (lf 3260681) (lf 12349038696) (lf 3260681) (lf 3260681))) (node (node (lf 12416458905) (lf 102263910383674) (lf 1071957877390688292) (lf 12416458905)) (node (lf 860289795624386718) (lf 1008926169741606952) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321375) (lf 7822338331533634011208) (lf 15101321375) (lf 15101321375)) (node (lf 3522869) (lf 6272631650169745866760) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 855771899526365196) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 126452897759334) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829174317131) (lf 900819985864507444) (lf 58829174317131) (lf 58829174317131)) (node (lf 59930565173323) (lf 87970057986056) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 918828891648401546) (lf 9060122664) (lf 909808495569223700) (lf 918828891648401546)) (node (lf 8707655931444491223180) (lf 9150422813661565763608) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750363153) (lf 837769590544482358) (lf 53331750363153) (lf 53331750363153)) (node (lf 991349) (lf 134701584220202) (lf 991349) (lf 991349))) (node (node (lf 46732801155093) (lf 123154362794036) (lf 101165405372442) (lf 46732801155093)) (node (lf 105015642742935) (lf 7113965608) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101239497) (lf 954865382698156090) (lf 15101239497) (lf 15101239497)) (node (lf 3227927) (lf 1103512764146368586) (lf 3227927) (lf 3227927))) (node (node (lf 1812111373) (lf 9060565056) (lf 855785095410728998) (lf 1812111373)) (node (lf 14161600707) (lf 837764092583641132) (lf 14161600707) (lf 14161600707)) (node (lf 15101305041) (lf 9150566955237920948296) (lf 15101305041) (lf 15101305041)) (node (lf 3440961) (lf 747672311913824264) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 891813890684928012) (lf 11074183301)) (node (lf 57727112241161) (lf 1008889885857480728) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162635) (lf 1035930175722176564) (lf 59928820162635) (lf 59928820162635)) (node (lf 13429720636300764741676) (lf 1103512759717183496) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1695889) (lf 119856096297000) (lf 7453223278585886048278) (lf 1695889)) (node (lf 11879702695) (lf 9150485864056349065240) (lf 11879702695) (lf 11879702695)) (node (lf 14027399313) (lf 9150485880549023481910) (lf 14027399313) (lf 14027399313)) (node (lf 1007723) (lf 1103478676735262756) (lf 1007723) (lf 1007723))) (node (node (lf 10256632915856673923078) (lf 900819985864507403) (lf 96767761514544) (lf 10256632915856673923078)) (node (lf 11585104751532957909034) (lf 1008908577555300392) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844703002650) (lf 918844280247222336) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3440925) (lf 7231790284410349322248) (lf 3440925) (lf 3440925))) (node (node (lf 14966595743) (lf 109960223342664) (lf 909820590197129258) (lf 14966595743)) (node (lf 125908377182403) (lf 9150404810258172526636) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930430971973) (lf 8265123241897275113548) (lf 59930430971973) (lf 59930430971973)) (node (lf 3391821) (lf 909828288926007304) (lf 3391821) (lf 3391821)))) (node (node (node (lf 79790579942186610048679940) (lf 83572212269080) (lf 7453178241490100633620) (lf 79790579942186610048679940)) (node (lf 102816082665643) (lf 819738698689445912) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510062301325) (lf 1026930672914726964) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958063) (lf 1103496267310956556) (lf 1958063) (lf 1958063))) (node (node (lf 5435957257) (lf 900814492802809900) (lf 936849887629803542) (lf 5435957257)) (node (lf 97318457409680) (lf 9150566928849641881624) (lf 97318457409680) (lf 97318457409680)) (node (lf 46734814781461) (lf 9150566945342316298294) (lf 46734814781461) (lf 46734814781461)) (node (lf 15973728446) (lf 134702523826218) (lf 15973728446) (lf 15973728446))) (node (node (lf 153933305774088) (lf 900822189115768890) (lf 6494001601647080685604) (lf 153933305774088)) (node (lf 855786745484361882) (lf 1008916274136809512) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 1026937269984591936) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244331) (lf 828747002958528520) (lf 3244331) (lf 3244331))) (node (node (lf 2617548835) (lf 981901276328181844) (lf 111063023288394) (lf 2617548835)) (node (lf 12027628456416746422278) (lf 8412616112101741101100) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1892455) (lf 8486511196778003169364) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 936823496263729160) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548869) (lf 3244383) (lf 6051198665889813790732) (lf 548869)) (node (lf 12013838499) (lf 116555346771979) (lf 891820485338775620) (lf 12013838499)) (node (lf 15503794375) (lf 8265060173910305767468) (lf 15503794375) (lf 15503794375)) (node (lf 108203214782563847118798918) (lf 9150611997831264501844) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 84122371432581) (lf 83572212367384) (lf 792721505279934484) (lf 84122371432581)) (node (lf 837764100167843978) (lf 954846689523826712) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898132620) (lf 981896874993221684) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15973843152) (lf 134700913033236) (lf 15973843152) (lf 15973843152))) (node (node (lf 14026940557) (lf 1026915279751708683) (lf 7674737329858134196246) (lf 14026940557)) (node (lf 3557187603) (lf 8486529178191163850776) (lf 3557187603) (lf 3557187603)) (node (lf 14295916741) (lf 9150620988537844842550) (lf 14295916741) (lf 14295916741)) (node (lf 3252619) (lf 134702523875376) (lf 3252619) (lf 3252619))) (node (node (lf 101715631349911) (lf 954865381221548043) (lf 7453250307880231714852) (lf 101715631349911)) (node (lf 35738356244527) (lf 954875276826345512) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305037) (lf 1026940568519524416) (lf 15101305037) (lf 15101305037)) (node (lf 3506477) (lf 765699906710355976) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335431) (lf 3424615) (lf 6493929530858903093260) (lf 1335431)) (node (lf 125905692565637) (lf 1026943869403299936) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 8412724198492798189612) (lf 13490512069) (lf 13490512069)) (node (lf 66527500754985) (lf 9150621011627589025888) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1155085) (lf 1026904284635267083) (lf 792714905257377812) (lf 1155085)) (node (lf 97318390292645) (lf 819738702179123224) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 1117012562409111604) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 1103496267982045206) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 109955995041803) (lf 882793498230161434) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 94565113888808) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122059885166742) (lf 900822187169611834) (lf 122059885166742) (lf 122059885166742)) (node (lf 3244301) (lf 1103496271069052996) (lf 3244301) (lf 3244301))) (node (node (lf 6107160603) (lf 109960491499584) (lf 7674737337554715590692) (lf 6107160603)) (node (lf 21475369008) (lf 1026943867054456872) (lf 21475369008) (lf 21475369008)) (node (lf 1826975) (lf 9150503904843137646664) (lf 1826975) (lf 1826975)) (node (lf 3391803) (lf 7674584199774221926408) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 87970326315020) (lf 4630618117)) (node (lf 127005875364007) (lf 136347495776267) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 1026920777309929524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261609002) (lf 1103473177297993736) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 253963) (lf 102263909990440) (lf 765699907649880086) (lf 253963)) (node (lf 3288719403) (lf 1008889885857677336) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 918834384642506806) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007269) (lf 134703329050692) (lf 2007269) (lf 2007269))) (node (node (lf 83572884127876) (lf 126450682724363) (lf 891802896910827556) (lf 83572884127876)) (node (lf 855784546461073558) (lf 954863182198259752) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711852185) (lf 981886980462428218) (lf 16711852185) (lf 16711852185)) (node (lf 3424537) (lf 6051162634893771505672) (lf 3424537) (lf 3424537))) (node (node (lf 19059081228) (lf 954873081225707592) (lf 999900283486847014) (lf 19059081228)) (node (lf 1613893) (lf 981879282806980652) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 8486529204579442917448) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 7231889363602151653384) (lf 3195205) (lf 3195205)))) (node (node (node (lf 73735) (lf 3441021) (lf 8781541968785162420236) (lf 73735)) (node (lf 10920940892388331929636) (lf 774702702281457688) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 59928820162573) (lf 116553870213172) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676909) (lf 134700912967692) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433735) (lf 126450682626055) (lf 7674593214670058078230) (lf 1433735)) (node (lf 16040452267) (lf 9150503878454858579992) (lf 16040452267) (lf 16040452267)) (node (lf 6107586627) (lf 918834386655871030) (lf 6107586627) (lf 6107586627)) (node (lf 2007277) (lf 1103490771363348516) (lf 2007277) (lf 2007277))) (node (node (lf 100615985504407) (lf 954863185621057590) (lf 12349341800) (lf 100615985504407)) (node (lf 105016045559979) (lf 109955995140136) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510733439179) (lf 1035937872303685696) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227941) (lf 666607518621007880) (lf 3227941) (lf 3227941))) (node (node (lf 14966579351) (lf 981896878281670732) (lf 1071953475720249392) (lf 14966579351)) (node (lf 125908377247941) (lf 9150422824656682041388) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280612) (lf 1026932872340865100) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211601) (lf 7453340364479616499720) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548875) (lf 3408225) (lf 828743704692031500) (lf 548875)) (node (lf 15235080355) (lf 1117009263874179083) (lf 999906876395864132) (lf 15235080355)) (node (lf 1646665) (lf 9150503889449974857772) (lf 1646665) (lf 1646665)) (node (lf 131407143526567) (lf 8412724223781565628506) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 900803497552822404) (lf 918817896196046872) (lf 891800697082265620) (lf 900803497552822404)) (node (lf 26941055131661) (lf 1035911484024455192) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 112157300195380) (lf 5436465227) (lf 5436465227)) (node (lf 15839396016) (lf 134702523645972) (lf 15839396016) (lf 15839396016))) (node (node (lf 11879587985) (lf 94565113888779) (lf 8191264178321450680342) (lf 11879587985)) (node (lf 12282388627) (lf 9150620972045170425880) (lf 12282388627) (lf 12282388627)) (node (lf 14295802005) (lf 981886979388473402) (lf 14295802005) (lf 14295802005)) (node (lf 3350935) (lf 134702926594110) (lf 3350935) (lf 3350935))) (node (node (lf 12416393367) (lf 1008908577555300363) (lf 7305703376888051138596) (lf 12416393367)) (node (lf 11732412989545260630046) (lf 1117004865827602472) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034767) (lf 123152416636992) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244337) (lf 882793497022201864) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3359083) (lf 7674521151578461880332) (lf 1597579)) (node (lf 125355399856260) (lf 1117015862219309152) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027399365) (lf 8486529189186280128556) (lf 14027399365) (lf 14027399365)) (node (lf 57731139051561) (lf 1117018059967381604) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 95117487743109) (lf 83571944275992) (lf 101165002719252) (lf 95117487743109)) (node (lf 95119232770189) (lf 7527109335172172431384) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1117015860944044084) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 134700913082394) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 116557292929076) (lf 87971265839130) (lf 14161240211)) (node (lf 101717107957911) (lf 4295393320) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745049) (lf 8265060181606887161914) (lf 1745049) (lf 1745049)) (node (lf 3211535) (lf 1103492972668338246) (lf 3211535) (lf 3211535))) (node (node (lf 120409073901723) (lf 119852807749643) (lf 8781587017975575740452) (lf 120409073901723)) (node (lf 5033746499) (lf 1035953265466703912) (lf 5033746499) (lf 5033746499)) (node (lf 193520556818512) (lf 8486457146985404858440) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211583) (lf 6494001586253917896712) (lf 3211583) (lf 3211583)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 7453223273088327909388) (lf 9463472261)) (node (lf 1035927981531652230) (lf 819738698689347608) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8043708269824413548682) (lf 102258876825652) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 1103489669972656136) (lf 1941613) (lf 1941613))) (node (node (lf 647199) (lf 109955994943495) (lf 891800697216483350) (lf 647199)) (node (lf 3154468903) (lf 7527172385566955733016) (lf 3154468903) (lf 3154468903)) (node (lf 15101206735) (lf 1116992771199598646) (lf 15101206735) (lf 15101206735)) (node (lf 7986798647) (lf 134705073881182) (lf 7986798647) (lf 7986798647))) (node (node (lf 116558232961156) (lf 9329000500) (lf 891803996422455334) (lf 116558232961156)) (node (lf 136351858475160) (lf 100062672109608) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711753881) (lf 1008908578226700346) (lf 16711753881) (lf 16711753881)) (node (lf 3195163) (lf 828739306377019400) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 981894679258415176) (lf 8781587019075087368230) (lf 6375596059)) (node (lf 55531042054213) (lf 94565113954348) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 9150620998433449492552) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 7010555456314998652936) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122439) (lf 3383707) (lf 6493929535256949604372) (lf 1122439)) (node (lf 58826892337187) (lf 7379472332187444281368) (lf 58826892337187) (lf 58826892337187)) (node (lf 12249124496039062568972) (lf 126450682822708) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13503516619794991923246) (lf 1103475376589717516) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695919) (lf 136348502523944) (lf 7305676347593705472022) (lf 1695919)) (node (lf 1450033) (lf 8486457120597125791768) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 8412670160794827784246) (lf 14295916691) (lf 14295916691)) (node (lf 1941693) (lf 134701181108260) (lf 1941693) (lf 1941693))) (node (node (lf 12282159251) (lf 1008906381149601846) (lf 891820489096872004) (lf 12282159251)) (node (lf 105015911276699) (lf 125351036977192) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 981896874993221696) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 7010438362724686807048) (lf 3260711) (lf 3260711))) (node (node (lf 88521290481808) (lf 1035940071326973963) (lf 909834889216999492) (lf 88521290481808)) (node (lf 8412670172896167502018) (lf 1026915279751872556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497681061) (lf 1117004865827848268) (lf 130307497681061) (lf 130307497681061)) (node (lf 3391829) (lf 7674728314962298044424) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 7453151215494289850380) (lf 77978150488493595035746308)) (node (lf 29139809902627) (lf 1026940571136852058) (lf 936857581124190278) (lf 29139809902627)) (node (lf 57729796874311) (lf 8486457131592242069548) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857387704486) (lf 8486529214475047567450) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 106507) (lf 981868287690473479) (lf 87970863185940) (lf 106507)) (node (lf 59926672416805) (lf 819738699360550936) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302214727) (lf 1026937269984591924) (lf 5302214727) (lf 5302214727)) (node (lf 1007735) (lf 1103492969312894996) (lf 1007735) (lf 1007735))) (node (node (lf 1204243) (lf 100059182432263) (lf 8781587010278994346006) (lf 1204243)) (node (lf 1387172460461703204) (lf 837764092583575592) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1728663) (lf 102261695447098) (lf 1728663) (lf 1728663)) (node (lf 3178761) (lf 134704134553680) (lf 3178761) (lf 3178761))) (node (node (lf 12416393365) (lf 1035930175722176523) (lf 891813892295540772) (lf 12416393365)) (node (lf 12819325087) (lf 1035944469373550632) (lf 12819325087) (lf 12819325087)) (node (lf 15101321435) (lf 1117018059967332416) (lf 15101321435) (lf 15101321435)) (node (lf 3424565) (lf 87970057879560) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3506539) (lf 765699906978791436) (lf 7158066364012550996100)) (node (lf 56627600613411) (lf 125351439925259) (lf 56627600613411) (lf 56627600613411)) (node (lf 936859236700815496) (lf 9150620983040286703660) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282196222757233557544) (lf 1103463281693196296) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 774698310208405636) (lf 1116976279800709144) (lf 8191246162823429537812) (lf 774698310208405636)) (node (lf 130303739076749) (lf 8412553050711841521688) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 126450951569460) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 1103490770692259866) (lf 1728691) (lf 1728691))) (node (node (lf 5704425491) (lf 119855827861556) (lf 765696606027989018) (lf 5704425491)) (node (lf 105015642841255) (lf 123151745187880) (lf 105015642841255) (lf 105015642841255)) (node (lf 2040009) (lf 8265096210403906191418) (lf 2040009) (lf 2040009)) (node (lf 3326223) (lf 1103496271471706186) (lf 3326223) (lf 3326223))) (node (node (lf 981886983952621706) (lf 126452897726528) (lf 765703203097755686) (lf 981886983952621706)) (node (lf 14161584323) (lf 1117019159478976552) (lf 14161584323) (lf 14161584323)) (node (lf 15101321425) (lf 8412697192288196706376) (lf 15101321425) (lf 15101321425)) (node (lf 3350935) (lf 7305658325498614562824) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3473785) (lf 765688909446594572) (lf 10000375941)) (node (lf 57727112241189) (lf 918817891967893528) (lf 57727112241189) (lf 57727112241189)) (node (lf 981897982089117834) (lf 981886979388424244) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315693645) (lf 1103496267042521096) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187975) (lf 112159514787880) (lf 6493992586751244533782) (lf 1187975)) (node (lf 7449468967) (lf 8412616101106624823320) (lf 7449468967) (lf 7449468967)) (node (lf 14027432081) (lf 8412616117599299239990) (lf 14027432081) (lf 14027432081)) (node (lf 206716307161204) (lf 134706147623022) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 84022336846697872777953286) (lf 100064618348598) (lf 909820593955225642) (lf 84022336846697872777953286)) (node (lf 1531963) (lf 918836583665713192) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 9150611983537613340730) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 720657313366704136) (lf 3326235) (lf 3326235))) (node (node (lf 10805829787) (lf 1026930672914726923) (lf 101166479114282) (lf 10805829787)) (node (lf 125907571876035) (lf 7822239236948668891180) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 8486457149184428113996) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 855785093397463048) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 83572212170776) (lf 720660612706942996) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 8412490000317058220056) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 954873077803057204) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 1103489670241091596) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 837764098019508268) (lf 7305703369191469744150) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 8412697165899917639704) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 8265123229802647207990) (lf 14698569923) (lf 14698569923)) (node (lf 1949918) (lf 134701315325990) (lf 1949918) (lf 1949918))) (node (node (lf 13745439023113) (lf 102263641604154) (lf 108862389420102) (lf 13745439023113)) (node (lf 855787295844221082) (lf 918844280247222312) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253867162) (lf 1117004865827602496) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522857) (lf 720660611901636616) (lf 3522857) (lf 3522857))) (node (node (lf 1008894837821472912) (lf 1117004865827602443) (lf 108864000032838) (lf 1008894837821472912)) (node (lf 8412670172895966150788) (lf 7822320301741961707564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099004218327990436) (lf 981901274113589332) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539285) (lf 7674737322161552801800) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 8781316788803793485836) (lf 1335429)) (node (lf 55528894308389) (lf 119853881704459) (lf 8191291228506517274698) (lf 55528894308389)) (node (lf 44535120437257) (lf 8412697176895033917484) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755045) (lf 1117012562409242714) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155211) (lf 1008889888475185176) (lf 7305658332095684329492) (lf 1155211)) (node (lf 11068532859376786292772) (lf 8043600154838469885976) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731143) (lf 1008926169741606964) (lf 7449731143) (lf 7449731143)) (node (lf 1007715) (lf 134702523662358) (lf 1007715) (lf 1007715))) (node (node (lf 10134659219) (lf 102263909990452) (lf 765699907918315546) (lf 10134659219)) (node (lf 1499191) (lf 981879282806915112) (lf 1499191) (lf 1499191)) (node (lf 14967005383) (lf 8043681238323460374586) (lf 14967005383) (lf 14967005383)) (node (lf 3293449) (lf 1103489673596534846) (lf 3293449) (lf 3293449))) (node (node (lf 12416393353) (lf 1116994970222805003) (lf 7305793448880598712356) (lf 12416393353)) (node (lf 175926223028272) (lf 1026940568519524392) (lf 175926223028272) (lf 175926223028272)) (node (lf 1827035) (lf 8043699260418551283784) (lf 1827035) (lf 1827035)) (node (lf 3359031) (lf 6493992579054663139336) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3309935) (lf 882793497290637324) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 126450951569419) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979623499) (lf 918834384642424884) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930565173291) (lf 134700912934920) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 918828891447050372) (lf 3489988619) (lf 936830093333495828) (lf 918828891447050372)) (node (lf 8707709976289488486540) (lf 900803493190172696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553310987325458780586000) (lf 8264979114614571089974) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958565) (lf 134701986873392) (lf 958565) (lf 958565))) (node (node (lf 3556941829) (lf 123154631229492) (lf 882790196339834906) (lf 3556941829)) (node (lf 855785096552530086) (lf 136347495333928) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16711950549) (lf 9150539925943575281722) (lf 16711950549) (lf 16711950549)) (node (lf 3277079) (lf 134704133898320) (lf 3277079) (lf 3277079))) (node (node (lf 156132396138508) (lf 136348502523968) (lf 882806693175001126) (lf 156132396138508)) (node (lf 15235342531) (lf 94562295382060) (lf 15235342531) (lf 15235342531)) (node (lf 15101304993) (lf 8412724213885960978504) (lf 15101304993) (lf 15101304993)) (node (lf 3506497) (lf 8781397851398063046664) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 909828289194442764) (lf 13221666949)) (node (lf 26940786647049) (lf 1026904284635398168) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921869) (lf 102261695397940) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941733) (lf 666609718516678668) (lf 1941733) (lf 1941733))) (node (node (lf 1302667) (lf 123154362794024) (lf 7674584207470803320854) (lf 1302667)) (node (lf 12819243183) (lf 7822338305145354944536) (lf 12819243183) (lf 12819243183)) (node (lf 15101206673) (lf 7822338321638029361206) (lf 15101206673) (lf 15101206673)) (node (lf 1007707) (lf 134702523777060) (lf 1007707) (lf 1007707))) (node (node (lf 10256632915856606773254) (lf 900819990360948790) (lf 107764488863812) (lf 10256632915856606773254)) (node (lf 11585104751532957909018) (lf 1026922976333217832) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696389844702937114) (lf 954873077803057216) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3473693) (lf 7305577260705321746440) (lf 3473693) (lf 3473693))) (node (node (lf 10671579287) (lf 109958276907019) (lf 891813893100847152) (lf 10671579287)) (node (lf 117111747322053) (lf 837764092986343468) (lf 117111747322053) (lf 117111747322053)) (node (lf 59930430971941) (lf 981896876067078220) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440973) (lf 936849886690279432) (lf 3440973) (lf 3440973)))) (node (node (node (lf 79791760533807327459983364) (lf 837753097467133963) (lf 7674539170375017906196) (lf 79791760533807327459983364)) (node (lf 102815948431523) (lf 837753097467363352) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793800333) (lf 1035937872303685684) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 1103503963892465676) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 918828887084204043) (lf 101165136936982) (lf 5436219409)) (node (lf 1466419) (lf 8412724187497681911832) (lf 1466419) (lf 1466419)) (node (lf 1531287650685304900) (lf 1008906379203444790) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3162371) (lf 1103489672254357546) (lf 3162371) (lf 3162371))) (node (node (lf 84122774184073) (lf 900822189384204346) (lf 828753601907441700) (lf 84122774184073)) (node (lf 12685107373) (lf 1026930672914726952) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 1035944469373550656) (lf 15101305051) (lf 15101305051)) (node (lf 3309867) (lf 7010456377123196321800) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 1008922873824018516) (lf 114361558171728) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 8486403088396713525292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616135) (lf 1008922871877861460) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473755) (lf 1071931485487693832) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p39991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x73404c9382a70f037407782fca70b0c8c96f5383823a4e061919300a6ff1164260537d807602b239ac0d30e6a4dee405883f0ce54da607d849726d14dde2478067075e4dda9bcc06726ef10641ff537581f6127430193688e631cc4069537390ba1f9426047318e621c6c04047378e6e034a9b8c0d901d60bf29b7c643088d4db60ba81f2a6d71c6c3f4536984ca106c383c0670e0d4d9e39680d2a6cb0d6432185571a8d4b5e96b823e908f219442386aaa6c701749b0c197028d4d7e0338255007e01f29aec71b0f1d4c360338041084201fa96fc067261a202c3b8823d0022001496f530d80ce1c7c3a0930ca60b4c1412047b3907a1eca9adc28b05f94b9e00b80d325ce1c0a3bfc80b0efd4d6610282be8fa71edc3e952fda5fa034a157c059055e0814114472f8e5e034a9abc2e10d0d4d569a283a6a6a7041417e52f784064bda9a8c71b0e4d4d3e08e815684ef0d6413b52cd80e64b329a6c09b04ed4d2e17883a68f4f21943d353498fd61edc39547298efe202c3945347820a0acc17e52e1813e041415992e0a68b214c3de5343a6822a4409d8c9aa68304e40a08af08e17202c38546d58daa4cfe372885110ca218a99ec1890a4d1c4e38987f4a59b0b74966533ba4fe16b23fdc8650ff51e9636686d5064e096c1cf47158e2a1e92429c85510a54ce639a80d28fdf21943f753378d860c0c18c533586060c5a999c5c72663187c918408982120614044532f895203c2996c49d0f151c3e080870ea657080c11453258d864c92994c07103ca0ccc0b9532586064c923bdc0d325ce1dea3bcc85d0ef14c9e426876c8e37213438d531b80d6096498d415980d20562980c06926014c9618b92ad06bd4c8e43787a4a643044498fc5c103ed1e36361831725721b52392c78d0e494c763bd878d8f1a0bda98dc03d00f94c6642f87248f171e2c17b52358d561b9491a8844a62f1dac988c85f0ef54c16982876ca5ff01ac98852fd8e5a2174391476981ee0a5417b470f813e4bf2386c7d301a61c3c39b47018ed21dc4380870d0e2e1f4497f47cd8e62034a383c0d30e5a1cc438087070e2e1f3497fd2ff01014c5606983ff0e624c4e42687cca623080411f530f875e1012986c07d0006055a985c7250f1b217c3c65309814a4c1e25180f0a6074c0c069473d909a1cf2982c84d0e614c0e399926502ad4c0606987310e0e1cf40af47918e1a1e4297fc00707fd4b4604f92d08e73217439c52fd809e02da97dc6430aae2e8a972c06925c94be603e92d381a64b4c38b52f785d24bd6039833104911d4e41e8752a5b74b6c3b452f38396055a978c2e906854bbe42e8768a5db01bc044474f90be1d3a3e4c85d0f914bae06987310e0e1f341fe52e981a61d3c973c85f0e5d4b9608e92e381a61cc4383873d02b14b8602c80b68e7f1cfc41e876ea5bf055c03e92dd8e724b6e42e87168467028c119525b814a496a96cc70d0ee120c64328830a5af1dc4069870d0e6908ce1728284845708ac00f8232836f02840db52d5840208f23c5c0d30f164b4e42e872ca5a3015c05b52cf80e60ba4966c2030491023e037808ea597143c0a652c980e60ba4101824aa58f0084962c035045110c602a843090c3218437241bb814206ea961c6750df14ab695687a4a583083410786b88e271c4c42c52bf82d60d0a95ec6cb0c4a1b4a95dc1a903814a5e94b87a4a57321443cac8650f291c4642987110f7a0e7a95bc2ef073d4ad608881f4a55f1b942d792af10c51ee610480368e2b1c543dc83a0a5671ee43cfc86f0f3d4ac62d587ef255f219440747978f2e0e8438887bca55b21bc3c952ab86324976372925d0f2d4aa625b86868daf1af436b52a78b061bca952c6610de54a8e1808239064d212642486aaa543135c345529f8eba1fc642a87f08ff31fe44378758a53b05f43a4c7130e914a6e3f6929990de1fe294bc86f109d4a5608782fca527157435587fd10aa2122948c37706f20c44141528fa5121ae2946c75d251721543cb5289806200cc2ec528784260b9c141528585ca0a02941c2e305054a062c4866507ce120293fc85310aa204293ec01d00660fc293dc207040a0dea93cc37706f649de051820505ca0a0a156c205055a0a0228fc5250a3e04c293ac06f02160222939c0a509560eec22b5271823e051a937c147006208ba936c2f70ed221743c5526b86fe0dea934c0dd01da07c2933c7cf24cb20f439f526381460dec4c4526181c603a401b525f8dca207492ec85510cd082610382090d71496e2568456a4b306742a85257830a07ba92ac6870d1e0b84929c4b501e149462c38486a49f04240ec818503e14936084806f03320222925c10900de066c219808aa493064c2a852478b0e122a0fcc0d701ca07d20f9c1f901b207ca68ccbf306fe3462922c0eb03e9490e037810b011948f605283b5247949062528075084a0ecc206443180de0434218808ca47f01bc0868431011548f623884a3089d48ee372839f10c621943dd52398dbe10fc32992378ab61b943fc923590de2182919c2e7050948c635e86d50bce214440dc865103548be2c386f2a45b1b7c21f856089b7184c91044cb8996136c078522b825e06d2914c6bd0c621b62913c6bd0d9a1b5a912c4ed09de00da911c6bd0dae1a7418b522184160b8c12842678472099a369c6bd0da5) (ReplayFast.packedGroup 6 0x4d3e191934f0e7e08f2a17c3b907e150b6252840ca85719ec37b542989ca156aa13c07103ca03c2a12c2df05f9508e2cc86faa843079c0b9541f83164ca400e92eca83b079416f833307394fc602893f0a837062c93a53b980e24ee2a0cc6850de5505e07784e0a82b154c0d554138b7607d2a08c5890de5503e16f81e92751494e0f49252a6d307fc13c9369044550361d583fca797079403893caa8170ce435c540985921804337525385da494aa03c30306b95016219808ea80700d41175401862e4ffe3ca93fd8f760e7a00bd265002d4fee25284e0856f0adc15a86f2a7f300d41f953f7902a1cdc38b87d301024fd600383fca7e71bbc347526d85921804936823e8d571eb435553f1832a4bb29f1d3e307394fbe3be81cb023a4c129f6c02704510d6e1ad9234a7d7082411853e9a5b64e6a9f3c7090f254f9602992eca7c70bb437b53e187560ffa9efc28b016d4f760e5811d02b14f6e26c868ea7b30bb415ec4b301e10ae615e86ef05714f5e268868e885710ac9d8531d858e4c729ead25f0bd54f4e0188230a7a30d5c1ce53cf820e11ec05d53bb87660fd29d5c11103e14e2616381ff263b4c7413c53838dca4df63e083a087730ee41db86b8a6f3166437b5375864e4dbe3cf8792a6d31d9c3be536782221382992c76f24ca057a987c107016d1ebe98887aea60b1cf40af52fd823a057a3dac1d50f694b5e2508672a4df025c97e526380d64b5a437c06b260921b604e936890d70b249ba470180da1c023b6c06b0ed909de04d827690d303f49c44867813a4dba432c4a10b25217e16a938290bb126498748558142498a426c05d24dd212e03a93aa909312449bc4843812e4df2420c6e126490206033808080fb019c03e408380ce020a03fc06700fd021603380848c9b1b7432646498dba1922325c6dd0c95191e36e86468c8b1b74322455f8dbe157a2adc6df0ab517a635f85e88bd71afc2f5423d80d608f2056c097015909e604d8278835702640d5440180da10021ffc06d07fd111604e844487fb01b41fe440580da1012201c06d0805090e0358242847f01ac11f424180d609020afc06902bd056e034815a82bb01a40ae415780d2055a221c09d08850c6e361831a86331b0c18c431d8d860c72282c6c10a09140e36085028a031b0428043178d860c5a13dc09b04f5111e04e844686bb1b841ae45618dbe15822aec6df0ab90d8e370836286c31b841b0435f8dc20d7a36cc6bd0db113fe36084fe8bdb1afc2f645e58d7e17922f3c6bf0bcd20fe0c393ba90772154424482790aa209a3d1c8550f451d1e42a8746903b215440e483590ca212a3eec8650fb91d6e432875a8e0b21343824767909a1d9a40ac85d26cd1bfe42e86fe8f87217441d47c18f861f023d6c7c30f591e763e1879c8f131f0c3c447778f861dda3b1c7c30ec51d2e3e1874a902720544094801902a20023fac8150fe91f8e40a87e28ec320543b0482f908620d2414c84310511f8642187e0903f210c40f470990de1c223dbc86f105d19763db865c907b1edc420482d8f6e20b2406c7b710191fae3db87ea9017202c41f482b901620aa404c83d10111c0e42f87028f8f217c3e3476590be1d92372c86d0dc9218e43586e49097218c372484590d21b9241cc8670dc91aae42586aa8e132114355465d9072197200bc709002d1c1638280168e071c0c00b46ff8dfe005a1c6c359039a0b441c6539b80d64e6a979c11d00d24bca9e6c101009e4bb299ac6c326694a1e0519286a507028c941528581464a12156c0a30559113e052844e817f027c05f40bb813e02ea2fac6c70be9136e03984da849301cc1244451814a114222ac0a508a909460398250849b01cc126424b80e6092a127c073049d0a2605182888503028c140428381460a0a142c0a305090a1e0518286881b01d4206417380e205ca045c06f0115024603780908173027c05c40b7813e02da05ec09f017917ce36385f28bf71b1c2fd45f78d8e17da2fcc6c70bf114463648510811b01bc04646db8d8a1b6a915c0a1245506d605081b4836702840d941b9814206e2921c0532485492e02a924aa44301cc91053cb85da4cba9e4c07103b2061c0b953c78f321e164218784a63703ec98d53c583b207ba9e1c07103b206140b953c18cd20aea821d043037a4242044c07103b20614044534f839a01ac191934ea5ab17040f947b582be1d041c787b190161ed23b6c2d5039a0d6496a838f0eda21343d847db8f6e1f6a93ac05324e91dc626884808e9b21743a6470b802e1c2c3b853bf8142078c9d453bd843e48c29ddc07303b20cd40b953b983b203c29dbc03507ed4ed6101822ea62b105c98a53b38ef609ea919c0a3246548fe02a923ea76301bc029808c8ab3156491a53af820607ba399c4a70d15034e39980d2a75b014c92653ab8226129407853a982264e9e25380f0a5fb4bf4056408982e600740444093831a024a9d2c4b30a4d4e8e1d792eaa743026c98053738f921c5a396c0d326e61cb29cfc7c30f820e9a9cec74f0f954b2e02f92caa6df0ebc9b75305a60a034a9cdc2cf25a94e663e587d590be1f529cbc0a305b603c2229c0a508a54e5608781eea727019c069872d10ba1c5c040800525ad4e4617d80f0a71f043c0f84457814a115a9c6c07305ba03c29c5c4b70d1d4e2620f84bea707)) (q (ReplayFast.packedGroup 6 0x56ae34d869d2a9d56a62788575296e149aad3c3cd0c561792ad2c1db29b513f635284fd0bd5568e2e785f2ab431f8c41054af8bea17cc03094aeab3f0f5c1f28036ab3b1b0cab0559b9f6246fc20a91c0ab3346cc8e186432395565e11c91c8ab2b173c2038618ab2720e49458316a5b74b6c04055918dba2672ac7c6750d0d563635e9472ab171b3c2e59234ab130e0c961558787061be2ac2c02d0491560ea6f85acaabf161caaf55818fea13faaadc65b2ab5447e2bf911eaaff21443ca9336aafb0e0ca11555f8cc2557aabdc3192af31e7442d86d6aaef194c4885575813e006c051802d045e0b02ab9c09f01460afc15c86672a6555c62f3956f903e1e62ab6c30102720c62ab5c30106311cd624d8734aad34a2c99a5567844248c2ab2d24d27e240daab1d56311ca187c47555638c4e18b451a5561a4ba4cd281ed03706b240f2aafc0a5013e134c243555d8b92179a88fc0a50142165c2bc50378146447c81b81bd210940de04f80a3206d522635e886310721fd4a44555b8caa27d2aacc667045d555e21f8644aaab13942805549814a02842c09548926724cc43e8141112924ce09d81391265554e8418f5704ba425aaa8c43f0c95553e280954d8632552e3ce87f6aa9313ac2bd5547803600b41145545807601f2aa1d52f144944e60d49138aa83028488e553fa89e0b02a9ec845103e179288fc0a30142447aa9dc82f0c8d54e628d86faa8b3125ca2c55378b9e1ae2a9ac2c12a67006c016822eaa63265c323552f814a0284a96c4f10b3e15f2a8bc6e1106944963709516a07b027c0509125211606f481e55238f3a548aa95c303255554a6278857aaa4300ec03f935110851c4e3898500830754840c155278282247aa46d48d10715496a5584feaa47216c36955218056037c0c78172830700ac06f81730306037c070839d01aa508c0fa4183aa42027c81d81bd03064222a90c0a12245547e171820b0495547621082630bc22dfa96ed2dd02ad546e16e9398aa332e545c383cd16f10a6e3618795106a0a6c18e55178caa09c4430932306b9545610882130d71544e3fd9511901e16b2a87c09b058e4ce29ccc2030495111e24b83af080a4e6422346ff80d607f437f550d89360ebc3028404aa171814201550988a2115ca83c58328d9541613291c8aa070b540ea87ccaa0303dc7a254ff83c20dc40d954fd821e53ee0ed80f0a9f3043c0ee80f085030b6c153820505014f9608493e4a9ef014c04554f58b9217aaa79d4db01e202841bd54f188be116c80954ef8d7a4cfc91354ed89661bdaa75c11102064062a2ad455080553a628c83bf0dee183420654e7863e06741a554e58c864e22a71c05d029953869b584c0a9bf204c43154dd8c8619c2a6dc0a305ca03c2a6cc119023a400aa6bc7030e3153563dd83a0a5c701a497154d3851e08049a654d180c200daa67c1ff05224d32a66c1090336022aa65c0b3057d532624f85ff07fd1c9639280aca96f12aca5b54c783c20dc4172839ca98b0dc494245ab8b56203c40887ef10a6141428084130d361b4aa61c5290a620fc2a60d28b0f7952fe2e385e6a97b16143794151824206ca0a5c151003a052aa5dc75b101d52e61e384fea96f0eec20654b5903a20caa59c65f0d1d0fe632f86f287df0fbc01083f8a963041c05d54af876a0fc2a56c3010f3a0c5aa55c7f510c552a6328946aa94f1fbc40d85e50d4a13faa52c4eb0a21528e1f385108fbb1f74407464990c21edc32454a182d6149aa4fc845105e192aa4ec6b30bea17cc03083b707e11e063db8780a9370f9c2fc54998f524a2c99b549782d60d02a4ac58d0aed524e3f887a8a9231d84431548f8ba600daa46c7f10a01522e40788110fde522642985010d361b5aa43d483063152162e985d1006d520e34e86d6a8f713ac2ba546d89e215da9c8c2f9272128fe1bf86f2946719f40784a1ba68a0e824f7c853244d26e60a081c4932f20bc422490b937251c43b087bf0eb24a64485894787060e82485c90b28f6026404e86fb0b1a157c51f8a1b0ca627ba485c90b132e026404d8947060651c41b193230eb1242ea3d946d290628cc36386f306fe242c32a8a3ea90751ec3288a3ea8f751ec51f86dd0dca1d8ca3854818dca1a5c36b547f90c20c0c9918362a8fb167c37d547b8d86251a4f7c58313dd51e61818362a8db193ca36865f0f6e28cc51f86bf0dba2182a3bc205050551ae04e809b28d551d64298832a8e74cfc36b54718132025c0e1546f8f52214c36b546d813a026c32f8a33147e51ae2e4864aa8d313942b0546780d61f4498992d90f9a003411f5465813e040c0785463803a08a2a30c6ef0de21202a2fc5830af5517602d80b8a8b70d641c7524788a6115c1da9246a8270444a095459875e106ca2bc3ff28ab4dcc04053a783ba04449d3545380d22174933815ea8a31ce4391544f8d8e08baa26c04101f609942108080a897010420a83ff26e601faa24c04f01714f0e09393c2a88f13c42ba544583be049c0d954438cd21222a20c56f245550fe0e8832302ad50f6278857f0b2a15d2a1dc0f9008e11940565389851a4e22a1cc4350121487e34086f2a423487c249849d2421487e90f8491242550de30686b8a86b176435c543381d607ba1dec3bf077a1ae2a18c7d307f94ece04d82d106b24eca96dd2db047d) (q (ReplayFast.packedGroup 6 0x281451483a5145a189430e806f2cb63f82502d0b70b56187486083a500de2814b2d93df9fc2104c7ec4a05945a103c0379645140a3f82860c40f00ea00a400c93df2c8e143cafe83f4913f065c44f50b78c3a44a485b85ab0a5e227a85bc61d00ea01bcb3150b58d3a0c6284fc8510f2a55aa518d0b500ea01bc84f8f5e8c3b187403a806f1ebe28c485a909f884642e27b2c075211d28c62d5861d00ea42dc85c85b7074a28b4502c6251409187630e8419083642fc85790c10b6e595244fc89f00f6237a30ec61d0a660e9230ec06f00e63d647b285ab0c3a14d45168f670c06281631596088c3b01bc50285b70c3928160378a310c3b58c47b145ab80de16a430e909f074a28147b18a3100de01cc7ac80751ebe16a41d2840f005200642978f670826180c2d58f5c94871f3c98992650f9a002c0ac4a31881e03a406b84e10aa222ac03780731eb201d47af8f671366180c5188a42940b16a484f807500de2814b31d65b1fb53fbe2098fee940b590484f806f032e28147f056618b9219442f34a05881e01bc84f861d00e63ec41d280290032104c3018fd90a1e16ae1fa95fd148616ac502565f8b9e17d2518c6250c5628c27e9cfd31f7959760cb8354acb7065cb2056598b8e1792b2bc2d527094f7e9ef840f074a59140cb9657082a5962b2bc0752cb54f7e20784210836597a84fd09f27be103cb2b965d0842597e1d280752c8a065cb06916eacbb01d40cb965bac1a45dab2bd09f27be105420d9657032e5966b069170acaf427c9ef840f074a591284fd3df213e106cb2ad651212d594e3ca831ca13f103c1d2807500e600a400c909f2172108412e90b12ca623a4afe83f50a5e583484756538c4a23bab28c19d2c194f7e03a93df2c9f42a4b26c41b215d5926287915ea7bf103c1d2807527be15442879647ac8e108420a91f6ac8f47b420d91f2a94710548f853df8a5e44a60128019029d187603a806f2c9218747ed842323ed22be9ef82f6914b475414791de911b44a40de90408c3b591c20f9649081e0e9403a861d02ea2234b06964522dd0fe636383f8911b18740ba96472c92039406b81f110e701d403890cf02ee423a30ed6472c9218742118075033a45da30ec41f0846592425d840f074a01d445a888d0db2214442b881b1052187443988a4915713a42c494a290e7481c1f385508c3b21cc45586750c3921ce36585c70c1617a412a88728c3b01d4039861d0b8a179432888aeac974cec36c56498832105c0378fe10832591e07280d72c8658aab22c1970a1e1542b21c19d03ed59060128019028d58fe1d78442a5cb072c972563d90a258ee3ca8316ac73087c99a557faafe1b62b1bcf572c6b3d140de8f76ac43039406b81752c4158beb0f8fdaac4f1e5c99b43a5874a589c29b852d2c5d58ce03a806f1fb6105c7f0563180ea01bcb19562f81ca035c0ba81f72c6258bcb1556339ece105c7af5631804a05d400c814d01ca035c0fb89c7124a58c44685457802a0014a2b5631827a554a7bac07500e201bc7ba84171ee158be03a84232c5b10648bb562b80ea01bc7cb84171f21589e29d80e501ae07dc296962710e558a618086552b15589e0128019029a24bcaa956258cbe17cab11c3d50f8e1c62b10c1f12c25587e20c841f23d9587638b87c907f9586e33386f2ac3304f42825617a6be1c5c11d8814a8030c04a00544b8756512ab0ad56f062d4d769ae82f692df25bc514823911bd584e03890cb00de3e2a865d08902ee432a992d3250485584601280190299583e0bb90fcac1b039406b81f69fa7094c7e951518f2a0c624d9c07500e619d430d48c588364452441c6031eb10e9636d853b0a6e0e9446245b184b63e7a1d2c0e501ae07dc03a807300de16c41d289a3110601ec7c88f851f2e180c31789b72bfa26ca2d8d60d113d0e968a885b1102e1f041d2560d80ea01cc03789d100f63e447c28f970c0618bcb04ca292bfa289a1d2c07300de58347cb91532c1209641d2560d80e601bcb068f8504b60e947c4560d84ca56fc1d2c3a50d06561a462c8df0b62203c3ca8873117a0d2cb0288c502724cdab05cf8504b63e22b04c07300de57947cb55bf84ba09948a5492f925e56faaa9c07300de554ab03d54b266d5816039807107260c2c1a3515180e601bc7ca915104ba45eab01c07b1f15580612c8255231557fe00a8404abfb01d403995fb8b9e1862a9fc6eb2a7d57e6976801f049157de38e87cf08320ff4003807eabeb0b2493147018e0208fa959d2b3074157ce14482832be30c2caf7c37f06ed57b60fe95eb85ae08faaf4c04f0202022aa02c05528094986930840cabcf12cc20655e5a2ba09648a942798e0a1df413c55e3a58209223ecc4450cde202c3ec55e18aae06aaaefc1d505b20e3a97ec1cb25f9577603481d32671576e08180b6abb313cc1e186b8abaf0b3c12155d580be143c1fb55d383a2057aae8c1010119573e50d86d8ab9b1ae4ae5c4af07861142ae4c8452b8f20bc32247ff905e1ffaae2d24724a1570e3db8792ab83570409c814115d95706546813b192d56fe448814110f524be09d8139125d56f6039824b005a03c2addc85110361792949c6df061206a494947f98ff2070aadcc6750ded56de36586d2ab6b196c23555b389d21ae2ad3c6572b4d56c6028808eab5f0f3cad6c5c90bc9) (ReplayFast.packedGroup 6 0x10c053811900de3e247c995010592125c1d786ff039607447bb8f8d00ca1f2c20286031f2d01960378065004a3d74a7f8f868dff019402180a7012e0464037802526061bfc1918f5d1f1a3e1ca7f96349e8b067403790b321623d12859c19d00de3e527bec40f115e3df406681f9033a01bc7ca80cd03f23f5e0ce962a9efb11c47b645bd8d5e149a1b3c5bd0de50ab61b382ac91b308a42fc48af8efa07e4066819d115e01bc7cb48af80de104c7c746ff8e7605621fdc31f298d03360fc819d0efa105420d83fb019a42c48b840cd8efa106c0fc819d00e6454c1fd877d083610540a4803d03f2067408c86ff22e2106c0ce8175081e42dc7b68479208e03348a488af28311bfe0fc819d0efa052437f80f501f640e237fc19d02ea1bfc46c4f6d81d2035c014801909c215041f848d98836457237fc41b26360964164871f0f220bdc823828b02324c6c38b8739287e106c013828f037a44bc8b694c522b10fee3be81f9033a106420d917a819b07f412a809701ea4d7c38b873925de1bfc0ac83fb019a08fa45ec8d9028222f21d2c8130f7d07e60a4813303f2584c0ba806f0efa01c41d28f6d08323df4b0743a580de07e40a4817702ea04ccb098f7d074a3f7a7bec5c12c190e960fc814902ee58ca0fcc06f03f20e94b198fde8c3b15040f743a58efa01bc1d281f927bd0e960a4806f00e207e47b6811900e63ec4726877d21623d3c02183a508b211c423c8fdd075e42e439d943f21663f5c0e58f7d0c3a50647f089b31f9a180c12d88e8a173025c039806f1f62039c032802726321c0c7ae81fd1f863e84141828b054e02b407b8fcca16707e4037814900e23d7c7b643a5881e03a406b802900320e920fcc77d083610648ff877d083607e48b34f5f82320562518c1d302b11df67af807514621df48fb842323ea07e62e081f8a163035c00c847b017128c6518877ca14f039406b819d263d4286850841f0842485a850d2050846481a457c2b1214121ce2108f248efb3d7c0a48075115e456c3be960900ea429c8bb477d80ea410407a8071219e01cc8a7813310e600f407380e501ae009444681b306ae42c48b581d105aa4e1412a914705fa0a2c153877d22a942c601280e503660d5c07380d700ea53fc8aa935b0efb01cc03a914f04020b3c07a934d0efa1c6c03e825d22ed22be0a4807500e2433c08c8073229e04cc7af887301ca009498d82c90e2e1de439c943f22d622bc820888d29fe06cc8aa835729a522be0a48f5f00ea04cc4398073229e4c6c38f87910592096407d80d7003222ba853c423084245d423d916ea14b01d400c8027289e3b9a850c01927d93d7e03780751fb628c47c84f5d813608043814a31833a227e07280d703dd1876072802506d206ca2d5c6b30a21052603a806f029216ac30e889f1ebe01bc8508f5d14623e3a850c06f004a006420993611ecd41d62a88fef8b1213a4288489f8b56052403a806f27be3f6a30ec5ab00de187444f8f5a8c3b16ac03a806f0c3a3d7eb2d8f5e9ecb01d403986189ec7105c7f7461d829216ac30e806f0826227c7ae461d80de18747b34a31832e58322d5ca31084216ac0a480752c8e01d4b2d90b89eab0a540564a3180ea05242d591ed2cb642c24ffc8570db116ae0a480752c8e052420a841b0b56065c85945ab8292105420d96412165052620780e901ae00a400c85ab02920fc428789ff0832106c1d290be93ff01bc207802900320fc428780e901ae58c47b183a5a98613820a4c9ff004a00640a485ab14620e947aa841b09a642fa7aac06f09a63d8a1d2ca31074a16ac7aa841b1eaa116424e807300e2019485f90a120ea11c423d81d3217a407404e8f652a1a430c34190a72cca05d4b0690969ecb03d404e80732142039c03280270f964c4c98c87cd10860b3c145828321493d560378459093a03940398065004a3d8c7ac84711ec20ebc7b3860310ba1f2c3ea84430aa6155c0da8f54946316ac0378419082e3d9a2d5c0751eca16ac51844c388b2130a2d5c5ab13fd42a635985269ecb27fc7b285ab00ea17048474f6593fe16ac854960d1ec942a603a819d211d27fe03a912913fe59aa521c79d063927fe854840f22520e944ff806f005200641f884711fba11647f083af00de01cc7d8849d01ca0194012860310ba1f2c3ea84430aa6155c0da8f7c93ff0e9424e90a9081e00a400c912907e211ec238807300e2019420d964d23fa43fc8e49063013a074c07a8a4323c259940ba89fe948701cc8e4807121fe00a400c83f108e247f403286832406584416b950d02ea290a894c06f00ea143cb278f5aa15301d403791290a1e3d6c8548419215944a6037966d22523f7c20d91fea25359b4037841922523d6ab36c0752cd744a485456698d6e149ab33c6d325720c62b32c0fb04b20b2440a92e30e2e000c03e56638402498ab2ac2cf299d5926ab785eca5ff0b3c97f5645852a1e2ab04c0d7003202e2abcc39d1fc9548e12995f4a183548cab550b78052006436486c707e918760cb90b6874b0e9444f861ca16f14a4b084a05aaf24cda4ffc50f2c2116ae28785aa913f14a489445ab832e58420a4c50f032e05221d2c61d0b56103c1d28a2d216e281451486250d961b4c42887950fde430420a889f13fe1544b06964893ff14bc4ff85030d520c6449e50c18b56)))) (q (q (ReplayFast.packedGroup 6 0xf0c22b56b78dba172c36588472c8d5ace370952b8d8654aa2b9c4af05ce5aca0f5c1eb0ae65adab60c4572d7f0f0cb5ec3b50be55aee10982050be95ae63359586ad6f5adcb07c2db2c1d5ade144803508ae1324b5ac4af0d0d5ace144803508ad4f9e18093e72ad55ac61f095a2ad5f0d04b56c1df024e06d2b55c6d72d5321443ca87ef2bc95a9e50d86d6ad4b1a9c18d8503042a0f1c2fc56a3ac7a1b62b50c38307263424b4fc7972ad542d641a883910a24a2c85a86d2ad3b12bcaec8456ad3705040e356998a76052ab4bd4ab0a055a4e29d9692ad2b0e0caf75693878200cc36285272bb20c2c0b956918b96527a0f5d42b03d55a3eb298850ad1b00dc189968b89ea1ae294dc4e528d24a6c27f568989ea05bc29356878d6605bc098568589ea04c2b41c061045d07ae2b980a508ae00a40f5827d272159eea6083a684ff0f0cb3d41eb8ae6115c1da83c30be609fc2b98457004208bc0f5567b8d720db437d427d872e1bea0f5c57324e6115c01483c12cf60dfc16180a504fa02cc07881eb03b2149a0f5d683072e07aab41c1e50df54ef631693bca68b0e9c9a286d2ad030b64937567f8d8a1bcab3ec021045d59ee1b886faacf303ac0fb5677a8f24ab499a45738b0615cca36537da6fa1fdab27c1412c9d427e84f9226aceb286c9135673844e17e2b38c4d107c210dab37d28b063159b635e86c1193959ae0eb81eeacb7075c078564f9072565e945956a8ae715ccacb55eb82820c62acbc0a50896565caf586faa93f1b74a4f492580ca2492b26c3cf22e1591e42886d2ac87050418e5641a51a0c72b19c1412c5558c694f81c0ac571414b09d54b0639271e03289c6ac23325c64d95d78d7e575ab07c2e70d1158362d994bba9760702b04c20b05c60a22afbc1412111565e06d80d9051200c40d94573ab2e15cc2c1844b089a02941bf81b104fe5744afb803709ae122c03082fb0585565e23a9596abf303fc3c555f784fa06bc07855eb85ca53fc0f0802501e1575e36e86512bad579628095e18d520c62a3fc6e128fd575e2e4949eaba301c403a8526a67f4cfc36c55bf85ce1a32addccb50ca232eaad7cc710ca231b262fc6e10dba317aacbc2ab0d1d56460eb81f48c931b74324557783be149a3ecc49b0fb14ece0e693b29c83187c720553f8dce54faa91c0fd2bed542eadf95e4aa07189cacb550180d6540aa29c1d328a5516e168945aa69f0b549a7526d84b649b298dc6b5263553f608781f4a253194489450cf896e433a7aac0451ea953d616e95f89ec7106c7b154df839e5782a69c6512b5d51ae36495b2a8af127ca85541385be53f29ebc66127ad09de168827690cf125c433486583aa219242ec06d10b94a0e1069282816f041405b53ed8ca253d29efc1dd2825210e07a8842855b0b9415650498cb655da4efc6e12b21241e02795d0906f078ca2042a393be0a8c04b809d0cc6197c41b89070456413a483c65f0cc6241a495c45308a213ac47fc3b50a210a8e15189df012e026c41b86630cbe08ac4839048854720dc3318f89054623fc22c93df01de0b9c22883bb12554f7e7c488ff08b20a0c01a8451095e12ac495c6dd0c9e027404d861b121624ac2e5864aa2af181438049df906e4f7c4ef810301b6198c47f8459013a026c05f801f0506455a9efc83711fe11644ef80dd08a2008433180be93bf23fc22c86630179241e9f6821f0436241a151c8ff0c9e027404b809b27be197c51b822105461e1c3f1846f07a60f34503852b13bd50fea1f80bea893026404d9478a87f008402b94a508a94fb6471822111714f7e331890ea70b1b0c370884493d7088415149978a3218524a6c203049124ae361899691ff197c47f866113d523fe33086630c9e025c04d88ff044227cc151878128d5249e185833e906f193c4a6865f128651ac41b87e3013a025c330892b08de0f3449383d30a5624c29b0c623043a1964a5f535f85ba093a9adc031003a08ba98dc37706fa0dfc9435283865a093293cc203049948d635a8618a40f03ec38052058d6e0d0a8f6c10701791c06a2b8700a2db0804aeb516b8b3e51b28a7c05d029d451e8fe92030c86475a894c3d329e9433e20c90a0a187173c30a50bf86f60a9c93c50b998fa05046d650b387a60f3c5bb50b18e7e0572853c1fd05aa08f27ebc10128913e6627585769f27078c0a84f8d8d720ee42eb80369f13082c9414f87aa2a0a227bec04d083a17841ea4f77824e4ca27bac66305f93dce01081469edb0b7412540b78556016c05b4f69813204740e592e69e8b195c2f24e418d96171cadd86d2918b0c0491a477d8cae48c20fcc6052bd50196038806f00ca07e43be80e501ae231472096431ed1390620d80711c82429c8694e41883201c407280d72c864342462c0650efa2314720841b0b8201c48694e41918a1704038806f00ca3da23b3c7270ece088a462c065118a01c40378f751ee523163be806500e210644624e3d8b121442457c4e509fd05263f7880f0b65019603281f906aa0194296892f029103360fe952280cb1df40a481f9019a22bc7be8fd700c91bfe38886d880cb06740378f951e8a103c0ce817500ea01cc0378f6d08b2019434184d30c361bfc7208e3d1f263e5c7cc8497075e180c16b8a290fb218e47aed4df0b651bfe039806f1f090196039806f1f0a) (q (ReplayFast.packedGroup 6 0x32dc1e980ab0b8e11bc3ef881d1e8a187c3108cbb2e5b14dc64052a9887235d436095b92e5a4aa4b98c6dd19625cbe2e58845105e532ab96cc8b2e575bac37b57298efa236422857278cd61a2ab90c059017d5c76177868cae2f0884b8ac301062d5c3e360822107a6593c237831b0fc21a8c4224a4394861b92b83c2152cbd4aa636092a89aeb19446ba477d806a00843be48d981de037446c57058caa194c5e152a987a61b7443196e10fc619ac954846aad43044c17e54ada95a1b92b07c2ef271552e6a5c86590cae3032a5ccc310cb6379a6bac6550ca63022642d60f0505236617e94b88efb0f0c1da88d88c93016405c427f86fe0294074827f2e2a1924b3f856b06f61ad4188877d28561144014939101e226f6b8782be8efb0364076845100420ed405c82c10be608ba324c77d01d209fcadc86fb2dfe0e0c4de86dd190a32746ed8d830d861922642cc851aea1af436e8d6d2e2e35fa6bac6bd0dba1924b3a8cde990b1af436e8c671aea3212a44c4b708d9192632986e50f3a1f041bf83a3074e0bfc1778649062d35d632993828efb1becb7f83830efa35d40a096ab2d4135d66ba8cba8efb0dfc074827f2e2a1bec1cb94890ef95af642888312997191433586f6a91302942bf942b08a200a4078939109be0afca3285c28efb09fc1bf95b901d210e4b82877d0d8e28fc2b5837b0d6a50acb5e84508efb5c74a65877d0dba5222a65cc7318da3194a658c6eae0b0dfc37d839707065bfcadc80a508725c1c3638a3f0ad60dec17f86b506220c4ca15845100520ed4b8293910bf20afc10a80a72e42050418d97258f361d840e357218dba1b04b908caf1922320cb91c6532ddd5c5e3659716ae431b74b3a8c3f1892194cb8cc6cb2b195c1e1bf97072de61df2b83c6dd0d825c1cb8c88352cea21446238c492e3f187cadb571d8ca619446b9571b8dca1d8c0e057198ca6194464555e58dca218c3ce87f52bc95c5e3299472ae2b036c07782f908a20afcb89c02101715c4615d82bf00b202e4b87c1070d1d0e8e3b187c106fe49ac1ba81a30706070c1d180a705de0afa95bc6a90a051df6b8586dd0d820dfc95b8d970efa35da95bd70b0dba1b041bf97070dca05043e087630382071c0d180a706f20afc1c192b6ae17194c3288de8ae0f1b743608cb52b7632443bec863108a0f4c3f1881f08de1df49f656a5842a0b02a44c1412d4a1b746b9865129115c063fa8504ad4b194ca44477d842a029c1604649842a0aea2b3c3c30bb109fe13680e906fe10e43be86c72b725c04b7f8a3f0ace1bec1c1827f0c9226f67068cf32cea3602324d70b0d8626f4324970e937b35fcb488d6c8c930e8436186dd0f761ef4418883510a61e8c3298dd719be172c36583010c9a1b4c300832684ff1bec324827f19760504b50427fadfe1bec1c186491aea0e5c052827f05de5c1c4de942b272135d6638967518951926b7f826d2aee10e46ba86492b720504b5286531aee37b467485cb2ad61e643ca882f0f761934860c3a10cd60e0c37e46498c9232426bad6ff2b7209b421c971102825a94329827f05de5c1c6ba8b69198e1b2c31390c0ae2356e41369577087209fc177864918ca3234365935484ff1b1ca5c827f08a15c3e6ed96911c155c3634c958cae1759b46429691193105261e584bb02921412b84c383073d5c1e0a095ab26a95c16052959f0be617ec1e18227006d5a963608141293e1a94b5256dbad7e1142a5cc4a3095e1a2a324c6530d825a44324866b21861b7436088630fea527c3528cb929725b6ab7ec4f9036215dab7cc21f297d5bd62518450ac23029c161477d84da03a41bf84392dfe5c043be54cb87a639023bed5b92c22532caeb96f51c1a376470485c70d96187c3be821f17315bd6aeb86c32df20f4c32b96f31a120504ab5964f8f361e743fa86e50d42140aa65d5b92c22593ca658e04ac9f1b0cb278e032d223752b27c6dd0d865bd4b4886532c9e3402b08d61103d61b04b7e95d7191e32dc1e997038cae3902b80c6c50df659fc37b836d0ace5732b7fc3930df55bf66458cb32d2232c2b7dd5e10a055be6b798deea9975bd4a6596f7ade638baa65c6c30dba194ca4f88630d4a1fd4a6556f59bd25bce0a096aaade31b0ca3956918ca65a42a55d4ab0a095aaead596aaaddf12ec7ae55d1996618b459e5577877612ac22854cb828214020f5ccb52bae32ea074c1eb2ba203a4052957708e60dfc37d83972856532ab76c65110695bae33596e0adcf0c2c1c88374aaef5744b7380ed08ae0f040f592732aee5ba60f28526aaef0dfc0768457078249ccabb8378adcf0dfc0f596e706f61ac451f56e7aba206d4019942b08ad5b9636e85c90ca25b8e92f85e6ac7b0c04b1e54cba722532c176868aaba30dfc2c1844b03d6029413e86fb072a28fc35795d129955b8636e85c90ca25722a65d391299603c2b6fc6310c4a2ebab6ed68f0dad5b6e35e949f0b8a17cab50d6a11b3523fe0528037028e23fab6cc4570992122a93fc5ad24fe1b4ab6bc13921115b5635e86bf19695b4e1c29674ada301944f049a380ca268a4eec06513b95b3e3648a3ead9b03b40b956a58dba1b0441c949f25161fc42e296a4874b0e941d356cb821a0232b64c133063103a601480e8ad8f0bbc1d35355a6aa1b5ab62c3551dbd03a60748456ad87) (ReplayFast.packedGroup 6 0x35d4b9896cf0d7a35cc5f7886301561d843f1846eae6335d435e80e90dba218c41a87610f7613ac2c0857703460e840e08383026624ac25786fcad9f1af4b9548ff9f1a32c230ec61d08a200d401480210a8223fa30ec0dd094618742e1446f88de0714999c3c70266144260bc3012d452f3633189c781d21604b6748d98a5e2c2a462c58109d609f6030805d0a2103a613e80e92e625d8a074d75d0cc223144e38c9b04fa381499980e91832088432c86c31bee1b7c46c845707820f0c60b8bcca66723144e38e052e62306432c95b92dfe4ccab98d75f2eb91df632f877cad271b0ca564bcda95a33ca4e3c27d179a1984b499731138e5a4c46284390dee19ac37d83830d861b74b708d7d182a2e54b75c65505e248eab49d75f1799271e4628bcd0cc209f40748c970d7e49cc21c88d908ae0f0c4e396eb0c29271e4628c970ca21afc21c89c6ac53197c3434bcd84fa114c5e680ed08aa49ccb4955678ca619446ea4c178d8a0c2c35c4bcd918a09f45e68c171b065d9c46296ff199256e46bf85cb0d9a09f46be86510c3e5d6cbaf956717d5305e13e9767179a231413e975b2ebe56e421c86f70cd6305c32a86c30dba1bec41a96288e231c4436956f78d0e3dd434656bd85de1a2a606c30b06f92f364628c9d04fa10e4adc8c99179a5d9c64b4bcd8b961944b5e971e918b09f4bb3827d24e65d8413e95b92dfe2f34bae975f181a1b04b7b97691c62342470f8c390b8e1b3c36f84e50cb22312bb4c27d179a5d74adc96ff2ebe5bcc6064c4b8cb220d2606cca519662f3c65d8cb718961b7c32c8c0caecf5d8cbaf975aaecb0f3ca699581ab022082bb1c65f2e612f365e6865f04fa5d74baf9730979b09f49398bcd2ec31beca1583972d26115aae3c221043e2c625e6cbcd2eba5d7cb7f95b90d8210e437b866b2dc20504b7995c70caa30ca5e6d75d2ebe5bfcadc843917995d7e33080e8aebb09f4badd42b08a55d6692f95acaeaf202c3e85755827a1402ba9ccb70c4e2cf2ba2c79d2e895cd62519734aea320743de574f80c20fd2ba6c62717395d2e32a8862ae931b2cb78574789ca5492ba2c69d062d5d0e09e96aaae6b134c22957318efa236422b570189465ad2a7ac6b50c294cce60c8c9b1c0a38246798e0d04421b3c99954758cd61a32954c2f1273d380e08594f484fb09f433086ed0dce1beca1586f708a2572c1e0857706de1ae24e3c6f70cd65cc2236d54d0a090a96b80882084ff11441e086b884fb11b42c1973508da5d1495496ff2b7209fc13e8c191c0a382467982212e2a5d0c3cc427d8b0609f437b867d0cd65bfcadc844b2e92029421c9747182e0a9426884d7138e03c2152c655054a380ca3a8e06854b19542e482210c8a52d415254758b9619144f78832982f305460d8c170ca21724b8f94750c895d1e67a8bd719de33c430f86550b9208843659230ae8b4aa423685830dee19acadc827f08722f1464d8c990caa172c3228833103a5d14b9a8c96ae8b56e464c936116654aa6236858325525cd6363970f8de60da68b583690df54aa6236827f2e8a10e495485832dfe5c3cba49734a7cf1b3c9f353318b8e1b2c998573582821b04b9a86592de63424ab5879b0f3a1fd437286a10a015cd6b558c38ae1f0504b7f8d951a0655ac37d87952c530e0ca6a52a98d82160c37b866b2dfe56e4b8786fb2cfe0d941b4857709c64aa436e96e117de364cb148ccaa5535bfcadc81410d825b84b9a86dd255230bc5ec87930b961c2618086cf0e11571e7168d050b96571cab5570f8d825b8436e81410d825bcc619970f1a095d162c196ff2b725d146598c4b196e5d1cba4c6fb2cfe0da48b557478b8e1b3c5e786591976187c918821d16795d1636095b908721bdc33595af2e635b84b9855af8ca219545e54bcd8dba1b045e68c7318da56bc63796c7906a2144b8f4bcd979a1b0436e86551072207441a88510f765d14b639747190632d43108cb8ae8f1b0441a885128e6489c3658c48ad8f5b1c9eb57458db232d465c81eb297e0a341d34bcd8dba2f445e58bcd17761944606539fa73e1b92a47c5fb0bea0faca475743903e4d845cc5741874e0bbc3475357a6ae1a3ab9fc10f0d1d5cf63e0934aae7718a484b5433821e50cc17e55258d825492b9cc2212c7b58f491342a58b9219449f683c709161a1c34780a70cd60bbc322878105495cde26985c2ae6b1b7436086550dca1d8c41c928b02820c7418c86a7293e09b4148828d137248ec0d1838306f95cce3fb874b02f95c3eab5865524b93a363178b3a8fbf1344343446d84fe5ca43ef96ff08723a34b878c191bb233cca5c8e05044202acb8a87990f0a1f84152960f08d95c3e36184392e1e5cbe361972aae1f35d436e95b908725cbc70155a18cd65722746c27f2e521f7c21c8c9b192e339635f972a981b1b3c35f861f0da91f7eb7f827f0fbe33946064e6388de56842f54c0da972050436084391cc630341e9964f2ad62f6c055970e981b398ca5c8ce7181a55ac11088d90f3a1144372803500660084118814f1d19398ea5c8c311bce340c055956b11b21e7422886e50066008405f814f1cc5339613f87df2dfe10e467255c7ab8e1e62672cd750dba1b0437287630f3a5cac0a08ce5255202ac0e352a9aad62f62672d56b19c91f7eadc84392552323c5e794b91966))) (q (ReplayFast.packedGroup 6 0xf4cbbb4395872a602633e86f8aeef0f3c6cf44d58a9a0d2a263c4d5098e03c2b66d7c12d99564e35f9592ad1f1b74bbb4771ad1e179a1efc66107be1dc2c03c3d90a216016354855cafd31964bf457fd8d7e5ff24ffc9ff0bcd5856b0a93ecafd31afc1108839103a4a2c18e831702661a9cbf48510b007198424558018cb2194461c57ff81fe1302bfec2211bc55fee33a95b90d12503c34349ff903e27fabfcc62d168d2ea630f862d17515fde136866b0c8d5fd632c865118315fceaa58502afe3151c1a557ef86961b6a860c21f21814f4e02e93d2afdb0d2436d55e5827a5792bf5c13d14855fa61e385eaafcf1984b3f57e58b92191aaaec21f2ab95d6636e9758afc7087452657e1879e22baaaed7152ade5572befd6152ab954ee42285c92a755f761d094c106315f6e3ca8744afb308e430457d78df212d437d57d5803e00c40a657d3a8d21ffe3ff8644857b01d415e55938442564a3eed71504362ec2235c7dd08d552e621f846a9aeb35d4a5c56e58d7e5b92be8c6dd0d82497c89457cf80ae0532be6c30129955f2e2f9806104515d2e36e974aaf9303b427057c78b9e265abe2c66b0b1a1bdabe1c7bb26955f062568452af7f13cc35c579583465e52bded2990ab94ac61e584bb256222babddc6df0dba377abdcc58d2efd55362a7834aa99704f4aa69554a45b10fc916855f0d4a1634a6557b7ab3e17cabdac061258b4b141f857b386620dd2bd8c4ad08a15ebe2e797a2af5b04f4aaa57ab8cf6133434357a985d60922bd3c30125555e96102977a8bef173c2fb57a3880e1852bd0c55d2f3f163437d579d8cbe597abcdc65f0be95e16272843f079612ec27f846b0fc21fcab83c58d2b715c1632f9706980b301432d8653183130166ec865518092f3eb829785179d5e66272855caf2f05ac1a3579589ca48b2a9bc01f006a0fc2a39c6c72a6d378ea40879d062e1a8c34e9472980f378c3298655180d378e6f1865b18555e46bc886250c4e2de2bc9c6a3062d488e27f87f70fea1e7442c9222af2336bc3188b96af1f1b7c36e8df699e31b343658cf0af1b0c043668326af170bc41cf488980ca2222bc4c453095a12bc37b4ca58dbe1b7465257878d7a4cfabc2c65b191d5e0e1bb837901460c42bc0c0a101460de2188c311062600da955c6c325555b3693984532d9a149abbfc3830df55df636f86dd1c3d520642d9480adb35b64244577b85b60a0abbcc375250e1ae2bbbc861253248b2bbac3b508a15dce36383110ba61ae2af0d5e10ab95dc6bb886530caa303abb8cc390cb637bab64c4e30d525b22bb7c21b062d5db62e985cf24c15ac633296b0ad935b24288576b841208a2bb4c14103815d9e185839306ed5d8e185839306e95d8610d9714ade31b34b7857478dbe5d1abaec7bb074d39ae0558e6a9f1b00dc1888f8caeb704e418e5729852a0c72b86c3b508a92f365e686970d4655eab1dd23110a21a9cb1d568f8d3a585230ed68f0db10d961b2861d2eb50d96074861d06c95b3e1c187108c3b5c3430e4e418eba1d8c94586e50d460c6a30ed6cf01d216042758577034607acb948cbb191e187465986572b7232dcb8f8e4110a20f1c3ad851102660702b94c0e903d65b3c2c086c92e525d74bafc663147d5d76a5c858109d615dc0d1975d026650ac49557298cbe28fcb94575d83825cc6361875d0ec64a2c37286a306315cbe32f85faadb7128cb6d56cfad9e03a2b95d56f297d5c3629680e883d703a429681eaae03088410f8b209cc70b7434441eb83d65d6c73181eb01d21b2421c86610b125c0451f97632daa5cac65a570183d6398c07486610d92162451f9763087256e4b7f972f0d861b746198d971c5a341432a85cb106a20e4a4f87bb25160e9c1469714adfb175c35c566f8442087c59455bb8caa560aadbc62d1675533e03d817ca87f0dec1bb82e505052f3635e8bcca66718ac5b350c184422c7a36ac6bd0da9398e0f590c108a6398c33197009cc7430421c97631aea398a95cc31d257256da860c0e906cb162433086c90de61bdc25784570df60d94aec4e638d7a1b74422882f0dee19acb8686449ae74cec36b4c2d861651aa5f9c0ab03852f36b7888390d3a59ba46cc1a32e3507ae46c81ea938f1b5c10a968e91b303a42c0865f1ae51ca632f95a28c3b197cb94865f138d11be2e982250be907ae0748bcd09d616042bb846f03d6236430e84390b0213ac2bb81af2b7611640d183570e5230b411086510d86160427586dd10724a2c40e93328e53194436186dd1072218cb7095d7103a1d8416981c3038204cc09f8511078e3d749f680f90442533c39480ac8c3b03a427585812dfa15dc0d7861d11b217243288bcd08de07ac21c90c11aee2fcc05582211cc60f1c1e6943f0a225cc46b550c181d213ac2c0857711b22f3423781eb08724302b98c54503e6051c4629032a183194436186dd106a5b843dd90c091b303a45e684eb0b0215dc23781eb1866195436184eb0b0215dc0d186dd10c61d840e0813911b107ae0d1843903d62f42addc6612e6107ae65a95bb2daa1b7441c886303d620743b081c1038604cc1488511078e4fb2b9fc21b174d4cce9f6933306395cc626985c30a825cfc0f7446f81d25b3c237570f82722b22b67c6610b0235ce364970e88df2f3421c80e90dba13ac2c085770346) (q (ReplayFast.packedGroup 6 0xa543b38f54ab0b561407858f584ca0212c79c03f00fd62c612c98b0b1e34b0412558ef8062051ac76c125028d63ae1d7849707fd63a601d807eb1cf128cbba58e586120d7ac71c1e303656386956835eb1bf018401b83dd181550e60869438b1bb199c2f958db84160b8c124527180a249c2c6cc0510299635e08481f6abdb1804af68773105a18d2c68d46707fe003e007801524c55d5e1da97b0865317fc20297570cdd005e19498d100d2005ab1dc2eb049d30262c0916a8ee3302434c8770981358ec3694b1b98122c6abdac48f0981302e030823098135ed460786270c5a18c46058c0917ea4cae20385cf0e524cacbce57b5963614b429b97b4a6570f949958618af6b2fd4314862f18165ed4604536fa6de5c52c6ac13b0a09634e2ea84090c3115ee35985770af60f0cbd858d1864e0ca40e88158b19f1fdc3f787c1319b203cc65c3a73193583c2d95733ae66141287ac4ad089d40c687a82912061631e18481c3070a1d64991835eb0af0184c2b58c5906a560c3dd98c38b1a6306bbf83a0a09f09b4148904eaa771afca9d58bf8dc23d72c18c077303e60c2c5ec6050c0247da903c2c9240d62ee71786571bdd4c1e0eb80a102224c1a953c3af092e01b404e81cb0e6e1cbc3ed9311088606a49a6473180ce1cc2154c3650ae60aa435786e90aed0aa634082e7095e15cc1448285006a0aa49538450b1734b0412658b78146027c15c88bab16b116c7be582383a63d7ab84c0a305c603c2a6bc497075e0ff299dc1d9030e07c2946c1d302bd28a651487ba9f3316047cc520daf3e16b2786c0fb010128b694681c094570e144e8423b84761822514c7a713a1289e0a0956a93d30c04c4a49d186060d7a4d8c4152419263699d92bc92df13c42cf8526927b01cc03886b50685237ea6b808081cf237c0738a2d00ca14dc4e847138e261b4a482c309070a0c9a073c9b314521b2cc11964700ca27444d998230d7a039c06b89b1127a0bf448293d705e227a4786865b106924f64d9982314521b2c369885b0f82215c41489b10f2a01cc03886632e1219ac51585cb0c1225bcb02898d127a251c1a3493d8d6a24f499a8215043e17d451357098cc626ccc118a290d961b4c42d87c113621a2417797090df1605638d807eae6b197c1f195a2a48f114c3309735248d57ce17395152be5429e309983c8e1707f438590a6aa471244a91545b839a516a908c58d24215f963289814adab1944bf243df8b120f7aad6c6512b59526e332949a9eab03dc7aa55c38afe570a237c66708dd585e36196d4ab1701acb0b53038dba562a2acc6df0ab11ed603487b4a5af0b6496b47a58d7a1e9239ac09d0e6912160349302890712143768482b167107c020807eb1631dbc38e807d000a08fa972c09925c962be2698450ae530a6cb94567bacf64cda14dc6e305320a6cbae5729906a20e43dd928b2e520e9a625c6bf189552ae36094aab15b16642e1588d8afe6232c55c6f731530bb437d58a7842a09b415c58a58cbe628ebfd92c2b143050499b589f80be0fc2c4ec59d0b85626e088932eb1334aecc4bd28d266d286e50d86d2b12b04e4abd4a338cf628cac49c59b28556246272813b253f140494f92bab11f0b84a7c588d8b2e170ac45c055011d622604f80a50911621ea5b942d090162160b78342ad176104b4558838cf21a32080c3e70be502ee08080bab10317441ee85f2b0ff1ad41a0587d89ca140ac3dc4a309c161e61c28796b0ef5824c3b8616ad775aec14458778cf20a22b3cc0db2cf161d62e9979ab0e70b0416182f9051161c6138829eab871654a3650cba1963e2a323d5c30c8d530610d94c0b0df0f742768510b0db086c5ae51878142028c1bd504fa09e46441479186b0af0294c2b437783d20ddac35c0d501c20bf2c34c4510ba252ba3ecc3af0c8618143ec5867867e5e5c1aa586589e21ae2c31c77d08a10d76138835caf6b197c39497b52cbd5f2606c97c8b0c301842f9585f8efa115abe5c6b5040e5f2ac2ec1df024e05cac2dc0db01de1384345585984e259daa31c03128c5615e1da8036b0ab11542e883b50bf1614e5c982391bf9484624c9210b08f611c5e8585185e22e923cbc797062d59b6361966ca57f05ac95f8341309f0ba4125578b89621032a60d78b29824cd2c26d42d2bce1a32c25c0651f9a2342c21c68f30861a225d6cb85175a12ec5c75601b0821ae27e6cfcd1f4258048bf584984364cd2c23cc6104e232eac20c30d30814f3e02d93ceb08b0cbc35c58358a2e1ae2b5bc6bd2d6d3f36c1a8fccb08712a42705841861e00dac1fc4a709c160f6175824ab0774cd4329925caccb01acb3258398d3613fac1bc4bb0b655e163299784b06b097c1298fb0b0673f84c18d1e104b24722c17d59f305b13d418786b8b0572cecc14c62516615286a508550a8ff1b0ca3f4fcda37258047e6582780be0532c12c1710a4d049609181250d715536aa686dab03f607c8dc825d1f990f1627983c4b047237c3138a28b04326fc4648627136d607e12d82651f6160760d1836f30375e7c2af4449a4a2491c224925ab0330f3cbac581798c6569e2e495a6a33b0d541a15199a30a46743219198a9e7133c26f94f2b02b1724322581387264b0ac08c3932845602e1e9980ab01f1664adc580d844231e2bded7bd10c1602e1e78da6aeef) (ReplayFast.packedGroup 6 0x38c06a80e12b0a028c050837d1fba0d3435b98f9321128d601180df01c60354070958512be29141a691e892bf035401180df01c60384ac295fa900f198c402c37f057d1f6e30d80a1263618623d7d0070bc2404a0c0c1810b6265d452280d50036023433a843501c20354b7b45b181aa006c36d819f25d9110e05180a10b61060605180a10302110c2d8c3931819110e0c08fb71ea6110c2d899748eaf028c0508fad06b23dea2d8c5ff0c060c7c070809f0036028c01680a10db6092c1178f9b1f5a3dec7a48fbf03fe0a442d88fb328b61ebc13b45b186661bd47b588051f75110e070801b014600b40508a35133226ec12588eb045e252410f93351ef23e747cd879506b2096c9fe43298b623e6a0c0cfb71ea603840168251014a028c0c083291f723fec7df85ff14810ca63018a450c060294017801b014614dc29689db07ea104c7e38fed1fe60b3c24b83af0c860ca20c0c1810c0628d452285370ead0606070802d04a206042218a448eaf276c31788ea888700bc00d85370a5a276c1fa84131f690606070802d04a202847bd80df00561f6c7b581730886046c7ac81811f61110e070802d04a21f6c7b5818306ae02847bd80a51f721d5c37a8fbb0aae073c22147578056037c070802d04a21f6c7b5818306ae05cc0508f7b00363ecc7ee81cd0462110c7cd87570a9e63da3edc0e1005a09444028fbb0dea028c7d680a11ef63ecc1ac81cb023a02947dc80df01aa110c3ab840f29ae1f3c932815902ea07bc7c24757805e006c3ab8621082628ec7f18fb48eaf278c4af853b0a5a222c49497cd1395110e0528fb9075e125c0508f7b005e006c0d587510eae4c4c3ed8442900b02847bd81cb014a3ee41d78497005e006c2ab8593100e201498987d508870ff4221840f082611641f98fb49ff73eb43218fbe9feb01b407c93149fc714b41fa4fb79f6e4b0a7eec0a301420dfc1bc4fc1a64627427dbcfb70db6292405280a31f863f7433a86431fc5217642e939d29bd3ede33a80e1005a4bd430d4f4b9e963e7414a8fc09ea765b47a986751f6d3f961ac8fe49f6f028c7e480a51fea3fec3218a489ea71b6c04f80df0036028c0168fb7069208bc7d28f5305724e547c84f53813e3d4c0518fc9052261ac45d82611fa13ede2fe80e1005a09247db801b32d6028c7e482572af24c5c97f557981463f2410080a11f02027c7a980e101be0a44b2a827706ae55e2cb6d96f32ea65b431186210a6e2352cb6c0e1003600b4cb688e4b2eb28eccb9c62311e165c6278857cb2df23ac070801b005a65b61258fb704ae65ae1178fa4a91f1994a47596989a21bc437783e1091617ec97093d6b2cf00d40198314b2cb19942f959638cc659fa2d5c58907ce16aca4d58e38dba194c41a555d8ca25572a2fc03309ee517cc718574b24318b4c9056738cce0fb4b3959618582041405c595f8ba60894a4d595d8b3e1bda183c307026a0c62cadce5b32b63cfa9a8d35110856536210842308363c9cca68f30a67b1b2453e814115393d960ed86ad1eca657c078840b32ba4cf2cafc6ad05d20bb430b533d8d5e4cf2caed2530c29656e20c8f32b2b3195c3b8415b8232056acabc34d1e355cfe23b945cae032cdc654821d1791500e030940307e9309eb80973f184d65563538316b2a71b1c029822f040a08ac37586e7120e490c15f595195e60504549594fa6e6535ab23c6592c8d6536030993ab29705046d5594981660b0aca3c47b28b964ae36386c5325565160e88f5eb28703f4c595941840a615ac96c6c50d9264b46d9593f86ca15d2bacc6512eb164f6519937894371b3450d4ec98b4a50aa3eccec91dae3af475d87d91d9564ee36386c9277564e65498221161564de362834f1e2164d635886eb230e060ac99d1bb0d0d64c60a08b30b25f1374347592d8282320ac95c141196964a6181827106c55f6636797d8b23f197cb1499190d114d7eb1d935f0d110dce1b988372ef115b6370923a87830f042b684569f273e4c2ba5739aa2a0a0ab23c2210ee1529ea539646a7f3007c9fc4ac7b23e2bfc45180e7324a2c145638aa13146198c53a9739151521060d48840b24f015c05f5925932e1ab435995e38cea4b0cadc86db2bc6146430d55e385d20cc4af14997ab7219d44cb59238cea5e8a563d2c314ba648c53a838307262b1c55a94c11515648e07388a30cc6628ac90c21f0ee1647e45180e73149647633392c6b11f199c2fa57c7af8e1bdab45d68b006d46ee25a988ea303169c37d437783c60dda7e9d1811fa63ea28c0d18104b209548c95181a302097c8dd4f7180ce3dc2182c30506313dc6034806d1ee13ef613082531f79646e36485810de5646637b940f0df102ee37686f1057d013e02780bab22f1b043618a86b207640c81d59158cca17eac89c47500ae52c2c88c0a305ce626a8f4d1e90c0646f2c87c2d5048144de04d8099226d455e24f9156ac4701041d684612c46643607a8080b2170b9c14449058d9e08e44825909b20e466c8f082532391641ec83826104ae46e2c83d18b04b645fac82c3cd1e89449e36088349d5f3abc0de8e66a07f449c0de903eaa4f549c4c45903837a448ac80c1bd225d63fe5d98b3f04422ca2c7ec21b043a32d2c7dd8fb188e086c5ec58fb843e08745dd58f980a65daac7bca3b122a08844a94767808a))))) (q (q (q (ReplayFast.packedGroup 6 0xac00d802d13be27e451795432f0a21c23ffc43f0ca61ffc2ad4e51814a027c1f08482946b146401147df8cc21f7a4efc53924c123f628c80a5014265c247bc023005e00ac00d802d11ee14dc93048f780461464adc48ad85220a3c84d47578a66603c3ab4871880e278a437c6bf2dc1215612486168eaf557c4fc875712ea038401682510142570c5128a45014a23c411c8a49087e0d348e147578142008c01795c3144a291400d802d0056498447886232abe13645248a3b13f2172c329843f0cbe1a1c22185290cd6268450881a92fa51c3601d8637321a20b439042758dc21b0c04f80a30ada55841778215057102a620d90a0804702a407080df01aa027c015801b014600b413a802310de097413188710e1a55cc7ba967f05821b6c1178349272a051c3ab88551266420a42ac86f04ba008c06a80e110e21c34ab986db0692037c9ca801b0056051c1318f752cfe00b4051809f058208bc3ab9541115a57ec7a580a12a92150c44681a90836273a3abc01b0056051c07088ad014a027c04a802d0142092c1968335066217f486187290d060f1c28589330eae40dc81e900320fa41e483f907b20d2125c1d781d105a23fd23abc8552c56247a386c86f0046035407082fd04c6099403380a5013e025400d80a3005a0284114875723164644898918f2096460c12583350662125c1d7841b01ea17f486b918d07fe072c168870c90e321bc13182650046038406a801b014600b405086db069221c447b82fd04521d5c898918306620d648c648f78db60d2413280df01aa027c015801b0142051c0f788f70562421c81c81bd224123de06f80d503de006c015814704c6027c0508883a066446c0de908090e3098c13280df01aa00ac00d887112be247c440814703de04e484382b1210121c6131826500ce038406a80a5013e025400d80a3005a028417e82290eae44c48c7904b2306464419a8331092e0ebc07a803b21ae30348c6899d0396047447b82d104de4b9a437c02310de110c463486f804621c436d8349066221dc460831f01be0354052809f012a00ac00d80a1028e07bc09c888d206e41dc80290912106125c0d280f50c060b3c437487180461b6c05080a3181a231c015801b069223040a3887701be035405180a1027207bc83b908506b2422a011c6db004621c41a5809f014255340ce88d508362232438c1970695008e12e86db0046037c07180d501c2561404f834b032e0674728475781c2035400d802d05fa08a42d8c25d04ca098c8be4275815223c4131826504ba038406a801b014600b405085b1134209d4606895f05fa08a48be8331231509d605488f104ba098c07180e101be008c06a801b005a56141a6983122fe3dd417e822f2bf609d22d8c8f10152098c13289c1074e1eec3ca933512a50de6370939e83031c9c98994d681530384016818101520de4438824b0886277c2d88a4511e2268431489e30eae3d1cc8482151492197c04f801b014600b44a982290d860afccb4983b13f11d5e0c080a906f221c42d88a4511e218a44f184431342292401680e10496029404f80a3014223f451a967104e2096c4fc89151f721d5c21f80bb1ff63ecc51286f50af116c632f80df0056006c2d886db0d1e0d249908882915b0c2c8c3487186f202a406f802b003621c42d886db06924e54441c1471106252445681391ead220e00d802b028e00b4070824b11053d2e4cc88c70c5214dc4bf495f814602844af48718152038406a80a301420bf443889a112bf0c2c935487190e23d2c1aa4871949223c41778379138203844a9895f04e629143148871005a092c0508f51238244ec12b835927fe4cd27a8c0a5013e025405085ff0c06414c8e191332396125c1ac868323d2471437a80f908be471c0e7872c9e970de40708a45005a092c7a381971e953d3610a95609e970de4522819d1107027c0509635110622327a3c0d5013e006c050924d27e222343018e51aa82420c722c1bd2069257e1bc8a45005a038412580d50036028c47e95652366180c8ea4379830219d486140a98302257c054837930d523f67e486031f590de60c0866701520de413a809f01421b6c1a58197033a58da1bcd86b0cce035400d808d25da153c13ac09f014625d452288f1069a254c367823904ea0c047ee837f07060b04193821526dd09d607080df073a00b4128897513822684522838523d102a60c080a906f223f413a48a5914a4172446c88d211d23f63ed880501c200b412880d50036023497682290a9e23c41a6990884eb060405483790fb609d4402c09f0146199c4024275803600b41148275122a243445d954d0c5223f251acfd10c063eba3edc0e101be0e721bcc95f030109d604f80a303073d2c0c18f47051a3d320c1c28f05223e7a054c181014a027c04a80a3014228d47a4887112ea29244e08e4506f2060c4d08f59070a3dfc7e28f511fce3f3c7b7827304e209d407b8497075e072c08e92a701524b9a1bcc0e1014602841bc87db0dde3d4a722c18114921b744e0897501c2028c01680a1148a09447228e5113420df41bc8fdd12a61ad437789150bea195410a94ac9ca33d641c286031f65391672886031c893dae32f86889eb3028c0508fc91fca3e027a9c94d2cbd3d2629d97ee946b16c44e088f112ea1b1c7a489a1070a28d27a4c02301be) (q (ReplayFast.packedGroup 6 0xf3470395190c6238cc99f41ed9086395c71f81ed27f53d9639d931901da037c03a86e905f2198c14584590916122442183bb1c7e4e9c0eb95089817636c18f951f039205d405181690a6a4fec22c8f653276017c71b8e6118163a127b2ce771c9e3a8c605c84328a205720b4c1c90d6214d428c93fb08b205a47b2819d068105a609981a10662399c0218ed71c7e3b3c762806701ea1284b40405185f2103c51c82fb0cc61bac4839953058201444668f1680a30234010801b01221ab4341884b285a05a430b98db011a024400e8051120e1ac4466819b068253fc7578e8e9473103c51c841d083e396c4668f1a9473103c51c890718163dec79584231c9d3dee02d993a981712dccad84170846394a51cc663096e1a1c20786e90d8e1ac437586c905f60be460583ef1472121c16090b7076a12bc9cb83f5003e3d341444f798d5a1ac4375807509660eccc9d80f12bce007cc3b8f4d86ee0d92605c40f1e56108c72788cd1e2128e637486c70d920fbc0308487076a0fd251ac17503de27c61aa8ec093bf0b4ca6e49db93b6466c8e482551fc1276e4ed825d04ae3e824edd17f04c63ec226ac4d50db526ee6d7814118fd26d693581e106e9265ec0f9832932b542cb058f9693135f2c1154973820e11f4c1f495f92be450412e8f8292bf098c12b8f84928f10548b84911833e50e2486c53b0695242609681b291db0994b1a45b1832e052a194cfd311da16c419448fd965e571c5b748ed9fa6098413182571f5d239632b8bf4874b0e942d648d7883210447f848cd8216067c04848c182160e7e02a808c85270fd401a8c0a84eb050495b92aa804700b400d80d501c2008c36888c104ea0a2c17e8293073e23ac1258999088608a41a69906873f09d41cf828b100b006c01688fc852709d4145839f1182006c016829311fa26ea149c0d501c209d414582fd00460e7c46082930d7a201431882f1119a1b7c05280a30caa09c437291d10f1210fcc38970511a909d61cf88c104ea201643888ea84eb008c1cf88c1052618c413a88d711da2394520899d2f3a085440248ed90e226ea472c65f013e028c472837f2d4a2012472c6df0d7a25fc4cc8f790e52260c1e383e30ca6218c3fa8988900b257c7ee880507060bbc4388949280225ca46bc01b005a08a451a4275804618c4460839f04ea2334329887111ab276c44789f0919b21c45204275873e0a4c01188c10dbe1af413a8a412f3a3d344a7427591820e7c43889bb00460a4c31888c1073e1b7c35e80e1014a028c01680a1049624344ed888f129227c4ab08275087e095c8da83592269231e329968e9183008c31388cd073e23b4149862511aa223c46b843f0ca6172c36f86bd106a21843dd87b70c8a19ac4a386f89177172caab48718b9e265a1cfc023073e18b44608023073e18b443888bb2ffa194432c891090e3231c43848dd8d7a48ea463c0230cc60a2c1cf862d0d7a027c00d80a3005a08bcc5b82c105de0dfc47688c70ca2277a1cfc0a31472008c47282930dbe1af405089b51ef60e7c4ca895f181a24241c196ea873f2514472801b005a08bc149809f01462374a60890905720bbc0d48a29073d3dee01188e5003600b411782930da2038406f80d5013e028c0508249069a642417e8f7505820dfc4ca839d11ba44e27bcc97f2d6226624c4c9892a4e61f24efc56d11bb56244ef43dfa9121a32149c02b00360a4c0a780232a922374aa48293026624ec1ef89e700461af451086dd0ca63de410a8a429ef3197caa480232f3a17ec50e83e31ef10a4e06f80d505263dec88f81f49eff52447ac4a178cae194c51c43df804602947a883df142e18ac4e74f7b9ef60a4c06f80d50a5207d27bdc93b00465bcc4fe4f5981565a6a149d52f00460a4c46eca170c5a2372149d52f12760a4c29780230d7a28847ac89fc9ef318944e74f5982823d627b7c14125553d463328f509ca3139409d8500852754bc14948f7887e575a438c8710045197621f912a8527197414988f70056006c0a388b3927624b44a7843f1ef5197614980230da2557c330865d128a3d442a8888f89a2394232ec293004618b4460429391ee008c052802b00363de4aa481471ef60a4c44786611ea20f7c454862b11150a4e09c8023003600ac0a388f71ef640dc06a809f11662f34802829308c63dbc32e872b10864bb47ab4f6f803600b42ed85df045e4202459c1391ede008a447c89b111e10fc4594f7b814a027c050904322553d667ac90370cbe1b743208863255620e43fa86a906060c04945831d042a17ec1e385031312110c4b54f79804623dc4998f792d5628227bcc01b005605344998f6f9eb240dc3208bcc9eb3029404f80a1208641f27a9c13917993d462c483e731113d2e36f86e113153d1e18194ca946b008c45d862d0c4e2424bce890c945f1af49cf49dfaac6008a47ec2292f3923de06f80d503dd21c64da862d11991d5e1aa83408047008c47b875711fa28923abc8f710e21d5c06f80d503e2008c4ef88b70056006c0508953028e04e483b49df916e037c06a81f113be00ac00d855712a6051c09c85192129277e052809f0056006c050912b028e410a438c52f11ee1d5c0118a11146a21c401180e3005e28bc4ef88f7004639442038a3b32e62912517c02309a2038c01789dfab721032438ca49005e) (ReplayFast.packedGroup 6 0x3c6a74ac6c502c20d5476081d902c20bec0f74e3982c61b140b0835514720bec0bb8e9f278a3b021d4c6c506aa014478d8263075205dc74f8ec11c67076499043a98d8e297c52a85e1085e3c420b0c6c726b61ac43578e3302c204c40eb8eb905f200c471986b10d5e058409881e10d8a058c03b81d703420d341a3824b0bfa0c7c0f18175022e00fc1d4868300a238e438b8e598106098c7694e3983921ce43e181571d5a3a8496b8ea8875300c471986b10d5e058409881e10d8a058c03b81d703420d341a3831f03c607240ba81170dd21b243318e550b8638e4a50840f075201fc96e8ea69c73429c34343a99c661ac435781610262058c0eb81e305f6103c1d44e3382ca1abc17c802500564e4471c82fb0cc638cc9d286869caf058c01f848d00ee00cc00e86c70d92198c2078e5700fe1c843f584c108b20fdc21b4e5789661a1a72ac0fd1c773b340ce8f169c73009401586af10964ea40b2852694731b141aa8e8e8ecb29340a08a5882c70bec00e8e3b02c6007429c808c8447088c30086031e69088e77c85ff1de9058e17c81631cae38fc341802500564e9c37b41638d921b1c0b1801d00660fd471f82fb1c76064c51c41639c7e12dc17d801d1c7639540b18e3900d20c7c363935b1c8605d408b8025005600c4331828b1c9e013472d86870bc246ec72c81d302ae1cec98c8765287638d41558e49013607fc38182230756095c72990a71c8d3956362834d1c9938ee9768f2887531b1c9ad8e3b007e0ea271dc0fd0d8e4d6c72a87210fd638ec7674e559c6e3b4a71dc4930066007436386c90982116405c83f71cce11947634e378d8a01fc040817504c65b12719c02500561ac4357925503ce078c0984a398d621abc0c681d903ae04c2483d3490981237e22f8eca831b07bc2a581f482d31ac4362833f06aa059c1a3407d8cc61a1c36386c905f642dc1f7839f00fa0fd401a8033076a513c0a7993b0cc600bc01a84590d0e014436282fb05f205a49c8848d0cee092c0c68907146a03f426087e90e3663cc03f83a9807a3a2a0c6c6c91cb6394c71b8e470c0626ea0b4c6630dd2121c15583a9006600bc01a84590d0e014436386b10dd61b2417d82f9136a517c0dc818d02d2396c71b8e551c763964c9690b90aae18b45bd416980ce241c07e81691e663cbc74a8eb71e023b9c04e803d023607fc13188de920f1b2479f8eeb1d32098c0f6d93116f105a607686fb28260e6c0b48e84831b072492991bb03ce3dc471f81ed031a3cfc78291371e4603f4248885585a21cb20f6cf311e5e3a9474a8eb71e423c0477380fd091e00f416881ff1ed10636766816981fa124426087e9262621242fe860304963aea03ec6c90d8e0fbc85b86e90d621bac17d82f90cc6007c00d8061016a0b0424384af01e23d34c85405185f6103c51c81ed00a201f479f8f271e62106c1cf8e5680fb28e40f6805100fa103c35686b10dd6198c341861502d23cac792841b1c9e2334a1c8907031a11a41a141698d5a01443418615147207b403e840f0d8e1bac36286c905f6198c85b83ef0862132423d84d302d20d5423486bb01464e5c0b3840f0d621b1436486af068e503ca5046bb8d8e1bac36482c118165d3a234d51f2a360b020b4cf131e36106c726407d8d8a0d347428f131e223c5c20d84311c9901460f6840f0d5a1b1417c80510d0601f41a68f113276490400f885480a33d94011805103da28e420786e90d8e1bac36482fb05f2198c3438e571e4e65341f78f7b05823de4243407d9eca008c0f6840f05f2212c71982f91eca008c425868300a207b420786ad0dd60bec331828b00fa393c794993b248205ac03084690c2d01f617c8f650046212c7b281c9063e01440f68a39081e0bec17c828b02e21aec0b4807d02b93d9602881ed1472103c36386eb0d920be4331828b1e563cfc72d8e8507de64ec7bd868300ce1164238801f003600e40308e811e823cec42582c101ea126c14481c924de0e4416c8f2283db1b140f684211eca0d540ce8ed29ecb07b472ec4211e3507b651c840f0d5a1ac437582fb0cc607b479f8e5b1d0a1a0cca989070122014430a82c12a3e23340c6834283db1b1420981ed069a3c4c0288e4c83db104c51c840f0d5a1ac4375866303da3cc472994390d062444ca98907031a18541a1951f058107b618f802314720be40288e570d06212c72e8f2902ce07b2794c6c506aa393272ece5d0d8e1b1415582b31c92390c2f08ea31caa190c5d886311c5d3a8e23a95769d0b1b14cab4e33947207247bd890705f60be41458e4f1e56147435d816900fa05747af831f1d2664dc0c98ec6981700d4010953e82d3037c36386ad0d8a1b247538ea30d0649041f7993b1ef6185c269801f00be154412481691d091aee36286c902ea0d547608f170b82154203ec74110161cec3b280511472103c145807d0d760aac1598f7b1dfe3b94793803f03fe098c341851904463cb4794862125ae3b1c0ed8f1e80fb499438e86c70d8a1b2407a803b00fa18bc3188263196a381cc95962a8d771b1c35686eb0d8a1b2417d8663051639dc73e924107de64ec341861709a601842a8846998160b020f6c17503920144234815d03da3a042108e3488d338e42108eaa83db0f1c0288a39081e1b1c36286c90d760bec145873b26323d940f684690796))) (q (ReplayFast.packedGroup 6 0x5d41aa86c9146a052c51c81771d82076474f416980a21b1436482fb02d20d540c6814b147105a603e81610d9205a40998193029e017c7638ed30d8e1b1436482630bc22ecc5ca96ab167105a60b48e990d063a1c9ef86f682d3014436282fb1c7606341a6819d02d207b476941698dd6088c34186ad0cc610a430a846902d2078475742238d06014433186eb00fa085416080a30d5a1b2417d82f9109618542348223099a4e5c45e826304aa3bda111c6ad0c2a1b2411189bb1e823ccc3028ef6831b39cc78d81bd03da3b0475981d7031901f602882d301fa1f9c03e82a718161b1ca9987d905f20eb474b8175084a28f473b98b30e421fac260848d0926124473f90a529f128f633182d3075a12dc34387e700fa1b1c030822f040639b433182d3096e1ba436482a718160fdc24380271d2e05d407e95330fb20bec17c84af1d024ee472b941304ba39940e496571ce9109636386c908b2109403083f6884b11640ba80fd1cee116cc598e7b0e2e1094395c4af08a110963e48e832aee1254a068e78875b0b4c3f3807d054e302c36395330fb2058436482fb05f20a2c21283ad08ca1aec8a78e93037a3ad479595910a9607b235dc6c51d390eb607e86c50d92548442181750e560d54a7183ac884b03f436386c50d9201841fb84592a42210c0ba872b06aa609c1d6ca390fd605dc2608e9f091a4ee2169c7e700fa0a9c60587d902c21b1c364866305160eb416986bb00c2103c1fb845909a239f407a952085a71b1c03e95330fce1f6417c805105a6109473e86831d06128424f8e7f214a4e9a212c05105a603140b087d900fa0eb43f382a718160a2ca908459084a28f434193df1c663cf42508f389c67126c2308f2c947b3c9c2308f3685a71f9c03e82a718161b1ca9987d90dd21abc17d82f905a639f43418e81147a39ec25196f508ae134471981d703ba15da719c6ad10964e3430a8222947b1a0c74182a70d5a3a0473786c72a660be43218e33109639e430a85ff2a3628f411184cd1cad38ce0ed86f885a705843ec807d075a0a2c07a82d32a410eb636286c902ea0d54a718a391e2e05dc7198e9e85a71f9c03e82a718161b1ca99806705f2116471c8e7d1cde39dc341809b00823a0474196f505a639ec1d68e9702ea01fc38b87c9102a53240e4884b1cf13a5e36283551ce538e622c87e700fa0a9c60587d902c21b1417d84251c7211847938eff0d063cb474b81751d3b0d547884e97807601fc38b87c313bd38e601d809700ce1b2479b8f030d063cec79e82d31c7205d403f8717102a453c0e48e9703ea13640f64e398d8a0d5478a44258dd21b2435780e988a25ec422a80ed01d206cc2bb407d8fce1f6403386eb05f60be4331828b058239a4051809701ea00ec0288e3702ea01fca90871700fa3bac341842527be3bc47728eed08c2128477484a327723a740e9881505b20b5c7718ed903b601cca6d407d8fce39a401d805101ea38dc0ba807f0e421fac145952108b21f6436386c905f6117c2328ee91dca0ed403e83f71dce017c2488e8b098a06f42d495911d6138de36296c480fb109c25b807c8fcf0acc71c8ea50fce103c20f8f7b1dc91f9e75280751c723adc15982ab1db6026c04f87d900ce058436482f91d423a2c01e8ea3003e02d402d8ee50fce12cc8dd90a71dde51947768ed91c6e072424982cf25a51f9e76d8ef12aee125477483ad0fcd3a8e15982fb01723bbc75280751c7212dc75b82b3013e1f640b086631d461a1c24991bb1dd93a9671c84b71d6e0acc03b81610d920bec77384191dde3b2c21b8ea503db1b1c364992d217218b40f64ecb88321244159805b28ba3a8e36484590982053c3f48e8b0e3600f471b47e788b63a5432187e70faa111271cceb705660aac76d87d905f23bac341842500a23bc41698ea31dce127c71c4ea385660aac76d809f0dd21ac437586af1d453ade15982ab1db6027c3ec86e90d621bac35782fb05f2030c06280fd1dd61a0c0288ef1328e38e4751c075094a212c75193a72826075c4da8ee90aea3bb477193651d6138e677286831de23bbc77383ab299217fc4f8d37b0fa11f6617c87d901ea3ae49a38e668fb301443ec8e391d723b1c1538c0b0d8e1b14364828b00c20fdc22c8e6713e25482754c05f029d38e61598eb88fb31f6417c828b1c713a967458ea180ae053a74ac45b2f6938e602086c51d723b349a3841f1cce50ec393871b00fe27c60ba89f08fb31ab417c828b0d0601442128eb91d8e3b5c9a382a71cce302c75e82d31c72134421496f50c2a3b2ca8d84610fb138e602086c50d9238e422c84d3108615443938175302938e6b7a8ecb08c2190c6d242238d8e1b141118dcf170218b46e3442580a21a0c36386ad0d920be471c83ef084a185474a824b2d063bbc7788ee71db20b5c12e91569d2b1b1c364801f276d395e36386eb05f6198c9c89397013e54d271cc0510cc60a2c22c84d108f61aec1538eef1cd200ec42187270e3638da0b0c6c502c259740b08ec103261b240a543a982ea052a0b1ce9f0d620d0478782491de609540fe934e82c3009401580310d621b1435782fb05f205841aa8a391c723a540988e9f02c603c40f083411e1e092499e83231de5058e71c81630d8a05841aa8a390d8e4d6c76f83a91e2e03f4019801d0d92395c1fa8f112a3a) (q (ReplayFast.packedGroup 6 0x4a54341828b20320aa480a84b31caa504c74b900b2022075c10083230447088c801404d809a15aa776c3bd08193a662078421081a0ecc8094e558966042403780a32b4a0b9c80880f127720b540eb900120060c8c97e874125b239540fe8e9904793bae01186030c0240549ec901e9cab39548034ee986b206aa772d01f092a03fc2fe82c50a3a400403481d104864024171900b26f6543a121c1d100d20c8c77187cd26024c9c00882429dc7002c00693249db34f7c8024ed7858a0b7416f90092022080419182430e7e4bf2765ca35203d3b16800833d202128f67628a3d1e853b163099015203a03cc01f841b04c6020438f8ebb0f22403475ec2c7051a0bda75dc10f20093ade0b990009d6b0b1c14693d1269939b60e981cf2002400c80293c31cda3d0a759c7c91cb2136c91090150bfa3ac62018eaf88364072752c42920313a8e80792f7200d3a86300901c82b3004c00a81590e7e08fa74ec7cf0fa2499496c8159002208fa74cc25720393a5e037810b01e13a4e20c85b720313a1e04d82d10f993a160c3900e9d070ee4a684e81a01e0cd48004e7f8822404c02a840f1c6e023a73ec603203939b673b900d01fe097c01f80810e2e1f2473690091c6639fa736ce77201a03fc12f803f01021c7c3c887170f9239b42fe8e7d1cff407c25794d7202d39f6806825f01fe0b34a8f82f7051a402a736d377202e12bc736901e90570424a758f431cee097c01f87028c6b076c9ca4453803a5332026c3ab1cee12441fe85e1009a0eac3e587c7316a3df480b845908a518ce13182611e860aa480644538fa61c843e8882b1cee1c0c7a18633055212bc80684530c691c0e07e808088a717fc80f860320120bac03987d30e424c4c011849100da03fca2684531e86042407881c903b61f3416590108553492c809819b24ea401c026863300de008c8dd83ab1cee1244036939503ae07648019001013204741fe87cb0f8e1c0cc5a81ff202e0aa48054633a496404c1d5819b1cee407c35d85ff299240343e8927510561ebc31986d106aa403a73dc199201d131607f84c49cef10642088f430ad7492c80944538132400c04e90170136402c73086bb0c06407c80484af2c12114c7c4856b2ebd39d619a900e9cdb106424f84029ccb020c12e82632012253480343c1895a0f0272cc331201d395e04d96629cab4eb48074e3b84b6407271cc6bb203938de0cf900e9c6703fc16b82590832455a701c47131cd302e8028ae383ba406a538c023203928e6238901288570304300825b25fe1dcc41e8a390c8610ac80b4a3d8212401251cd409146b127c250901513e3146480d42858c02096c45e809b01320034805900324da0dc4172828b050922f6164806b24c603343c581fb0402401c145900b055a5314942836d287d10ae12d81c9117a12dc21589bba9d64012215c4ab00ea180412d94db2016080497f926d25de0a3438b90072aee11c4809944d08563d0a45ed0190d76405493989bb117a40424ddc1d5039a406c2b89002917b406435d9015059222f480181cb039e26d680088df8a4a406a45ec601019e15c480d81d32002049ca7f900b25fe1dcc41e86728fcf000400692da8fb3027424793928ef713048074733a01e401c9d690048d770b342ff8417092227c420144c3831e403a260d0052792061c0939003039e406c2cc81f288d3063cc2e4425a03a095c803941b201d062e0c5900e875b18141d5849f08090b4ea4c89d0855703c45198733285503a636e80e884474fbc13b41ed8a2a1ae20c9c537032314e41aa418d86fe26d20c2c18505220a348134185a0460a3c86b41699b0605046394163b0820d020b0c161027204ec5e2416194e2050453340e98dbe1b846a3407db2064222028c05100fa3ca471f819d00a2393403ec6e90d8e1b14331807d069a3b040cd924b1c064f94a1c93cd1c6e3a5c35d8e851de63c5c24585e104ae11945c4407d80fa058437486c70d92198c7608e8f01d23b7c0cd924b28724f3474b86bb1e363c5c24585e108ca3754571813d191503a6358927500a603a40c2834282c3058436482fb27e263640c88ec081d31b1c9da407d8d8a067c1aa405182c61b141a680510662063418f835502ea03a4155807d007e3af475d825527364bbc38b816880a306343628163069a0c7c1aa817500fa00fc0c781971d8a3a1c74d81d10232055c932871d00a239620c6c6c502c606741aa416381d201f40b086c905f63b04750816314724f1474f81f3031a13640c9418d82ee3c5c07e818c82c73b040c486c902c203a47608ea11d1e0aac77e817500fa0bec17c82230b82014478d81f52b2207b40ed8eb309a2058c00f80b884473a3c74f81ff013605d4033828b1e2e39540c681f52b2207240ee81db1d663c64787849305a21dec13b418d8b5216e478c849304461c5c3f284c30319088e78c81d30e723d7a0c9c6c70d92134c78d83ef2a3a3c420c6c6c70d9263ccc59840f07de3c420b4c051010503a60748e731d2e067473340e982d203f4028807d007e063403f87192632058414595212876116422f822305f60634028828b02d203f403e803f00fe1c6498c943b2a4205840c984590dd21b24357819d11be03a476342238dd21b243578f111e2a03a61da80e883271b143648355029628e40de8ec12cd63aca0c6c2fb0d8a) (ReplayFast.packedGroup 6 0x9dc35c93b303560c9419085c50caa156279bc127200600cc094812b1d4a1d4c1c181170062406c7968eafa02e537c1ac8eae9e5b115c22885830aed3ca6794901b09323c9c80b4f299cc2149480a849120323ca424b90169e53135cae64ea582ca39d40939003039a0b44804806b013204ac09480c90066034c752901b1e52124429290149e5305940939003039a026406482d1201201ac73a80d300560094044848d1deb26ec0784ea59cc2124c24e9015286e3a94af34e75804a00ac04480f30e9a03c4254901882cb049c80182d1201200940158089203e0594079874d01e2406425284a70946405480d90170aae39d2757c77b201539d6a868ef510c9059680f812720060734168900900d602640648e370f9a4c4c0b2851d202a0eb4a2b9013081e622c7578f429c6f04a409384a1093e406c28f90148ef70a24af7828285a339d416846118c221ae2383ce611c6e407c24f85fd0132407420d877b0e0d0b66018824a85a300c412440c981920b14018824901920b4480f82d90e853c56796815e85a30324162811700620b4425484b3096a12bc80c90152036405c7948251063e39fc78a9001251a3cb693394d69e2b00c406482c51e520944730812702560cf480895f31e2939fe20c8e7f1e853ca633f82d0947b514c80042d181920b14012802b006202240788f290512402c1689011049628f47514f2980560b1401280c9006600740188e61062213d41258e378c1e1ae2065d5ef1f120df2064c2c5004a00ac018808920120b24167900d201603249c882828193402416b901f095e405c2599015075e12d480d82cf20160b2480682d52022032c06482c5022e00c41418289054e0d5c1b89007200607f4a6f87510e0a00fc71b4f27895e542241ec1d509820ccc80846338c020b5c12e823f0ee620f43194f198c86402a78bc495093e126c80c9015202e02944254f1585a2402a786c2591e193c4e0ba81f69e0b0b849974f0383124c8277ec83f201d302e19190b1321d06be96c916c811338dc04481af20320906211901c811306bc80c80890926302a106c5192029022680281af20321d34120820d2012072404481d703b63d0c801901101320b549c98ef384ba40723a6c0fd1c6d090671b85fd048240540d79019041a402403581c901da1d34779840d296e0ecc80b809d29e21cb23a6c20d0e9a4022779c241202a083480481c9084e4074809825d00821cc404c90031cf707848c0424184823bca571c4112819090680281af2032124410690090112075c0ed8f432006404407e885e835f38dc80e81af01f6403473d8683203d06be120820d201209740e481af202a180c20d98d10e9b0b5478241af841a402412e8efd203609040e481af202e027457190112a024c9c3a68eff8a3a40023a6c2d5064608f40089300835f10a41dd820d2012097477e80ed01d63984a5b85fd0e9a404c020842101021c5c97792ff201649cca8484f1035e3e1a3a6c4712aed0906106900904ba03b477e901b093a126480a9017077609042078421202611c4c5797c88483031477e901b093a405412087170932405c1dd808100720104214901308e2530cbe44241a5de1d34068820d20123bfc2fe92ff047e090480581fb00223c0c80083231e0b2b8c8084f03839203b407581df03ce400c80d8499202e0eec144845706ae505277fcc0b0932405c77bc429296d3bc607d8e37a00a01347a14ae383b64012106cef104191d0e72c9010841b083473d901e841b4004075820d04920c7c1548f43200a075c0ee81db2006536480d90110e864a32106c0d9003e38dc7a1900515c6080c803803f0416402c04d820d1dee072480281d703b6400c1be901106b20b4477f8683203a406421180fd09261cc277fd00b200e403415c828d162d1d0e39d874326221f4c77f81fb0406082c803900b04ee0a2c146929520193bfe12590a70bfa405480e849d0836100a77bc0d901d63bdc8008f031dfe3c14124801f0317062c9764f059dee3a02781cef72002036407581751e063d0c976801f1cea0922781cef7200203ac8078ef9066a253277bc0eb1e060c7c1548f431dfe39ec03d901f200a3be40eb81dd04064e64a6c901b214e17f480a928d093a3bda781c0d901d6092400f82031e0605d49768ef91e853c0e1548efe9c6f38dc9764effa03a3d0c0e480eb1cc23bf413182652036401c807900d129a0cd4198832d063e4004808900503ae4a5480194d9054e4bcc805873b0e820d643a787b129be06acaef90170aa65a7480f4efd83ba401277cd00704c6407277bc7430fa6100a77ac8090f9d3bce8008ef183b24012775c51d202939ee80281db03ba19ac37e4e55b1b6026c80547af863e0922215c075004603c4a6d82e905be402c804900d0136080477580fb085657d2319c2d7091a19ca2b5cebb20190aa6026900484470cd49664199821e4ee2026c04d201e066480a901d275a401c319891120310666084900f033210b40484089a01240740848089203e088c8068e7b24ea02449769007081e015412b87af2bd902268048089201a088e80e825b009b4074084819b287202449f29019085a401c026901481134024044831f00de407401182e102124a54341828b20320aa480a84b31caa504c74b93b9201640440eb90010402088a044c06f203a008c17080892002)))) (q (q (ReplayFast.packedGroup 6 0x402403590010396026413b90150192181424f818703f2403477880cd0ea63d0c191838d202107e60c38277202a0594804860500d6400416d8ed72015061e13b901502ca4024302806b2002045c012802b011207e433980f30e9a061c07890190646129c25190112036405c9e8885c8ce701ac8008165201209dc80a849f0396032404c80692672202c30286728ea709dc3a9901483f309dc80a849f02ca4024302806b2002072c04c80c9022e0c7c980818784ee40540359001022e0094015808901e61d340789019094e128c80d9453202d059601881f902ca3bc47b6900c82cb068c0fc81650062061c28f416584ee40540358031093e407c175816504a11d4e24f851f80d6400404c81cb022e032498041f9834609dc80a806b004a00ac044851f05d607e43a8c48d09223bd20fcc06b04ee068c28f82eb1cea40040e5809900d20324069926503f24bf228fd4f50c2a1acc098438d85be0b94806900b1de2096472b42d180d64004012802b0112503c0899011271a0c8c804427784ee403ca73900484ef01ac80080c9022e09dc24684b10956129480d90172032074c04e874d260109de00e8277071a406416896cb1e850b46168900d071a4064019827709ea10340359001022e022428c901b03a6057c932851f02ea4014a75931e8a3f3bc42fe806b2002032473098b120121844309812d203e400c25092e485a30e3480c80250056022416881131e0a3b2a1c6c9f10e9a00cc13b840d0bfa13d403590010192045c73081d309264c0404c8ee320064024096861084ef0e34932871d085a3d0c28f900904ee4034213873f8126404a13bc03101120b4416e82768a3f10b47a1838d24ca1c743a092d9081e0324383851f201a0314168451f881e0324779851f01011c1e12c8f0d0a3f001411e438d80d640041c6842583a627c21c6c06b2002045c0af42d180d6400403480c9022e00cc16882dd05be0b6c80490112016074404d93050f9a1d3480c8429081a17f4ae9873f22d90b46012802b0112066213dcebb271909de78b901f0c26092a0fcc0310f5d066675d80f08317032408b80312602061e18f824c82cb0c3cb4241279e86024ea26901c80f31d543d8877f0ea24c9c100832304ee08f4178838c80d7032408b8033024e400c04c809302ca01e480f82e105da0b9c175900d2022402c8048ef106b201ac0c390150a4a406c793901729be12649744187812601e480f82eb2012061c173900b0402032400e80db05c240340c58e7d047d062e12c818b1e85061e0498079203e0bac804806b024e400c176901105ce402c1ac82e1201a3bc40b280ef0132032408b80330ed64c9c3a78ee90f9901e60498199201a0b6c16e900b201209ec3b580790bfa4bfc2128ef31e8501e613d876b0126066480682dd201201ac093900305be404416d900b06b20804094837d02ca02640648e370e5e0b4480a860503f210948078f4300f240140c38ab885a3024c0cc900d024e0b7c094866b0a3e1bf213dc1272006024c0cc900d05be404416d900b06b20b74804820102ca03bc064811700664c443a7827b0356190c72f4199825604a40188e610332402416890150c2205bc12642d18332402477882d11e861ccc8078127200604a409580c900620cd4383824c8e67099480e42d18126036c00e818a833338ec778851b203612840cc40cd9de2181406687328333059403581272006026406487cd26264ce496c851d202a1814aff81f882cb049c80181cf0641024e09390031d5e405404981cf11bd024e01580250112024c078900529d6212480f8199201a12543a980f302ca40441689009024e400c04c88bd1092407c1688ea120113abe424901f0ea600ac0128089012603c4168900901924014079804d29d63a9673b91571e85212601580250112024c07880f302ca4044168900900d6049c80180990256032401986f52036073c79690170932155c06988090b251d4e015809305a24024260c3252039024e0b2901105a24024093812901ba1d4c26080931c764034807941d24d60bf2049c7530982402c09390030256024c80a84b1095612cc80d857d202e4bec80f40939092406416890090ea61304805848d00d6049c80180990192024c80f84b5095e406c80b81cf1cfe4e8a049c201091a049c80180c9003a07e430287731cae1f4c0e7809320360ebc256901690931d4c260900b091a03740b2901105a240240939003019200ac25293cb094e405480f901b0c0a073c72b475381ba059480882d12012049c095874d1cea406425384a30afa1d4c801874d2032128c80b84a72036155c252901f0c3640243a69019094a40543028ba08ea73bcc7a1941f201d13060b290110ea6403c19984c08ea71d4c256803106ca0a22049c48d01ba0ffc424840f01263d0a3a9c12720060264064848d05a2402403580d30ea6045c018901705120d5ca6f83218a36406a0b2c127200604a408b8031070605947528753064212d42578eaf20353ba60d584971cbf154c2acc457202d0c96044825b04ba403474b8f4286433a943a98127200607341c18129022e00cc0188f370642405c3bd925b2016154c77443218066059473a81272006026406481cd05a240240358129025600ac012808901e23ca499c877f1d4a1ecc3a98383022e00c472f8e610ef6402c100835928b6) (q (ReplayFast.packedGroup 6 0x1340448e6100d6032412e82632012401c807938d259a080c19a92f7091a0cb40618e832026045c80a81652895045e25886fc819301ac80f8023055202240e780c92012186c0ac939701e2402c08b82df01364bfc80893270a3228d4a80901a8193073c035901f004602249c6840b202a53d410090190946129c80b901b05523d0c1d780c90fa61c8420d802301120b640b2808284030aa47a1841b00460134730874d0402401c1018e83202609dc02087d30e421c0a0e7c023039e40240c382dd2a36401c16b82010316405216bc2a91e86013406182819dfa4012100c2a91e86106c01f848d28a9073e035901f00460aa47a1808905ae05649cb80f12016045c97f92ef0e2e073c80a849f0559073e1548f431d320aa47a180810082404c1d984270819056616b802305523d0c04480ef091a05641569015109612c425590192036405c21187d90c66073c0ea8201200640448058371050207f480342ad88361c020acc2a91e860564061406b80460aa47a1808900d60b8480c80f10e9a123425984af096a405480b901b26ee02743e8931325b219fc1929459007e401ca8d90092a024bfc808900b05020ab41b8836d217d0c961548f4304ba098c804951b200d0b661548f43009a39840018041007e404c80392cd04063a0c18f833b14790b4602a92ec84f70ecc1dd9013202e107474a4277892210449f041f985de407c2579017096a406c73f83af013a01b43a6848d0406082c803900b058e4bac0d78e6c8377403477884b30956407c80b824b0406082c803900b04c253920d7c1d303aa3b120c5ce610a2a63c20c3c08904f505760c781730a2e61120acd0050e9a40640448f028187062c80080231de240343a69019011201dc08b884b202a106c06280c10186057480d93a9094e01cc80483250c06056474e83fe82bb062c80080231de240343a69019011201dc08b884b202a106c06280c102ba061c20180730c0640220aec41b0f9e1f4c932872102ba28c418f80031cc9062e802874d203202240d741179e863bc480682e105ba0b6c80f90092016180412e92ff0ee61f4c08b90150836515a08bcf431de2403416e900904ba0b8480f860105b6402c97f876f10121ecc16f9011200a062c742804d011205cc292831f2036577c432876d06ae154c08b418ba00a1d3480c80892002062c0d7c1752641062e778900d05ba402416f901104ba0b8480f86010182302a0c3c08901e61d3480c80231de24034782901f109603c480a84a301920ebc80b415f8f92535a08bc1bb2005032620d94c880f30224039970920161c5c3e1802301e20bac80f849b13bd01ae0898f04809b00cc13b901500f2400c026848d093a125c80d90170ae2115a026c025005602240c3901b00d6032480f84b501e226ec8028277202a062c8048e7700560094064901f030e406c8dd900d022e01347a18e7d240d045e064901f031640240c3901b004a00ac802804d23763d0c12c900c819340140af806b030e406c01280792006045c80693bf2032062c80480c904ee4054302802b009a53e473b8f43095a4e1ca2b8255202e1f44803880b054e3c64337415f80d6061c80d802500f2400c08b900d277e406413b9015031640240fc80c9200a0134752411784ee40540c59009030e406c03580250056401402693a71e8638cc80c406b8316402413b901500d6400406482d9022e0e3480f86050486404416f82e5201a402c71d8e3925fe40643b987d32a1a0eb480b923d2025045e077818b2012061c80d8277202a01ac800811701821d347789019201a0b4417082db02be407c80587410c0a06ba1c6c18b201201ac80080c9022e0bb417390112016074419193a085b3062c8048187203601e4801806b2002032408b8571202e027416c838d203e0bb480881d127010e3616c80792006061c80d8571202e154c0c5900904ee405403590010192181412184472022190c172900a85b303bc0c3901b00d6400408b80c10e9a3bc480c900d05a20b8416d815f203e402c39d87d50719062e802804d1e86062c2fe806b200201a416c82dd201a3bc406482e32016026c174901103a21f3498982771d6240521c6c079200609dc80a85530ae2219c80b418b85b20b748068ef100d64004174901103a20b8c805809b03150b661c68277202a01ac800811700620aa47a1841905b217f420187cf24ca092418f95d30e8510162d484be871b061c80d8025005640649d3900483f30094015808901e61d3407884a7203106662fe824a830f01ac13b858d00f2400c097852682cb05d49ca9004801f181471d800e819b39f4007d467001e101203cc079019a407c012802b01120b8473a8199019a407c03590010396026413b901500d2032424684af09521cdc80b90190fa6059203cc0cd203e01ac80081cb013209dc80a80690192403477881870e6e1f4c03c84af0952405c80c8165875e39fc1fe4079a01a3bc403590010396032404c8069030e1cdc4068165201201e41919011019a407c37a901b00d640040e580330b26154c2ab8558830f01ac8008165201201e41919011019a407c13b9015093a1bd480d4079a01a01e413b9015004a00ac0448751201a3bc428f40799de2033480f8165201201ac80081cb04ee40540648117006603bc17682e72022402c191835900f23ba428f40cd82ca) (ReplayFast.packedGroup 6 0x1c80081d1001e26ec177831f000e400400782a91e8612dc20f811501261ce40ab8175024e1c843f584c50b5207ca093c2a9024d024e1548f430e2e024a08bc0072002074400780f305523d0c03388150e2e056403581170e7e40320acc9bb001d045e003900103a20aa47a1800f01e6035c06a804d1cc201ac806900f065a0334803803f04be090439840cd84063a0a035cebb001d00a60078007200208d480880f3009a022442f834720060c2c0d94007801e3aec77580070e2e01ac8048e7d0a3600a480d4007809a022400384c302e5001e806806b20120c7c19082c905523d0c12c800f093a4014a758e7701861c1c00394310ee501e600780f3019901ae0268280805312743e4800f05523d0c20184191375003e007901502ca00a42588117203500a60c3901102ca0564007901500ea0aa47a1806b00f2402412c8089005240040e581d32006406c050925302be407a0c3c165001e061c80a416582ca40640ac800f202a01d4035807920120b241548f4304b23bc402680890376402c0d790130082107c0c587310fce1c5c04e800d0bfa4bbc80b94b7047a12ac18f94db20220c8c800853902e506be0dd900b0146059480c8159001e405403a806b00f2402416482a91e863bc40338089076606bc3e6809d202e12aca6d80f120220b9c80f8ee500f24024750890a835f06ec80580a302ca4064007901500ea01ac04481af039e1034a6d80f120220b9c77241cf80d601e480482c91de20aa47a1806702b2003c80a84ab202e027412c878b051603bc0dd900b1cc21454b9c41bb82ca40640ac800f202a01ac03c900905920aa47a182591de2019c04d8e572a1e1f342fe880b0e36062c80983b3035e52dcaf3901729ba407a0d7c2a91e8601ac03c900904b2059480c871b0316404c00784272029062e020841f0e0505960ac800f202a01d4035807920120b241548f4304b23bc40338089094a059480e802301e20b9c805809b03161f3472b871b0bfa5134920901283170594007901500ea1294044901d004603c4176818a82cb40740b29017203e003c80a84a502b201ac03c900905920aa47a182591de2019c044860108561cd40c5d011030f07440ea89b482cb003c80a8ef70bfa01e4007901500d6407c0b2901102b240241648ef104863bfa0b2c00f202a12940ac82a91e8601ac03c900904b202240afc42b20390566007901500ea022451a901f02b2406c24984992032405c21493090cf252da0acc00f041900a6775800f8052033c0074155863e0134044817502aa3ada014c2a91e8601ac778807920120b2412c8e7d055a4072007c00f00e2056424b849d202e00a480d415980d601e480482c905523d0c12c8ef1019900a60ac9019094e0aa47a18089261200a420784151d2628e4270402980d601e480482c905523d0c12c8ef122ae407c80e82e70c06402c97f877325de1f4c38b8401000e3c32007c159203201ac03c900905920aa47a182591de2400480780290bfa003c80f901d0046106c156849d203640142dd815f20225944929415f84b20c8cc87876f25de499438b95d300063c32007c06b00f240241648ef1001d00a6035807920120b247788029203e003e24f800e8053056480c806b00f2402416482a91e8609641778089203a12a4301841b121621b44359017203640142dd802920164bfc9778717289a404c217847109c100a6c88802913b24f5cbd8415980d601e480482c905523d0c12c8ef10832124473e87008193019c9fb407982b20bac035971d02b201ac1548f4300f21ccc16282eb203e0b8c80582e92022057c2078ef105523d0c0448165030e1c5c04281750191061e3e1867082cb0bac80f84a11db2406a0afc2a91e863bc4207809b00ce013432190171c06404c02080810e2e403c802883f2002074440a849f202a1344abb407982b20b8c80582eb203e01ac77882a91e8640741328079200e4e2475e86430f1e405c38d8e03289a404a03cc06b02b240741548f4304ca0b8c80582c500e63bc4026820300f2615c8098421289a1c7c0af879105ee40141388b5527be0d920afc2a91e860994701901308422e0a03cc20300d60aa47a1826502b20b8c80582eb203e03bc0708073009a405c3218079289a404c03080370766405420d8b8282b301cc044815920324c2480b816502be40520b2c159203201cc04484a502c9057e0ac901900e602240af901b094e059653880f082bf056480c8073203a01ac1548f430112008c07884a9203e17fc166886d022f045c807415980e601ac17782a91e86022480e802304ca108c07881590376405435d901f03f212d425782512036405c18f81af1d023c54a6b80030fa61c840614159a03a01ac25b82ef02b24054309868c82b317f424682a91e86108c0358ef101121aec80f84af202e4ddc98987d30fd21c8426298f50b523c4c802406ba01a01ac80e4117907a074c80040c388321c0a035c2a91e86008c03585fd064a030c80481872a360b5c803803f022e40542ff841b203e0204257871702be405a08bc2dd0315030e035802301121804301901f202a0b8415e406b85523d0c035807320120974474806b018601d4039861b0dea56e2061c2a91e8601cc804825d00ea405403880c32002022480882d503a20ab4b2b849102ea4064064d321200901ae01182a91e86))) (q (ReplayFast.packedGroup 6 0x32ec2cc8cb70a62320463892bd10b618ce3e098c08c371b24a5e46178b0e5cda302c3e70e51112605984488bd323149f545e582821412149c06105250cfe19f81728ae71afc3608dac84ff1b1413f456b85860ae41bf990a8ab30f84b12451fb2661a3a19ac5c126cd061619a81852049136e181831a898b4b0c33a86db0662185a261c50f029513061a0834305d263c2128c2e904a106662e3819889674b04c1e44a98d9a1b52235c21f08d5127e3708309108d11ae36188450dca207c3ce846a890b1964110881b0f2a11aecaa85e682f714ec29b8aac80d301a4033817a888f1b0cbf5442b9b065fb456144258d865792205c22b045e198c9ac4401921a0d321ffd49313a10fee35a830f061a567cb1243e98ca260621d6c3e132290e3630f86cb0f190cee3d387fb300a0d7a192c4ad022d0c8e191832517110cd6053818521aa0a548754325aa320c8c1e58b7e864742cca8c4321864204ec0a08a8e86432bbc09c8c9885ef60e436b42e38916160c22b848285b34f8c37d42d790721a7c2f242d58be61744b6c42cd9f2654a215ed49125750ab6823846122e10aa602b80b8850b5f6c99b4281897611acc1b415f843e057c18e427b80a6023a13bc6e12b19090e0f492c284830f0c22a420d843e0806181878c83f7198491741f98cae19446ef41cf8ca254ea0ddc95f22923e5c12a9152835f0e1450d419987a63d120c5c3e91c79061e34f923082cb04e4b3d40d782ca1b2c70892c302ca2e740b28a150d963844073818b030e193c366816519ee0e6c1cc8a1501ce035c32c8657183a3774764939125420aaa0c5c165193e059450a86cb1c22039cc908187b14a383a0b2c0d726f1057eab785e882b31b640bc874910b1055e28e834281af19d406b41558cd20ae416186f106fe15cc24341278916121c08bc3b508ad035e3658e111c361b2c3668cfb0b325bfc6a2942307360e0c50c8a1d0d3a1af4c9e84df224a308417d86630d1d033609d948c818f00cc7b940c3827604e46494093a6822a42002c00520b241441469056811343f485681771fbd01e60eb98d680d70504b038504809b199c2fc4029a4ba5d82008c2c3078e08549f6400f8d6a0cfa006c49303aa2052005c0592bb5001e17694fa800b00148e982912325001614a828f2311000e23a94b100425bd2000d0050002003c087900d05964044163900b059a407c164900901a20aa47a180031d661c5a001c00f021e4034001901500020b2c80882c9201220ac751400380020b2c80882c720160b3480f82c92012396426d4001801e00040019015200a53ac24989f08007003c24889ba800300040029009000639641548f43259e3be2001c005201200040018175201e0cc41a54003a00a000c049871f0f221c5c3e480072002072c8018001000a4024035900d009a002c19b80c7202a00348038117001e03cc75e400d801e53ac06d80d701aa01347308203019a404c0cc82768017003c00180930e2e1de400390010396400c0008005201201ac80680db009a0224a7f900b1d4607fc75a400380020014804800b000e400400780f305523d0c03392f9000600fc2429007063e049a005c04d013602640ab400585523d0c0448005200e07f400780f301b6000400580290e2e4bbc11e831f001a1de4035900d1d6a402c11f800720020044a63958b0396400a006c005200e07f400580290e2e4bbc11e8001001e03cc1548f4300ce055400688148053001480382a91e8600fc005800f01e60204802824129d50016005800f01ae0aa47a1804d200a53ac0ac87170316404c002877325b21f4c014809b013a402cca0901680530aa47a1800f000e400480294eb01e6577480d8519202a10649fa80c2800b002c00782a91e8600a480294eb02b21c5c0c5901300c200143f2810f201a0004079823f047a17f40aa8079203a4054142827b084e579c80f400585523d0c0c59013001e035c06a804d03f6001401b80c3076640520acc00105523d0c00390010052002c00780f300ce0134977800d102a05540e5939b02af400c08bd4ff2015003604d8099001a402c80183fb047900a6035900d001600040039001001e0aa47a180110052074c80d900529d6031c80a8e330dea407a063c007084a4002049c00f000e400480294eb03a6406c07982a91e86021473b820c805301ac806800720020aa4b328f428023001c800800f01e60aa47a1809b0132031c805900307f64b7a005c00f01ba036c06a84c08003003c2b5800105523d0c005825f04b2024c80382032011002e00780f305523d0c0338007200240440e8800b0f9a4c9c39e802920120c8c08b80112ba500a600082a91e8600a401f9007024f080c00780db049100a60008007200240440e882a91e86019c00780f30016205438b80db200a53ac4a68127200d002e0009011000e400400780db01ae013404d809d001a402c80b800b200e0814c2b9013012600a438b92ef022e25348044117864608f2049c00f01b60aa47a1825904924022014c00f05523d0c0c589ba80170004003900120220aa47a1825f0016402419188c280173954000d011001e00a480481170126404c4dd804d0136402c105809d202e003c06b9857200e002c000831f000e4004035900d024e1c5c39c95d2824f0aa47a1825f001e03cc12080808127003c2b581170016) (q (ReplayFast.packedGroup 6 0x34e432889f09d7748a43188eb790b2573c4098eb58706483231fc37f32d234ac32989f085b35e1c51782610f5d045e16c837f022e18ec04981410c7e316216cc37f022e18ec18f80931d6a0b6462c4eb586fe045c31d831f012604e475a82d915693ad61bf81170c76024c297863f1a6d3a163778e849adf172cbec463f863e0b66913967510b20e0c40991810b5a163416c463b989e050409c8d0d093f14bc5554117929a5b4c08b814118d206a427283090dc21b3435e958d0dae21443d3849f06c618fc321411781262534b6986e10d9a1af41bf86f12b1a1b5c42887fb0c76127c08b8d790352158431e8d80822f1bc436680932da6253418484e90a5e045c56598950c8518ee27181171b021b3436b88510f4e0c2418f86d10a5e07cc1a7863b31ca448c1c19181036d18ee0d48c69312a2b1208bc6d102661b3436b8859102621443d386e12b1a19443298117035235e46b788ab1b0d045e18f830931ca0d8c1c1863b0c82045c9068d7a822f144429781f3069e45a48b184af022d3ace31398289d631f0c2b54eaf83b60b62752c1a91bf205046534e819d0217ca6b8c26d1ae13a8e95d8ca69d4300cc010814e9d3b1ad4b434e999d2618b43188d649d274ccc5b74e85a7221a3a740d485044e17ea73fc46f2f6d39f665e8a27189d39de368834c812714d4049442b885631cc6c681691cb1058e070984102c539d663081411a7d058e97881629cdb03d4aa24e6581862ba40a08a889cbf126c9804a3d827228f271ecc69150262446334a359c7a28d453f43ff88be0ffa71ec139027631521ffc48f24dd03360e0875d0eb24a2c94c95e08127033429485310a6625341bf86f10dde024c71e81412d56166437d83831cbe2bf455e955503520ffa72fc1412d5625341bf8e5f1b7a352499b879b0e9239860be807b1749397e0a0937d2aa938f6abe8e5f15d22bcc5588ad1035216644e887a92516214c71e93369cbf04e467d8d3f313237e267dc3a10f761ef43ca8853290d024e0498c77193a166437d83832b9e1894adc8c988127397c4978e33027624cc2cc86f70df62a2453f8a8305da0e0c0d480931cc20e6c53e8cfb31c9024e27286df2a4a13fc94d87ed26460d8432080929cc30f1c1e58a85098e170c9d7848a9cbf397c53f8c570b321bec728838326f9397e2d485990df60e0c72f8ca731222a4a72fce5f01ae5a9a72fd55503521fb43fa932310b2520c1af4e59ac0e555271ed2bd2b720c82066c94d06fe0a2c29480cd1c7a5bcc6bc8ac31a1a04e42cc86fb060606a499b838331c103362948c6918ce313c54086df09ca166437d81a91ca203341c187ed25324c8c2b08e5786c2395632086429c7b14a42998d8d1b0638cc68c95550b321bec0d487ed07063f0271dc4e502824a7a71cd6ab1a1938de0a097312ed138ceca8813b027232726f1c2610da5377e3708385270537761aa91229ae30bbc15c40ada8a202b267dd297244d32ee700852f160932de1c298e4996735c41e58d62995b425c7ab8265210d326e35a84c0991f242494781b299030c0c10f87b098e30504a954c1d95ae194456d4c0b8ca236c259ecdfb0ca237fa571caed0ca22bc2035c3cf00d52a46af4988b2872122a516cd6d2de63192308c6eb0c220d1a4ddca2d266d25364dd837f09e21bc4375859f32ba45ac37d894d073615d425794450786572c0d98527006253a430699690bb126ee1bf86f10b3e26ec8b54a718282625cbb44a3d82822b0a51cd6f3199128d60a08139156128764f8864294330504b4f49f1828234f24f5d5970eb9277e1808141070a5f724ddc6fb03c20b624dac6eb2ce663b24d9c355098125ce04790ca92bf0854b19431baa960c6a4a7c6530c852536278859f22d61bec35c81e11211252ead488e98a365114a3648df98fa5bcc6e548d7ade6381245ec1a3292921b662d8d392de6355a435c6b10d6e3e1a2d2c5a529d9219e09681b890cb050c0a2803690bf5e04948485d87863c9a424c41711ad211e32a9870907f097c7de483d892a5ffa3b7c76f258520ae12c9504902b125cb1f480b89222b8a2dac5b512e520260ec8f028fcf1624c03417f82fe49c23f2c0f531d11f6601d990c8fa31604a3d47c3820e651a3dcc66330e51ec632897de8f5f1b0c6f147918cae5f423c7c6bd29011e36360964e8eff19dcc5747798cb227aa3b7c9b32ff51db62e8976c8ed70c34b7e47558c565b7a3a9c10328b91d4635e86c3194d1d3602e87b88e8703dcb22474185ce51da39fd62f23e91cf6174824e8ce30f4ca5346438e0632ec32186710cbe5742338c6430e0632ec4a5894f31465d4a321c7031976190c1c186708c871c0c65d8643195a4b0c37d8cb70b1a1b2c93f47038c8632b43818c8f0e7a12ecb96473d8a5a326c3818c8f2e5a0f2c3218cad0b66203c3f78505027614ec54847358b3e45ac37d8f772b511c0e29d8703196619846388643195a633c330864303e62a4429b852d1902326c0a5813b212e141421083c71eae09ec2fd47038a762cf43818a908e67092ca8d85d30be91cc632f992e8e3f1684a154707aa3e0dd2381c537190214b403d8c9b079e04ecb994701a6c25d449a546fdaece0c2c1c996ae8d7706a4bde40cd8d82033233fc669147d19ce363961a8ce3573c638466f8d7e18842e3865724be6412321d80f0a66) (ReplayFast.packedGroup 6 0x83408b86ef188a247461d8555188e0ffc30f876f189115561068117012630ec62283ff0aaa31243138b2a8aab246448e98a487e7024c4a6820d05b2045c09986d106fe1bc4295834f07e6311461e8c47187618ac1ff43f38de20dfc4a680930da204cc08b82d9041a0d3c29584e90a220f1c35e86ef07e60f6430885550c8631f449497590c3e1dbc63f461190ce06dcb5680ed03c660940f0861108191556274818b0de214441ec852b124a0f1c37586430aaa31b44a28ca930820ffca3586251d3a23fa1f9c6f106fe253404986d10266045c16c820d069e14bc0f984e90a2214ac32e83f3003a016c0dc86d106aa640a32ec2d90dc2083404986d1129a1bc4099852b06fe045c1a7852f03e613a428883c700660ed40dc86430e1631e463a81a90cb91c2e35e855519525c8c64545558d7a18acbac434f8a5e07cc295892509d21444c3788ab07da0d3c45987aa869f14bc0f9852b188a30f46218c3f069e12ec0d4912322ca5f240db420d822e04cc4a6837f0de20834385855509d21444297852b30de0fb43d689a30f5604e454b47ad8272221a3d5c4e9308251aca3994851d3a06dc07681e3081a609231ec9d106c60e0c454981a8aab0b641068093129a05046bd8d790c7a155434d946f035227441c1979f2a26157a2aac69b03520c0c37086bd0aaa3604a3783630c82560a31ec20d02820b644a68d790352024c6bd870b06061b8435e889d101e228c3d487ab0f5a200437285611b0226b44d486bd0c7a20ecc528888915319046c048a383523ad44e8489d8f4e1fec4e88897af721572444c6cb1afd1c2e0a0820d0e1614bcb87820d0de204cc29786bd09d214441e3852b112e18acbac8888912f04e455f488982722b2a385c20d1afa18fe31f86511b0118fec908b6a841b0b6435e894d041a14ac0a0863f0e160ae40d48df332422e42385c20d0a56050409c863f15c614e4106463f8dde083416c86e1129a14ac31f959d042a597c35e951710a205041bc82b9035237d43658de3172118fe0a0820d0a560b6408b863f042a0ac499a879b0f3a1e54409885b0f761c2c44483a1070616bebcf85ae9113024c0738a0117260e246fe87258d96189c36945af8b5e12dc9f9470b828225ac4b383a10706460437c8731146518fe377965f02720504106852b0c7e0eb43858b990c4e3822385c52b0ca614e456f463f8da2024c29c81f30c130d548b344e7901e1eec76543898dd61bbc23795a30b9e60ba106c14104190c9675a95ce841b139c4a6820d0a5e1bbc1928da907120ffe75b86d8871327f4312876f1be90c9616c84e7026a04fc106852f0d7a0a2c0d482b909720e0c1c383890c7e18244e489c50df616341ff8279074e0c940e14609835212e41c3862b0c62182499a879b0f2a1d8440987bb038660dc1d380f70e4918260d484b9070e0c0c377870b0dae1a6c30487bb319918263d387fb06c618242b0470b8606214442c885b0eb61e9c40987c103860d8cc1b83a703fe1d9a31fc3030db25a8c428885b042a1d6c3d387c103860d8c1d380a71ae1139e106852f05b2024c4a684e7028206a46f844e782820b644a68093041a14bcca584b907060c0c3708df10df616345c986310db25e1c42887a70ff60d8c2af86411bfd09e618186e10eba1d643b1928b25324c8c37293350aba157c1b184e70c8207fc13c46098c824da2192c2ef0b1a25346d481a90606029c19285af101e1e543d39335314e0d8a192c0a70de21bbc25b84671b3a122c192848687ff1eec3df875b0ff6204c0e1855f0b5e03e41ff44b994520e8215cc6e106f25674372947f05de08543b1826d0572029c0e142198ede36ba106c20d05b21b8408b8133129a1bbc14581410272086425c863f0c1222a43b78b068c7f04cc08b82d90dc208340a081390516253410c84b91112024c0f986d10d7a0dfc37886eb0c1218fc2e783550aa213a4c37946b2ce6219c891807d0352027cb008a9e8c7f04cc19088ab15ca12ec7ae865316191826312898c89732224378888b15ae2b4454c986f115613a42888acf07da6104a398ad90c7e2b6a10cc6e10dde176c10c888b0972187c3b78ad889733074bc342198dc20c0c31586d92d465e1cae7885110b2216c10c821f0ca20e1c1c4875b0f4e204c3e094710b660e9c25c84bd263a1e2ca3c81a9112d083616c8303022e04cc049894d06fe039c0a08139154222744508aeb15ea2b5445181a9027e04d45638b010d96189495e96a310a2215c3d387fb105227441c186fb23021be42c6851b036e19ac2ae89f10d4a139c57f820d0e1618224f8c6f109d2144437583ed30de610435c813129090b66049837f0c760b64297852b123e27c475ec139156927c61bf863b05b214bc295891f13e204e476c858d2b721bec55c83831d793b662d6881110a648a45284ebd8c4a573a4f8c1391559247e1bf809318b20dfc48f86ef13e21dbc62e49f186fe3144759898d9d7a263216cc37f0c76253404982d918b2315c62a84e513e20f1c27f8ed78fee1fbc3e0880f1d97630c2d649f186fe0b6431d809318b21b444f8886d0e522cb462e86cb0c4e3b1693f8ebdaf72573a4f8c37f129a0b6462b8c55146a27c43288a1c93e35d1c1e7853918a10b660a082d88c7f194cba442d986fe2d644a6837f1a6a1b7c31d80931a6e0b6475d8d1d0c7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ec0f981a5027201146a08db5173a0a1699b807b253a1e6a022c1390a6e1bbc02282d5043e0c743cd8749299e27344e798a2808b0a1402282d582f22d6a142c5370dde36dcb2f95a30a5a08541e3962b1b51011603d804502fa0a146a141a58126253408b853b03e614dc3778a5b15a6069457b965f0a5a0ac40a5827b1cca32b20d2c37f15660c0c317821f0f622bea08bc1170a762a2208bcb350a6e31e40ba807b03e60114650852d0c5e052c7329096808b05d429b86ef2cbe14b40a5827b01863d5a004c2d5008a069400481172afe103c312863116e2008c46498a51d250c161d985a508190b56377894d022e069400482d5266e1e4c99192990606281434d80d70352225c1af42d5a66e1e6c40998c92cf505e699b80e78f2a1eec3cd806990263b2a022c1a5022e00240348045266e1e543dd879b10260e84b3d838305de16ba034c94d008a0694004811701ce14ac6b080690a5e2afa073d6ab266e1e4c991929906061b849558d79035218f2022c1a50012024c4a680451ac636142958e3b1af501160d280090606045c4a680450352035cabd404582f2069408b8009266e1e4c9918303196e011404980e7129a36d450a80d719ee599c1c4974d1c2105e60d2811700124cdc3c9932306060d7c1c194790f361d8494c80450dc2024c95581c5014e0b540bc846330350b5637d858d0abe19046e14179834a045c00493370f264c8c181835f07064a64049894d0a5605e46e984e52f4105e637886ef07c20b52022c1a500120c0c08b8093129a01146df8e0f03524cdc3c9929926460d7c1c186fb0b1a1574272852b1bf501160d28009022e024c4a693370f361e743b0885b2e3e011495d8e10808b069408b8009266e1e4c99180450ca2024c4a681790352384a0bcc30301ef56241af4045834a002418186e1022e4aaa004c1a5022e2f34004809306fe03dc69080450c622d7207bc52b02f101160d2837f01260024688811701ee352c32b86d90c3a214410f95cf0eb601140e382cb02b33d54985876881ef05e40d2837f01260024688894d1a82045c2ed898f0a5e1b6430e8ab510a22164ae781590eb61e543fd8749008a07040e382cb039655ac18c8305060e05f407b86a900f61ed498087670876156a233c6bd216905e6049837f022e069400496ab1a6d00264a681a5022e00240bc837f034a045c71c417986fe069408b858f02f2427c65e417986fe045c0d2858f179a0a2c18f86111a2a1b2cb6e86d710a221643ad87491026127c056c17d02f207040e385b301fa00fc97e8467015918461bf80930b1e045c368852f03e614ac68586331a2618441aa90888c6718acadc858d2c9518462e789b48b1f25340d2811700130024022c3a726aa1eec34e915080131bbc177804500120c743cd8813271616ca004cbcd19f60b2c2ef82610b1e1b5c34e83190f361d8440981c1038e51c42d685b3039a124c233874300121d9a2c7c85110b21d6c3ca8813038e0c142d984670ecd011667d82cb05de2f341bf86ef05161b6430e885110b208543ad88130382071c2d685b3039a029c02280f7096e124c233926f1302055434541a5822e024c4a6837f034a163c62c8c4f18ae18442978c548c235554a4585ad0fee1634319458f8126253408b858f193e184464a87ab0fda55523d5c6f1129a024c08b81a50b1e18443d58c9f192a13940d486bd253251a42ae84390b1a1eb4428875b2a2e07140538463288632223d6c53918f64af4adc8caa8f57327c64a84e503520f1cb1885028b1f0694297894d0b1e31a449d8937022e324ca4585b30b5a12dc2c686fb07063b2474296750736310a2c7c1a5022e1bbc2c746118a5e06922c7d2bb0eba1d8c3b087f1102e1efcaaa98cb0a5e319a0d2c093129a045c1bf81a514fe2a245458a8103520704245c7630ec2205c3df8eca88bb16342d641a581260dfc0d28c59189e11743de88111d9511761bf81a5189e253462b81170fe2555448f852b18a90696049894d022e1af437081a518d6327c0d492bb057a1d643b0929926461efc1d083830df616342ae855f0d5239541b141a5929a045c35e86ef051601a46348939126a0ffc22e81a3034a163c0e3848b317e583c1bc448b929a24ec377848b0b662044429876f0dae16463658ca28917029c4a6893b126e1bc437784b708ce321c7648e850916121c2d383b52a11163e3ae87630ec21d1c40b87bf02fa16b42d983a1074e03f4249838704ca1e2a22ec1c12c1a1d8425b87bf2e8101a637086bd03524aec15e875d0eb21d8c429874725324c8c40b86d70db201a40be85ad0b661a6c34e842301fa16442c7856106be0d8c04e845d10a915560ed9180841b04249d841178126083408b83f3804624fc1ff892285b306e409780330c21045e1068117124a024c1f9894d0f560b6464a8c670aaa0ffa3d5cc69193e31e475d8b3485b30b640d4820d022e249416c86e10aaa5e1c36c88510f4e1feca3497990b1a1bec1c18e568aab1bbc2aa98a50e173acc63f86311675045e1f981170a7224ba08bc7ad012608341f985390f56319c1ff811707e6083437785550e162cca3d6c093041a0fcc29c87ab022e1bbc09d8a8107fe29342aa862707122a3a3d5cc9502762a2a385c6270712326232ec6f9307a5e5a2aac76f0aaa187c3138b388aab56dc65841178126) (q (ReplayFast.packedGroup 6 0x62846a440458126002405680c3008a0dfc37580cd026a2d9429781f3157a0d5409c908902fe0c643cd8749299e09e20bfcabd16ca13a417f8301198613040bf8f8b00f609e62958d28826b02b4004894d018604d45d282790a5e2bf213cc1170a5636f209ac0c3034a06a4049894d015a0dfc25c8383230206dc29781f31bb903360d28009129a02b406186c306fe0a2c6fc8a0d141628445078d3f035212e415c8383070e460437c86fb0b1a12d4066813f026a09e40e180a7146638343298ddb09ae049a056c1a501860114049894d06fe0a2c29682b705aa02b41c4853b0a6e2bbc5588a5905b22b440d48a9d0c52118a1c4ce3b015a14ec0f9814b0282294455c85372e762ab2056c6df02ea04e419d81f3029642241a5831f07121094bd687f70fde1d2c3b1879d101e02b4bad43899a762d6429b973b1a390cee09c989885b30c0419d82d915610cee27281412a9d0b561bf80450a5a0694061894d05aa34d46fa85371b522e4408b8ae92fda0e2467542d5856e06944a6809306fe0114061853b028214b40f9814b0a6e0cec84b842b05aa045cb9d8d4488572be43148a5a8677347c07398a0856f2534049837f008a14b40d280c3056e38446a08b9d1be20504c5087930f3e241467b97ed03e6052cb9d85371b690ade29682b71a9a14ec69b814103e6052c5ae85372e76348215bc1a91c7637f44dd813915d65fb46768a2b0f522e4c3d18904834b030c0048093129a0dfc37886ef034a34446c28d91035214b46bd85373142050427287930f364a643b087f528d226e42818439014e0f1c2448cb2834b0adc4a6837f0012363468781a501850ade15b80090676360c1458d19018614ac6b5852f159a045c5ba42b786fe0cec2968d0d018614dc6af8b6b022e0ada19dc0c3001225341bf828b067610ac0d48d1888570a2c1bf894d0012030c19d81a90c7655543fb87ef0e96203c2158aab2f9a15aa215d7ed09b50cee27d833b0e8a203c2af831f0ad605d4bf6842b1a3115ae36f86c30ad61fdc3fa87630f3a218c0a09337063a02b4555456b828255522afce3b09b718ec73e843baa96555219dc4e50f4e1fbc3fd95550aba18ec2c6977f13a10b660d4828481ef1b7c3708c568187011407b852d06fe14dc04980c318a2317429d81f3029628d4b9d8b2c8187011407b852d06fe253406182d90352328c649833b2fda310c59a8389870a4acc482433b929a03dc29b80c3035231e40498a8903e6011465184fb0276052cb9d8b3485b331a40d48c4e818703dc0228093129a0dfc19d852d01860b6462740c38a76163429b849f01862a3c0f9853715062a2421d8a7e818714dc2c6849f03e614b40a59077064207cc0a59077018614dc51a8389087744bc314843a867703dc049894d06fe0cea24fc1b9036e5ab4097803301da10342934363afda2a0a19dc33b18b2327c296853b192a6244545433b8c8603a419d852d0a763994a5d85ac86770ceca88434f8d7e5d6219dc7a70ff65e642ae855f0d261aa441a864106c6163a07bc093129a00241bf86f118e6329c63081a901ee190c19d875b0f4e1fec7518cb72f3215740998c9d0d260d3ca8b865119690cee004809301ee544465741278de21bbc09340f78b1a00244a68ca70df60e0c63994d506fe31840d487a70ff60d7c1b086950d52545c72a8560808b5c1c004804506fe03dc630894d194e06a46399589067653520b4c1e3036d03de004894d008a1bbc14586c3093e34646c686e1060606a407b81691b061394080835f07065e7cbcc87fd10024a2c3f884db0a060854b2f88630bc6365a080c7a90fe2555207bc009008a0a2c24f8d19129a36340d483030dc21b0c377810110c24c8c07b41019b3619443298d971aee173c080449f801201141bf849f0c6615ac66186112ad515ae022800906fe18cc2d784e90dd61dac4a68d490dbe127c36186ef0c220c7418c821505fe51cc6ab8d5b0ca220d49c197310f760e0c0e383a70df2029c177856a8c67127c319469db132385231ed56b255a32da2d7c49f00122534022837f0dde18cc6a48d3f0b5e139436f86c30f2a1fbc41a831d0a060f1c2f195a31aad18ce99b86118f2a16be3dd95890741127e004894d008a0dfc2d78e751d4a127a2d7c139129a0024022852f15fa0dfc55e81a9093f562425c42b78a762b0a022c045093e0adcc4c82b70272050429686ef0a7624bc44a98a2893f0adc022809306fe1bbc24f85af028204e4296853b156116be2d7852d0a76052c69b81f32aaa1fdc84b87c10f3a2d741d38261063916be296853b029607cc84b80230b5e2614c5145afb19e555224fc97712f6628a15bc04501260dfc15b8c59093e203c3f7853b14fe39442c7c52d18a9127eb8385ac871331dcc488a82856f01140d48537056e318c1428c3d2fda2a0cc48852d18ed0ade4a682b70a5a0b6629d8e3c856f0dfc4a680930a6e01140d4858f08761bc437586ef0a5a14ec24f81f30712052c16c90772b82597c15b82b104f623b4890458f8a6e2494377858f1246628a2c7c52d087618bc24fc5370352118c29d838888c75fb416c81f3225d10ee0d4828516565fb452698910a5a2cca1c4c1a9050a29f4c488c40850b0e1438a8cb6808b25341bf80451a1e31a40d2cb6d0a6e358429d8ac5022f04e414240458a6e024c4a6837f022e) (ReplayFast.packedGroup 6 0xc0c2e386cf035204041af97b925250c262728573107618f40d488a9196e1ea49458309144e31fa184c5c7061122a60d48a71187918f663e90b919ae06a431e47db803225fc6918c51314634945aa821f0c465b9469346ab8032628c3ed92c286130c2436786ab196d112600c955f09a619842ce93910d161124519435bac7255bc9b0431b89ca04f418d975481af0d6c68e8da90352035a451c83b1072560c429858d0abb5c7cadc8dae81af36cc6d6883b1b6231dc328974901ae5c1c6d7435b86b6237c2ae8dbd2de631e22aec5730aba1aee32886ba913f0a24c8582e50df1157641d8c710ab92276b798c7c911319643288c008d77190cb798dd08abb139441d8c83224e1aec428858d2e3e56e463f435b9a520d66b798c5084330d64b3040938ae6024c68d8da11b4a2ddc328821886b315744114219907620e4945889e81270864362857306b636a46d68db10126138c1ac95e31b5d0d6668e8d5f087e195c41d884510c25a449c1882f25320d649164093812610fc672435b803215cc1ad83d31112228c4e78dbb113a36e4c5192c30cc60e0c5fc88a909fe1aa489248a98fe6207cc069128913b228c6dd83d316f6188cbac48899a3e156c693435b9b6e13941ad95b90b1a48e46e4435b9b6e13946e38dc90b960d6c04986f686b710fc329883b2b4108662b982191b3a367c2728da11a3620ec1ad95b90b1a369432886ba86b7369c6d08da30c3e1b2c6d2865111110bde316861f170108662b9883b043236dc6d48dbd2eee195c41c88530fe20bda10cc8a90ae60d6c32b889d1b62272c6d9843f0b92527c1388bf7115a198c10c48af8cd621ba44ec65710762272349c43f0d2522b641d96c686b722a42b9883b1b5a372c2728dc90ca610fc46392390b1a56e46e386cb0b960d6cb4848a99a46347c68e88a387a6195cba3489fac7231d22adc43f07a6139445787f30fda20bc94c97e52f8a156a44ec4e507a65492444c83b0da92156907920b0aae44fa41fc0450de520ee42a947d0dba35a41c1883b111220fc6d8839319b6286438148978b0619fa444c6dd107e36c43218141111122566d9980b1b9520fe36e852f15b6190c2948139107d2246541822115ad20fe36e86a31ad2370c41f864291131b743718643179a3742443c1411b6521ee2cb86f690cf0f4c6af48558dbe1b746dd4849a8da6174ad4483f81ce0c6241dc6e10dba349a400c6df246d1c4e089938c8b2b04ccb3340e58d2e1a84389406f8cc20e1a032c57f07f1009e3299556804b1604a52401980ca009c00c80e50b2a4e5403780252aa60d54296892e804b009c00c802529c601ce296835480df01cc03781ba8b2b0194039806f132a009c44f42d58b2a56a2032c06511a20b5429b88ee85ab00643688355004f14e401340758c8601c632986d4804f006403a834900ca5b44468892505aa019410f89d5043623ec3338215004e01cc038806f107e623cb2f86b513b20d1c31386cb2d9d0b5600c8075124a0d24b68806511a20b544ec872510a21e5499a960512f90b5603295fd13aa277431696e480eb019416a80750a7627823fec6df10711ef633482c28f6b195498140c1818201fa338d7b92ce9186632b867085ab00642a7834c80eb39dc00cc0190c3201d416a88908c33186400c887b00eb14e403a461980ea186429c84fb125d186636d8075003214e4b5588b4803305d403a802500320b540a685312c410b5629580758db65b44013806500ea0b544ad407580e601c41a2893d0706019403a807307421ef442986190dae1b2c4ec42d5924a489c42d87c12c7a0e9c10a82ef00e601bcc25402785aa26dc3da8019004e57f411747b58f6a01cc03789db11910b562fe87fd0da260843da880100ea01cc16a48018f6a01d403980711002255c1a2920510231bd429348018ffa1ed4039950311911ff64df86db0f6b064c4d147ad8f5a1ed4716862f1b9d1ed631486231b951eb65c28bb30c422eda3d5c7ab1ffa26c490b47aba19e21247fc478d8f1a0c6435186a92d2d1e8e41497d88ed31b1cbb9968c8ecf1a1c34487672d41142636481250a121d323b3c0db01de13849ab47438ba6080c2fa47158736460234ec3950df21a1c34486f7072e4ea234ac45f10851a4ead6863ba96a5f92319cc272e01184682281bd212516be02282ba8b1f0284b2d455d8f12211a06bc6bd2b1a2184431869b2532204c2ae85ad01ad0ab615691788ad74894288455faf7e5a2a27bc4f7220a126488444f7893a125c88744db8d7213e427b80368987016411744b9832e130a231c427296d10ee361814114850df60da837c885707841b78908871303ec132935d28990e1e364941085b30d943e842d5a40662f48e441e5915a00020b9c1e502e50ae637c91bb0df50ade3c6831884f31b0c72081c6834b199c740846f2b3d05fe0bf8de90cb630ca0bfc6590cae303a09ad8011866195471740cd843e58e4311972a8187085499a40ad8c42171cc8240938b1a48e2022c0930012253405680c306fe01146a880cd0d3a04e465d40cd9c763852022c009129a02b40d280c306fe011409a80e7019904d602280c3028210ec06181a506fe04d40d48009015a2d94022814109f60c7410a821f10da3b5c27286ef0a060f1c2fd4135818601140a08009129a02b41bf97690eba4a2c3f89555019b))) (q (ReplayFast.packedGroup 6 0x4b0c37c83071b8e372433586fb0b9654c4322858d0b3e0a3c137828d255e36dc0e18279091e11040d3813f25cd224635e80931076198c1bf991b070e36dc6d0938310c20e0c3db92c30df2371c6e4866b1175166e631992116cd1576330876e8a1356249c144498b3611220bcc1790a5e024a0bcc17901262b5c5568a830a1229bc331855d0cae2b3c413c045070d1576c908a548a132a0c56b865911224cd4998879315b24c8c9618383280e09c456d42998c4e371a0bcc093107605e414c8dcb1ad61afc64181390a12300c0b986592e5209e2284c1390d7e20ec331837f070e0d8c9c1971b0a124aaa14cc179089a024c14c8d651ac6157432c8929008a2fa214cc179089a024c3648299128a24f4baf86510cae16246d242999b7e31f449b855d0272139c67d875b0f2a0e0c0e081c70632068c14c82ff104d24a63278657070e35722aec6bd1076560cac6858d0d961b342ae4179907605e46e58d29190604e418192ab0ca237420bcc44d012605e44a589a71a16318c09c8a05179a1b2c3278928929725143318045127a0e1cc8d865718ea346c19d8d9e82f311346b28dbf1a4631f409c8178928b222449ec6bd107620d49c1885107065c7c96186fb1b821634ac14937a6aa0e94365858d2b72371a3fcc59705b115863fc856092531dbc6b348d984e25b5240cc8190f6e5b52413d5ef17f91c0e2cf894a8c2f036c9224573a052436414890ec8ab7156c2b9845f08b6416a2b9d1ef08ca417a2add06123f611848f8417382e6320a226c529012505ce1108c02812705cc6af8dad0ae6024c6d5883b18166312049c533012507ae08280bc8127024c0b98dad1b6607ac42885731076302c41a41eba44e5c7c66898131b5d05ce0b989a71aca318c0f58d5d0cc21dbc6b38b67043e188cb728d6883d720ec32b83d3028252aa0b9c1730c2e113404981eb0897167c2c1827f89e264fa0f5c0930ae6156c0f586510e0636ec5c18141043e584caaa41eb8cc220ec41c88350fe2209c40781eb089624a463c870316621dbcaaa85c90b5a31fc13f858d0c465fb437b8c3d0d3719acbec455b9b7e42e46db8ed72aa9112e0a0844a83d731ec6da994b2aa905ce2268617012615cc0f5855b0d3605cc2cf86fb070624da2adcec9072a0dfc33199630b16167ca9784f10df60d942be839706e203c43d889bc83d715cc41d8da118fa07ac5fe865b1efd07ae85c8da1012615cc41d837f32c6162c6e4859f09e2194c0f588d90af905ce41d83630ab6109429d8173159d156e63a8c790ab6190a49bc83b270514260d182ff2d29006600c85088ad700642b5458f8032163a26dc01909b51a7600c869c8abf00642af476980321da23a6c0190e990ae600c82b890cb006443241a5803206920b1c01902c524d600c8e7e8a3f006428f43fb80320fea497c0191d05249600c9856800f006400342ab80320aaa491c0192c01247e00c9484923b0064b4649198032629247fc019323123ee00c991e91df0064c6f48ed80326442472c0193135237e00c930691a3006451948c9803246ea263c019098d231e00c94f2916b0064c20431180320c42459c0192f0522b600c8f8c91530064a4748a38032567a44ec0192b49221e00c93968fe70064a7c47db8032504a3d8c01927211ea600c94648d7700649d346ab8032494a31ec019281d03c600c80f0899700642654037803200da30cc0192449185e22680930ae6185c6e58dc51906186444386bb089720ec41c8f5d2e364a2c25b81a32ad6112a30ccdcb1076369c44a8657110e52aa30bc093089a15cc44e86bb107620e441a8853101e489cb8f855d0b1a16b466a98131b811576adc96ff19b11416331876e889b14cc049844d1aca35ac282801909a61984764859928460e5430b839728ca0d9492845058a0a14d455f45059aba0f4c1b1813b0a0a1fcc40f980f1ace187cb2c444d8a6a113456e96f315051136049844d1076157464186bb0849040632c81008abb5d0c2cc94232dfe0e0cb3a8c3c889b024c6e5859928465bfc1c1863c889720ec4318761038e029c3fa958329565234aaa858d078e138cb7f848319a6112c2268f2c84ff050409d8a8282e72b6c2ad8ad28203088421d40938126040438f86c50aba160c278859f32ba1becadc86190afa2174abb845104fe149c019853b067205ca2aec55d012518660f081b309f2323a080c0930202160c2aec59f0c31040608080930ae61aac6d68d9d0cae36cca8b88510aba228c6d5455d8b2e1572355c09311be167cadc883b0ae60d8c41c88530d5615cc44a8dd10f5a5d62355d71f1b462e0431680d68d371964472463dacea335a30cd5b912950d8e32b86511b490d7e09c962686b3549434d958c820300640808d2312fe0d7c68d8661314634941ac80191a4604044bf857301260d7c68d8661314634942e385832fce31441b18659008a2f821b1c83b108a207c2f3821f16a90d7e68e883b0cae3144212817a86b3188c5aa430990a21e5451341019a520d6468e40d787a6186434c869b2b023d12049c0190126198406b8d1d139636b4c518daf18ee0c0c5bc821f0c461ec46d840d781ae024c330883b0fb604041848db718f22dec10f959d0ca236ea184d8911c760d8a080c0930cc21f6c35581011ac231e44ef8cd2820315cc27283091aca318c6b38cc50282) (q (ReplayFast.packedGroup 6 0x5bc4d949c581de26ec2da852f09d21b1c36896250d6a26cc0b780ef0d8e16d4274972f0412197c38a98810a5e14a4011874d006e009402c81b50da20d540f9807c8b6b26ecbc889c71376271418280ef0cbe1b444e49537293a49f4a5082292f361ad44df422987323b2438a80ef0d8e008c0308229125e002433987070f620c2c43585b5017527264dd89c5060a0f1cbc8871500460e64077865f0d8e1b441f583db099222d434787330e9e08542f886b909c6488a3a7c65f00460e6438a84c90d0e1d3cb4485510dea5e5a4e2c9bb2f2227144e3c5352e86255a4e2c0ef1376197c764871507325cbcb1285d1137a10342e986b50d661b44a5089bf8aa22634764871500465e5c37a87670f621a224dec02309921a3c97082e287330e64c04444188820cde1ee83368883173c2fb85f3323a11024ddc023123203ba4dbc59f288d26d64e39914934700d44d149358cce24d24d1c03300424b1c33389a2915f092c16e82ba865b0cb4c6944418d8e008c2f986ed115d0cde2e783ed066d047e08f8121088126c65bb86271b4526a66e6865517fd269e2378eb10bf50b6e14182db2b7d268e01188a3123e17ca4c7c02307f61b1c4d9498d849660f473143458ba6092c007416782ce0d124b5c5070d7100664ab80ef0cbe259c0f998810d8e008c274801902de25dc3a68209006e231402c96ad00f9006632f9881004625ec4b590cb003258924c2d7b106c92606be492b492ff18c43128b3b2de62e5a324c649057d25f645a946a927b197c35a893c92f71ad41a04977804617ec2fa83ed123d25ae36385fb0bea141c64d496784f6622c2fd495792ae189c3188ad892af29543128a60927b174c1a3983d2a361a2246ec3db2c491d3e01185fb07b622a21a0c3430e9e0d02432c02331020f9c45585f30ba621923efc2dd31e1132626b84c901e11d3e3a1984e8e5b4a2409246778736167437d46158dba5c620d5c66b0df105e6944982c8237129c34340ff8dae216c3e08859102621443ad88530d7a16b42d993550742124c07f81d505961e2c396872f0cb602ac5f9874f04ee1ff40e3811b035503be0bc981101dd12d6185861485ef15fc37940ef82f203bc14c86bd00460e4cb7f86f9072a163425a81e7048e1c1c33b82f711ba189c71587df185d23765d88b230fbf1b74add46778d7a187c3168ba90cee2ed436e95828e0f008c3ef46158e0e5e5a0bcc0ef02f214c414c417982f219ac07786bd0cf609cc17b83790c4e364c6a98e2b0dc2237430a88e78ca6631246ec0ef0c4e364c14c86bd00464f5c38a87b1185e10f632a92a886f30a645af8b6f175e2ec437086cb26aa0bbc9eb893c84e71af430f862d1752242c4738b6116e22ed4370865106f22e2ca9d886f27062374ac18f5d04e609c421e81d52bf124f630a89238ca6563246ec6e12b065ee491d437985324f5c17783788fbf198c2b6c7b10d1d05e607786bd02f21a3417786f90d0e0e0c32783790fbe189c6c9856d1aa51f7e5af856d16dd0de635e861f0c5a2d841bc8b7082f303bc14c802302f21be23abcd930c4e2dba116c035004208b23aad51f27320aea17bc2f7174d19de30f862d0cb22c9230ccf99095a0b3230acde50c4e2e2217bc6271c410a663aa82f70eaa0a645bf42cd89d61604166460f8ca22c9a2ead44532e113368608b3482f30e6c1cc824681df03bc2958178866f1b2430c8922848f133426e80f081df05e429c80ee83d3235c32140ef82f2008c0f480ef01ba133433b868d1eea1dba0f4c95703d20cdc96141e982f2101c0f486750c2907a6adc802312ae091c3ab860f0d1a1fcc17781790a36175420386d106aa0d041c181e91d2e10dc3b7995d07261f7c32780e92baa432c46e893d2de62b0a3abc17912ae091cadc86d100461374078817103d21d5a4abc9572b71256e1cc80f092af05e43688407246a146c8ce494d8dde1a224a5c04505812516373868e927b2cbc3168c6c926f18f434344c38576130c15f41798cea24dc74c86d10d7a008c29492c30ede05e4cae83930c9e18c431580e9318a2e9a49bc6752b721634c0786d100461dbc0bc995d0cc218c43158ba7172a2e249588b9e925356bc32148bb8dda1a22457c74d0a2117a627585e8912307a407848279d86563235dc4fb2b825aaa2f4c6c90bd1166e2c484808a3f22d42af45098f3e5e32226d515050d079e18581e703c61106065834686c75ab41a34093812614b40bc426f8d76147a0d3c301071905e60bc8dcb034e05cc137865906fe300a0b9c1a702f2372c35f80931076320c2948dc50dca21143ce881f06c6300c0b9971719ba0e4cb7f86f90b1a19ac6e892af10de54ec9f684b7087209b41e3845b2ec651846d343639ad61afc41d866306fe646c1c38dbd1b4e4e0c6e88383087e22bc37c41a782f2372c04981a70c9e196432b8c03104e369a0d3cc831a521afc41d86e50f3a58e45c24179812605e40d38d6506c624a432c837f17d10d8e0d3859b1ac9069e0bc81a704de0dfc4448179034e09bc1bf82f397fa19546e4426f8c9e024c1c383630126193c1c38da10ca637220d3c1a70d7a0bcc13799210d7a20ec9c1838325862e02179c83b0c3e09e636586d484df20ec2848c7e834f11340bc86bd1076274c4eb8dbf18fa22445fe938310c21b94517838305961edc3b1879d05e6) (ReplayFast.packedGroup 6 0x449a46ec6dd29dd22beab5813914d922a6c718c8a90cb55b463648278caa194c5ea47e78ca2449a336c655106908ee2e5866d04751f7658487b5aada190a3d6c5a529d10e4636198e283cf0e440f344498b2e112214cc2990f59061e34b81868e6722a4385c5d111b913b627687e686e70dc41b947098d865ca2383c6dd2a610b5e35f82d6857b1b8415e465d80ce4be2316c2dd0e65073e36e81ce830f1b8c0c346198d861c222dac0a7209d15e6370959c81cb0024bc380e52f1d0b36166845101da054430c4521a24e33ba28fceaf0df50de6aca97a92f5d0bce180888884e7197467741e987c65cba004c0090a560bca004c1e905e6002426e80dd01b21c1a004c00903d2198cbd582f2835b0d942bc400983d2198c1798019004600243b785310ece0e0c27c87570b4e1bdc33581ad0c5a09ccb3a83790c4e34020d6c023034a0fe41f0803308a206b42c544f98cc6008c3d888d10d1107a6179852b03d10d663ab81b483d30bcc29881e88643109c29341e985e607a400c86d109f2148432f97ab07c21ed4398810506a607ccc3183210d961c2c41343218296006428f83210b6a0d6400090ab08c232323dac65f00461d9ca1294b30d124f2c21784290f4b1bd4854962489f314e417941ad89f2168c0d6857c8f1f223430190831c8a44723b3d18111a21be21f0c65f09a20eb41f0855927ae4b842e882e28eaf0e5c8c045e58c1e5bcc49441e98a421d5c6ba85e50d9a07a4ac686dd176a187c5d8475785e64f5c177866109a24d5c00c85210da21af4316834d252a0e9c9aa8ec30f761b3431288348a3f147c58d86551bd518b63ab861f0c5a2dc22f2cd750bc91c2e5e796f3180918963128bd90ca22f6a312c6550cb2340a307d7f5182a1954702452185e64cac1798625125214843b386cd0c1e18b4b7989e9182a151453b460f8c1e2c8a290c6550cb214845d8821b2c79189638587670d7a189458d878f0c5a2f2c6188bef31c60c043d087bb10a256243d2478f8ece2c4c59386dd2de11d9e00c8bd90c5a2c52385c6d100320d34312822b0f1e1e742f286cd2b1a1b74770864304421f722f2c2f30032179429046258046157215bc30102820f4c15b41e98d9a18b4ac686dd03d1179638585e516563d4c52745e58dba1af441c87f10bca1514312470b803218b4c7d87af188d179600c85e50c5a1976b798c468bcb2cac5a58b4507a61792312c0192ff233ba290c0191a0618b45a7451f8cb6194c61a43598a3e214436b869706b233c228fc7ef0d7a20d428f86dd1c110d16472868e85e714843858625115e148417987b5068a26c43b386530cb91d9e2908b830c4e373232ec9230cb90d16331886512ae197436689e885e70bcc1a286250ece248a1a2c62512d6189c1a242f385e625ac365893c85e725ac30f86251076006417996f119ad25ae3128521003233644d4892390765bc2312c5210e1622bc290829912d618943188019176a2d345c586dd0d9a248a4b5c6250c6200644558133213e2d3249ec8af07ce22ac09989b4915f148445796f32f2122be290870a9113050423647b58a420a623b5c4e50f69197600c8b430c4e3362290c5210cb91d9e3b38bf50ca630023b3c6550cb6369232ec65d01250bce44482f28e9f19a41c3441d820e0afa054c0a91ec63fac20e8ff68cbb148431580190d7a008c3b792c30c9e0e0c32e86cd2b1a1e3c36e87c10742365232ecd031996192636e93828c2b1b1c332922e8a3f147c1ac45f782960002290c0231231147e35084fe8883192415d434580322d0a1a0c0230a0909161c9837c84531b1c2f8896a81df547c457401981de08a427486c70da2008c32f98810682082400c86c707da17c428f4019845214ac07796250d6a1b1c3688229068213a412285290a5e26cc30a833300310d0632f824509d21b1cbcd89770d6a05bc29789b2848b13a436380230b9e1dacc168440845326ec11480ef0da2008c32f83fb048a0f944e481910681091607782290cbe0e644dd80230e2a091c3478ec901e2042c36885f6845303bc36383450a4208a412285f10a2e502a122c22902de05ac290802301de538c1a2839313760ccc7648715073203c432f86d10be61acc2e8891f081a26f402c822730d209142cc84df287a127c347929500f90916a5086f50ecd08a62908345072626ec01180ef2f22091436386d10cba0f1c18285f100c2190c62f82290d72157c271846f2a4a19544bf8bc0845303bc2f886c7305a1adc18682290a4d19761cc8ec90e2a197c2f986b30d6a17442e9840d137a149c2cc89be8a430d144dd80ef0cbe0914368972f2f36174c4c6852102d60cccc4589db3055148632f979b0ba6263435a86b32e5e0c1429385990e9e26fa1a2c9bb01de1b1c37d83450c2a17c4c168229061a080c1048521068d185637d80ef0cbe17cc28d893c868b26ec1cc80ef0da25e6c35a85d3068a19741aa45b5979a0c8430a9342848b09142da80ef0da2008c32f87151d920e641fd80f1048e1cc408585f707ca27241a0898f06a92726363802302de247cc1a498f8a7216d22fbd625086e1acc29c851d131d09162da80ef0d8e008c2e78407305a57ec12288a30bee568c10a864f0f5d271e2cf85812b5127164db95cb32b916d64dd80ef0d8e1b44011865f0b6a13a42979881138a0fb445a946b123e)))) (q (q (ReplayFast.packedGroup 6 0x5dfa184ca271c0908ee00b80650c865bcc2978d80842f1a9428141af82661fe20b0c5ab07ce657c113856a802f0c24004806502c208ec00b8535042e1b34369884f0f3e21c40d78be31852241459042178dba25fa00bc065002e0c2400481610476085c022861510e21b34369884f0f3e21443ca81af144e31646558905166d085e29786cd0da6215c414887114360e0c1c286f91a76085c5ac423b8612019428486070a6a002436686d310b2204c42887950dba1b5432a8a2704762f22303c52f0a6a1b3400486d310b61f0442c88130dba1b5432a8ecb1825142600b816100121424363804503f6198436686d310ae20a44388ec90eae0e2c1ca8215182e2cdc655893f0b961ec426497272fb1142600481af06110e2e022866107160b06051809f05810e2e02286611d921d5c1ca87b1329203c20d7c6cd1d8901a642d87c100d221620b0c06502c21b3400486d310a21e5436e852f0daa24a4513860e82c305840048065035e0c2211dc6710b5906be36686dd0da214bc36a8651035e21b20b0c0650a6a002400b830902c2194402286190516198436686d310b61f0442b88291d921d5c1ca87b1099203c434580f3016619ac33a82c3042a305c4a08943195232c41d083a71ae6172cbec823b0c0e0e2c99643b18b061c0a184c06500120c2429786dd0d9a1b4c42887950d761f9a184c69b00ca1e8c29786cd001221c428483b10da6215c414830918de35bc59743b18d9a35fc5b586d30b960ec2284c66b0df21bdc1c1858d0a121b7436686d30daa214431c87fb061250a463445098d9a319c6bf8b6b0da608e4284884e8f471a6c02280170b060fe234dc97700121b7436686d30daa214432887950fb9005e0328535002d1866331957487631e8c42b4325879a219a183c53500c9085e2e5869a802f1b3449e922710b2204c45486dd00ca05d400489770daa194c00b83251911005e913884f10ae20a442887950d9a305cab5821500925e74b7983010f3e1b744f28b871bae248c18382170b96186430583b1002d25de29780649153489c42886cd00ca002429786dd0d7a1b54328883f115125ae2728618927b1b74366806500121b54329852f1459248e6eb8239170d22f62d688bd038120feb7995668ff30f1c01247e7977e289c5f547dd98da289c6be466d8dba19b23dac6dd0d7a5bb22cdc3c7069d058636686dd0da90196004806502c22a9c5a78ccd0db2216c3e088590e9221443ca83a702fa190a0b0c06500121b3436988510f2a1ed453181610b3629e20b0c0650f6a2b2c53180090d9a1b4c427879f10a21e543ee8abb070a058432147dd80ca1ed400486cd0da621443ca87dd15e2289c32147dd86fe1b2403287b514c6002436686d310a21e5432185210fba199ca5e80090d9a1b4c42887950da20d4c03287b51596298c32185210fba199cb8a821510b61f040f989768f6b002436686d310a21e5403287b48c3738142908b988b375d843214521843e5c52032c00900ca148454b8a4f0db2216c3e0859b269629a22cdc00900ca148436c88510f2a1af4c718a9b0b362a8c3638a7d2de62a742c483e70e525b2455296b706065d7c54a459b949e186c53e45218012166c03285210fce1b6442d87c110b21d24428879526962eec1d3817d827205f418e47e780121b7458a86bb8caa5e1a2cdc52100ca00245a08bd3187604e410d861c8a43019436883530012198c491814b0a421b1c2cd8c41027642240f985bf107d166e004859b0db2216c3e088590e920194ba18b47074e04e43fc45218db2214436e8521188e1f9c62045218a42194435d8cee8a431b6442886dd0a42186c8938b469247248c457c663131d1fe630e817d84be05f22cdc065001230ec51c8b410c36332c333898f0b35186e2e48651043e27fa13bc215026616aa0b0c6cd2e2a1c44129978c80cb09dc00486cd0da6214436e86bd127a166c03288af12d60584533865531c6449c542861b150d058600486cd0da621444d4885b0f8221643a486bd31c64d2c5e18bc100f605f40b0861b89a6197c30d83810ff24a043be89b1a4b60d924d4c6dd162625fe32a84a892d701942cd86cd0da621443ca956b12d65d84294816092d71e54b8a82152ad604ccab68a27072229642d58a56915f01942cd86cd0da621443ca86dd12d622bc5df86550a52449c63340658b360194abe95ce80cb1b3436988510fde1e544bf8a811352319c728804500ca31a24d4c65f131d25fe32f897f131f011430d497f947a55aa457d761115d25de1d382ef04a60aecc6d914c92d7294cab68b2e927b14c4491c0090b371b441a9859a91bb093cb1d82e90df1219633180db05f621ac15d45e58f620aea13bc6cd0dba1b441a980090d7a1b4c42887950fde09dc46e886502965704ab58e8f192e22a42f29555035e328444b8c5a91bb194446e48658a52166e0f9916684ef002436686d310a21e5440d86d106a62194b308277029625ac5408c67027642ba13bc0090d9a1b4c428881b0f2a248c43295ad078e1944331885910261b7429496f118d6592c2d9858d04ee12dc2958c4f127a0d942cd486590ca2b224b5c21f2ad604e452949578dba5e1a49ec5c90ca224f49de981718c924f65b495a716cd248e4918b6f17de5d846364923acc22396ae388fd043a2efa2f2c0090d9a1b4c42884fb0bca) (q (ReplayFast.packedGroup 6 0x1aec19c8d5c8d77005c026852900121b6442d87c110b2204c32786d114365cbc1f683990d8e011437e86bb2b6630b44354a1b9d96301a19ccac1067204e4a678b6891d3194c3218a1b1c4a1b2c4744a1bb06e3b2c6b448e99b1e2c0c9aa817d17551bf6022865f0d8e0fb435d80a3028614bc0b78355143517961e3972e8a4f1b8436e8d3c8673190c3298c6485ab0ce429340e58afe23a416a404d81ca011400b86670d8e013438a8ec907f2162c2cf84f12a5e5bfc144c47d0bc90136368804d01ca01141aa98750cce005c36382f707321c549bc86fd05121ee435d809f145112d61c984b4809b039402280170cce61d429a804d07360e4c1fc889f0f72162c35d809f32ba28a605788d0809b011433380ef2f2e12d435a88650f72517402649bd83e626f2072c0091452005cbc380e50dc21b742cf86432dfe28745e640e581ca5e1c65281412f1d28a66028a15179d286e3598c9a82870fb41ee8142859b0b34012497b92f617d250cd6f316f10b562bf82d4942b0504ad596a90da528360a097f3144d282e08582c293ff199c16142cd818e0b324f8d7bb106927a69a88e6c93cb1bc416149e183c603c24efc29520b90aa635d82a901b60a221b1c3632bdd2776a8f97b293b302a421b80929393037c05180d501c2038cade92ed1391083e107891f01c2092a4ebc0a31391136e48f84da9393008c04f89c893ab614461249d38b064a924e6cd33087e35224e5c66b039d27260028329316d0ace33482b301660aaa4e1c65f27b5256e1cd895a82db0e6c0b68346937f54e41a349bd9daa5e1a4ddcafd087e2b9a4dac18f0a4d26ce3f88e5093532e3c0558b2890332064b30418d831a06d24c7cd771b3610fc6c6497f841250d24bec271224a5ae4383493d927a38ba482c8350f4224124bbd70b317511f6a8a889e8883198c06d82f905ca110415f847d0d15259610e866492c302ac6f0494188ba3e621f0c65f2f560f8249ece310c462ee2263c4c724a1248e264868e92370bbcb08408b81aa022a44ac69b1129245e35f93d491530ba43b3486d89ea4a3a433cc1b0156376a427d03f2119212e37086dd1ab52036a10880c846748cc11986f8904f076c37d480da6521bea3fccabd070a2aa23f3c1e521311f7600c97868f671a6433247ab8b0214ac381478b81d60a0c3c547a39ba2369c21f8dbc8f170dd40f0837a830706140bb81828eb753dc921873f89be1a3a397d85d0a363e62338cf8b0ce2457a27ec8452956549440f84fc8d77658415d469b8d361aec7034723aab6412448046bb87960f3c6f4469b879a0f3c6ed457d922a09c44d044ff8aee15f437684ff2d6a3cb2338c41522c1199635f96e285eb0bd47c545238a460d0a32ec0a5013e156c4e1463b882a469a22ad6cd0066115231cc38f1771186eb16917a8c172234b1b8415207e423420a908e8c0f00cc1fa4601af92212a2ffc65f0ba617e22c9c5931f6117362c484888b6716cc300860323f116ce8e085ff2395164e8e08419238915ae02f83f488e711ccc3d42f585ea459227fc4732de912f615397a489533e947d384111f450fa631d966087a300f401d8000815302a43d543078e7e0c1ca518fde879319941c3438f971e10fc5d24309843a0862152c13b079e0a94a694307ac3e10447ec42f5883e457a139c6bf07d108eea838dee846f47e48e58603240505163ba826a8287247c4be40d389a611242e1406584be197200bc0d3002e019432196f30a5e33ca09fc6e11071034e18380d2826f3d442d5949b0286051448f40d392ee005c0698c452de633b2069c9770dba00240699787002e19545eb96f31775034e145897704e6005c03280090db2214442b885910b61fbc41488130f820e3c0698917123631042d685390b66573c1d38493187a12f416581d50e6e1e2c406813f09fe14041e383d10792104409b872925ce31242e682370d96182a09fc4e50b25034e004801705ea25dc03296f3071e1b6442d87c110b2204c428875b051611644b289690a720e842d68cd10b660e9c16581d50b1a124c25e80d30e5e1ecc98c823b027e49bc0e181a32a0e0c24675438f947230ea139c977002e1b7400486bd0db2214441a865104e50bd6004801705ea1b74bc3865319be5bcc61f42f58012005c36e82f5104e5e1a17ac28b0012005c36e97870db2194c428885910b6331c671896312c230fc3ad88130f8216b41d083a70b6616342498b4503aa0b2c17a80d3001a1ecc391823b027e49bc0e181a31f323384184c1a9071d08ee36c88510eb618747aa81c6802f019400b823b0c861b3400486d310a21e54184976112ee289c5cc4309ade614bc60c42778da62144429881b05ad08ee3668017001208ec369885b0f8221443ad8643182e08541809667061212a413b866902820e849a28383070a0bbc69e837f0586029c05a81c3034657bc45986b507b6013213bc3010d9a0024b3382772c7912a600b864306021b3403280090da6599c42887950a5e050430d43098476002400b8643182e085436686d310a21e54368830912ee289c9a298752f3a0bbc1a68b99049a6422184c0170c861b3411d80090da621443ca8065095215ac32b852f061115ae00b80090c861b3436988510f2a379c2908b8c89531b3400486d310a21e54321885b0f8214bc2548a272f1e14261d085038b3e) (ReplayFast.packedGroup 6 0x250450d42b383f613ea0b3ce3102ce37b432984fb19720c0c3618d990dc207ec713938325560e0c50d81390df62c3c2c692af097615146e741679c6213ec65c8a45073218543288e2d07c22edc6e78117161e0ec445582b3026e065c9cc8166876332e41ab8e0b1c760ec470e461589f632e418186e125560aa450d44fb986e32e46cc8bb715a638c20fdd57d26f222bc70584fb06fe07ec37a96ff197238c468381410dba5e9c32986510c2916c6360878c89f722bc7058cb913a235620fdc1fb0a52382a0fdcaf91b9e13ec65c814113a235640fd8f0f0b623a420fdc37f0282198c17b81fb1c3a37b427283cb141a61f468387ed2be24a64bca8e3093a362843c9932313a2068c0d495c31c392be657c8e2d0d7e366433193db05de014402282f71c3a1b7c91d86511c612be6022853d1c161b044e182ef0d8e198c17b8e1d0dbe0fe42c38ded1b3248ec3298e308c2b38b430a8dec95eb04e4b92956c842f1fd410b4a338d86545a227c4af2b96113cb12865c9123050467a45718ae243d23f3c4a711211cd62c1873483cb1afc5194183830607943f3461b803e63ba20bc61b15ea106c20b8f9495eb45d42118f90942f285c5e84af195e263fa577d66f15dd2bc657798fd2cde2f42577cbb331fa30ca574ca550a8e2de2572c6e52e8a1b52571c13d09ce2b5e3ca87ef15ad2b7e3f787950bc6449a20ec6670d1e5aec20e4ad786321aa4baa46478caa09c4323933695a70bc456543378d8e0cdc185942e9597086c42393c73091022e00d808a958f089c112803687a30f4403f461b8c363e5a3efc6b50fbd08065328a5104022932492c6b9041204b449248fd8df6167cbe04437aaee58942e896f5086d235e46b88fd18da086c5f74aadabce50b43434769955a104c2108f9084eb0f4c13a43dd89d20f741f68768958b08542bc4a438d86290a560c0db01b20e72434c00922cd123e247845b10d12ab68b7841b1f1d2aa6aec96f4954b49a49b34a0b8cc6282a303c01d0c0d282e9e68a0b01212a8e3c581b5287d223606d94168c2358dc308841911192a8656e96d719052a7e033806d1fb523fe34188fe953b0c3c9474a9b87ce6452026c5ab00992a66c9c8a7a952f16142e14a7fa38212748e3457d8afa292253ed14714910f5e14c800482c70f941eb816311450ace1f381370b120acc51a46118c2244b2538d84f307a1be22fcd51f309e0dd2031c0630bf10ad637882b5288529b636386b30ba20ce645a8339006d058e0b7896502c6092a4b0c26d0e0d17964b08c24888f1b0c43187f5088e586410a85e48fff172c3ff4a698992121a462c4eb0d922314bb54a3d8d821b0c63b455f8be617d4030855e94731b0c59c406380c6247a51ac4c930050f6e1ed83eb116928ce36086c3192d28be0d18a2d86fe5d9a515d3230cd6561ca034a298282383250dc1411c15285e0a08c1a93e3087cb7249ed816604524e4c643043e2722266c4cd218208745e344fd8d7e0f3c27e49c98c86088459341e58002079414a90a2937b295c1e98a5891cb2394525821f14cd269e0d48ca692cb0c3cc4244ed818e13b24abc6e10dba2aea332c6590442199227ec4fd0d3e1a84ac085ea929f467c8d084190951239611097e291af176c47247dda832121a2b6c6690e2a0e6476484c90ad91ece1cd84c88d774d6c8a7402f803600bc1fa988882cf0e6c0b346998726249a34bc209006d197601a967c8a4f19644b242a9808a1d3a144c1730cae08543d7417982e60854cac417385121bf40b98de70dba322c00b80192de637544f6978709d21b243278178851305cc37e82a900120a2432e84670272149c36e852f1611149e293865d802e0aa427486c90dfa193c50b81799aea011476487150f62646c15d847d02f25d9a144c1730dfa23a4144452780125e1a154c00902e61bf4154828912ae235a154c1730dfa1ecc4744277808a0e020d7c2a930e505ce32e8173002e06bc293801904ee119c1e38133004a1aea293c1af0513005c00c8526835f005c0d7865d0d921bf46ba837f2ebe5d9c2c0817987264b0c3ab8179036906be0b9865d002e0a2400c87dd0d321a5c13b81af08cd1f7600c869918a50a2632e86c902e6005c37e864f0ca235d44fa84e9008a1c5476482888d2f5e1c36f8d2c8cbb05cc00b80190fba1a5c32e47dd8c861a5e36e86512f0d1976b798dd88bc7050418e85e32df5149e4ab864282e71bf43688657002e006413b83cd02e614ac29380170032195cc90827707a62e6436e87dc8a4f149c00b83930cae006413b86430dba1b5436592c30cb9149e29386970cae005c00c846704ee04cc1e3802501d25e1a293c0170032195c13b83d30a4e5e1a34bcc5f0d2e005a34cc6e12f0d1a5e00c86572f0d09de35e82770d321a5ca9e42b78cae0ada474c94f1915231e370866490d70884735446788ce1a5c351966681a7161c069416d861e05b21b9c6c327cd0dae1b583728627199c4d3411f8626047a3efc7df068d20fe00d89c88f6720fc46b47ab86da231a0c3c1870f661b5232ecc8d07a632620d3c21f034d0c1e183865c85ab619427882d48dfb5e74026433982de1302154c0570551013619c804d0a52002429789bc8d771af436c89f110a10b663d5859f05b10ce602681e9009a14bc00486d910b61f0442c88130e9221443ca852911d2))) (q (ReplayFast.packedGroup 6 0x11c07987cb0f9e1f54932844502b628c49ee9945063e471c89991bd01421aac03cd4c72b31012e87291c1000e470c084909d008e3ec401e86a500f2535a006c109213a439400391c32382125c0238459001a46fc23090531fae3ec4acd804b281a01e63e787d324ca1c840608f5e801b47048a6800d20a601e49258fb0819f16ecc1f4079800e470c02386a101bd00360068459000e470c8a6845f08b6414c3a991be801b1f0c8e24007a29a03cc0069053000e11d4251971308a1001e00391c4808703ac8e28fb101fa019c0798043237a0744c418495110e3a1c8d9404385da1f6c3464007800e46fc02380430e2e650c7d8819b00f1010e00391bf0f921ce44058043238101e60c0800d800e46fc084909d019e066c19a91c1001a471407c84651016124420881bd262644cc3f4840500f10cd6067809181e60242067c0a7000e46fc0238fb101ea033c28c91c70026499438e930d2391033e7d88007237e042484e80472382566c1e887170f921ce4a0680cf14fe3d7c280400d833650e2003c00d000e414a162d94f00fd021623c84e10b0a0fba021c519238e004e084909d008e1474247400d81e65cfa003c3b5014a011c0798097001a103c2138433085e47047d88a9f238a472407e87e50922021438b87e90f920ff420180130b6615c425790e50a36471c8a6800727710036084909d008e00341d485190a3a471c87281d31ebe499438e87e50085003600691c5094611c419a914c801b0034021c4ab1f610036084909d229a040c1da91c10ab203e40238109213a010c03f87210fd6124438b87c907fa004c2b890e503be146c8e3806d012e02940798695095e03c4003c007058a00348de4695a38212440238109213a010c07c807f0e2e1f2420185b3239115c6023952324ca12449ee8a312266471c9bf85708ab312dc2c984aba49645321d4c519238e1564abb840f095603cc2388477238a414c07c84930c2a43941cf83a88c2b025c084909d008e03cc08c81d325c60b142c7914c8ab314641da84ab2a11123ec1190e4885b52cc921979a812310b40cd809082ef650c9b5848e821305dc29a8108875314742c942d19f62011c04187e5075105de168853902ed02167d880470e361f9404283a9a0a6265c97089da82ef05dc0a542d185a205dcb4c42d182ee49248a641bfac8206fa0bbc52f03e6453206fc3af092e58743f24047a29a05d402392d52389011e8a6817501e6037c0f7804702ea4f348a681d921ca05d47d88177213a0426294814a81bf4db48a640478212037c8728047237e3ec40bb909d0a1e0ea2084c047237e05d407982d081bf45340ec817501e607ba023c17501e6011c207841f01223ec2023d053229a05d4023810901be4e52084d14d092a119407c81090516241ca1d410982ea50cc8a64047808e3ec48dc90530212119439387e910863d5441e828b051e45fc30a91ca87570b9c1414109a3721fb47d84047a0a61564029917f239217840848047085a4702084c1750211011e232804707560f5434a87c48ab305d42ac4495892a124c8e588c9238d156607992ec83034f34829410981e60242081c1bd226503ce3c1810320a615648e281812382124408480dd01b603547d8914d0fe646e43c680f28fdb1c6c3f6478d88b2042408190530ab2471422f91c308ca5d5c8df46958f92202a0c0c519021315648e280dd01b2036c8e38493229a04243d4810f1f62414c8dc818101e71e342ac91c501e653843f641818302470406c80db01ba15648e2914d0f52414c22c845f2aee470a0c0c0d901b603748e3914d0f52414c0c091c30fee036406d80dd229a1ea4829810f2372200406c80db01ba15648e2914d0f52414c0848fb109261e340798907108506062ac91c5229a043c8dc80d901b603743d4905302123ec43c6882b03021a52415c0db10030a2c14a828f22fe51dc8d947f78ab2471406e845908ca5dd48df47ed90561f62081c10322991e362ac91c52392108c7d8878382124532360c42123911a967d891c10d43106c8e446158e8246ca2acc1112299140628d90e489f70bbc9eb43b18b3e56e21b4d73d10b50ace42395690f050a16c908b5c84b30e64078420d84ee167c1b441fb82ee27a20b3c1671ab20a141598e0b1972286c0fd8e37034628b468397a70dba38c20fdc2b31972286c6cc82850762199c70581671ab20dfc71886531bda2edc0fd8215044e0c743cd87950ec21eec0e381c1074e0e8405381a305de0e0c15f95f12bde22cca8f834d0d6a3a84afb909d0ab2083412c8f5a83f70acc65c8a1b1b3207ec71382850762199c70581671ab20dfc27d87f7102e555428085ad1c3a138c2c68583327d13ee3e08763074e246c0e343b19c5a32e471882b31436366470586c1050a059c6ac86dd0ca24e0cbd38e370706341c0d195f083f707ec14242b38566387436f8cb90d861b241428d9902ce3564baf85891bda38c4329843f10c24e0c3db83830df21bec335858d0c8a1a9440042b38d920a140b38d590b025d7a0cec19d03e50a1665c8c371b320a147058a1b05660e163848297838e1d743b0973125161efc18e8297074d0ace35086a32a9d0a165db8c371b324d2c61b8cb904361eec3ca831d027214bc58741679b32059c683838519720acc71382850742068c0d487bb0f7e38743ca8813266e) (q (ReplayFast.packedGroup 6 0x5f1c5468a870a6e2a0c1e7995d2e8e2a2207ec0090da221f41aa80fd2f3a466c546850511c903f643e80fd0a0a08aa07ec87d123103e676898c481e715549c7932129650386218842c81831acc2f885108123325404880f91a6e030408180f306922bac1af8d7a812303840488dfc81c303846fd8a01123102460488c1301820e0cbeb81030d86280429b804523021ec407e40f981e60244609810306160dfc07c89dd02120e0c4df410981c237ec06080f91bfa040c079834915d6024460986671726042429b8dab12ce01ec3148fe882130e4c08140f98122304c1bf8103061603846fd8667140251ccad1965f076e085407c8ac7054e04bc93540f38db60302070c0f31726040c0608dab0c5e5fb40708aea82073d2406040f981f22e4c060809118262804331868f0d12325433586791bfe040c0848dfb167a073c317857904da36ac69b96e7048d042633186db0d8a173c112982d0abe0cb4563410381f20244609866301821a246ff86790d1e2804b7299631bf6568c1128227085e11e419b841d308503e607c80f3192a1b0c6fe80fd8122304c50086630d121a3c764856d0cd613846ff8dd3020e172c3298961057d03e66fe8b93018233b4367985301f2325418097150f321e4c414879f064e0e0c37c866b0a9e36ac6ff86291add03e6676927930a60d2c00340f38a6e0302070c1f3029604e484b40df842a58f2060c0c1192a03846ff8d7b1c02006450080df0c9e2cf43298dd30732246437c8dfd07060e6c365871109925af206fcdff0dba380400c86d50d9637f4500891901bd03866ff86dd1c02006407086d50d9619d46fe40e19bfe02446098a010ca615b46e940df9bf664845c94091812235ea060c0171c0100a63618028812337fc32a86dd17260bc41d387bb106a1b0c64a4083848e01fe3d894b28097165cc54887a80732ca45dc8b6515e2616459f40158c922ee2006c07f2b2a012c00985370d8e103c18f8965000e003406f80150032268c0b3860301c203cc59f80c120aa3d3c82e939b01224bbc01b871700720174041852b000204f45cd40f3802a01fc00385372b2a00640b38603001a004c12e8fdb07f6055a070c07f12ca012c006801513462b1c102828724ee249a060c07f0026005400c8007063e176c20780c11f864e6c3b9882d0c6d030600a80190bb6103c3864091840e148c104401581be01fc003831f0026103c7f080c1002a418c04891d681bf01fc025800d12ca1b1c02c891f126a4b1c45a98350685005606080131fc201fcaca804b001a001c18f85db081e0814157816320c647cc01d87d9097a588c38b871923c247f497787c7059208f400a83d508b210da060c0c102e205ac03f8013132e00344b283fb067e18d48b340c180fe00341fd8342801b01fc003831f0026103c05080a3012a027c052802320c63f848eb91fd227a03d41678091132e003406090ff2406072c08e8e5e81234fa43ec400d881e004c03f95950122001c4cb80c10a3a0032060c0a5004647f405191d7013e418c02582150d06223c22191ff08be27d449689830c8215e2048c0a5004647f404f9063014623ac5208997228e1a0c46a845f23fd01fe0258013081e080c03f85fd080e0de418f8a9f01220284051809f014a008c8318fe123ae47f48fb913d01ea63ac24b87cf2626499497e90ff067a47ac0e68e8681231b1c03f85cf0096080c1bc982d11461ca203fc04b24f24e64070820302c6589402592792732038410192c92a361ad4c3f8a6d292e05bc02c805d01d6036cc1e89c3129a17e40fb81b300f9012e009972f2f365e7432f83e5009601fc0c989db12f605bc107407f8026012cbcd85d32f3a09344ed8537069901e60a085b080db028c04f8023149227e4a978a250886252c21f857d23b9012e29b83ad0dfa07a45cd8bb9171e194c36e8b3f088e14e45324049865212cc024804b1ffe097c8d8404b84ca09847d54049a3ce3f541319194808701144ff4013802610ccb9740138026042c398401380a614e4976400db17a08da003c013081e01247d8800d000e470c0238429084e47148df80fd32861c843f58e94802701247d88043237e1b0403691c7021242740248fb1007a003400992650e3a0b42021c0491f62003400391c3021242740798043238a129402590e5328e414c07a8519238e126430a8102809714740064043801a010c28e90e48087011c0248fb12392108c084909d007a03f403f87170e721c6c25b8023001a0ecc8a680f31ebe4f740e99133238e12c4bc580430b1d012600680912299003600691c1229a001c8e18109213a011c02591c50092493c7d88593007a03f41624049a29a00340ec80f30b52495c02591c5000e470c8e084971f62164c024404ba29a17048a6800d03b203cc0c481f08093453400391c302124274023803d01fa05dc03f91bf0e421fac25f845908be1d4c829400d8096003487280072386470406094d700921cec3ea88150aa601b48e38557226645340eb840f08a606d2036d14d03ba03cc2dc81f48093001c8e191c121ca003406094d7081e0ebc24b804b0212427408c806d229a027402380f31ebe056c51893dd328a072418f91c7226646f49d8917f009201e422287d70e0a07fc8d9889d06e216840db407981e60284355800700f10306084909d0232001c8e183af092e) (ReplayFast.packedGroup 6 0x9e46554219802e00641708ca917922cdc31992c318d60e4c17881370432190a170c93f12310b4642986d8859f1b6c29d8734850b0e4c185977928825d9a02fc05f2e5d06f61108271266a59dc3cc8785037a1de20f4c271266e191c515879283332364b5c835c826f066409b853705ed066609b81990a6e35420cccc59132200640cc81e91a96591c2828be283d30b840ccc0191a9a1b2c3698851103607a40488c59026e0a1410a8199075a0b446a541999a5e1bf40cc428580321b4c428879503d20244b218c5883d3316409b85431aa20b3c0f48d4b050a316400c964717c62644b8f85051a9907a609b85431aa2006462c973503d2353410a92b8859f316409b85451d7905160c98770826f04dc1938d50826f04dc0a2832d1a9a0b3cbce432d9a420cd429d832d16ba2ad40a2865f026e348403d8967059e3ea219ec05b0f710cb662c833f042a0cf4196433f8cbe051219ec1451a42597c6a683358c522d72196c137012205041938d51028a348419683350a762ad45ae8967066f01ec7b34335828a199cc368be2865b04dc0a583270a763542193c1370122002450a8c58826f0514690852d1aa22d7431883271a9a1b2c36988590e920cb410a86fd009a04dc09994cf15690cb662c852d1aa234845ae8631064e353436586d310a21e5418e8133028a31642968d511a422d7431883271a9a1b2c36988511a9e22ac1c88d2e864f0b840a241618b120582170c991123105166a581451aa2348431586d9064e2142142c85105a2594a0a2c28518b2352c6908d1105c22ad45ae862f043e01ec0a28be30cd21b6c193877504d609a417782350d1e24440f98994864f352c62c8d2116ba18bc10f881b2cc2353a170cd4b2fda0b820a2c21f05e212140a24319879a195c317821f2c921482142c2851aa234846a58d2f079a195c62c8b5d0c5e087c2f688230f3a0c740a081390122151c55a42859a5e31646a5865705090bde00b8d5085c331645ae80171aa214dc690862f16ba32fcaae8d4e85a3087c5ae42cf8122085429b853b1a422ad413d8c59027a58ac1e3872916ba2ad403d8d4d0c522ad40488c59027a052c7b342c5afe21b6a0ccc1991a950abe3ca852081cb0d34003404b8b2e56e429a82c5055e623433b911f0096132c2cb96ff01c90b162cb857f0a622122158cf33082a3caa157c597055e5bfc29880e4855f4de4a1181db0b2e0bb41ce836528790a9e4a39176847b00240b3420fa2ee45c420a8f96808f01540b38c4d167e1cf41a88239008d074e123868c823b386410f8ba48233087c53241038d86015207ed49b0df902b622589b080ab046407e8a8d00aa2a4c0568a8b150a2a0432b86bf0c861b74c6240fd950a21f448c8a8f01fa2a4c365810306aa3c7403a410381fa2a4c43e8919151e189c52640fd801e14b43218119150a194cc8b86dd1516631454040558da20152056c0ad151e2a1432b853f0cea040a056c0ad150615240568a83150a2a4cb8183d30a7a2a1a056ca85015a207c42b85332e3e2a4a05ec5870cfd0156549805501fa2a3a02aca930c86172432880090d9648c410a811902e5003e0e986c70cbe015417b800f311a50f402284cf30c502a6054849909424852054d2130936486a02ac53300aa14c40e9865f041e02f408e87a3047a1ca42f980a90ba22ab211ec1d3041e003c2cc80bd023a14d42e185851c661bc4298865f00aa0f1c93e9537055e08f46488de11bb63964b198889139a085417f8aa32f3a03bc153838e855f38cc32f86431c3e383472c96331112356c10a82ff15465e740778bb9054f0d544ed423daefa10fc32994ab1bf104760e9865f017a1a1c1538535001e166410785c30b0a38cc0a5866b0a625df402a823d1b4e320c08e8dd0854f197cc2a970d089d08f685e90bb08463d8208ec6531c6659b40a581d30cbe047418c8799105e19142e294af06aa42aa08ec6530d4e572205ec529001e166429a820f047a074c11b84df0cbe1b1c719814b212a0d9c02280bd023a219c2f285572c62394211ec65f03a65b6c1078535001e14a40a58e33212108de4dd8b10841f14d4007835510d107fec3085f480ab14c40e9865f0d8e07fc10785f52e5e1ad402a8541285d083e298865f2486014c34784df011907fe298859903a6003c32f875b0bea5cbc2e88055247e2a5c1f841f786160d8a0f7c6530af10776b50868683a7003c2c384d3315907364488c4c801f197c2e093570d1e16fc0079295056219ca0e5c9490af22662007c00f09aa197c00785c10d1e043c2a681ca801f14d41aa800e839719dc0f7400f8b8258a40e586350cbe072c2df85f52f3a0b8432f86c7252a18b49ca975f001e077428f41cb8cbe1cfc2aa81ee8393196c41c41b79a52320c4208dbc832708540b9418981b603640588a34802b00545ba41819e92005c1a68af1228905de578919a82c714bc276411d9c6617da08cc66102320474347415b87260c2c1be411d90fa04741cc87150991055e1cc86610d161ecc37c412f8472001a08cc119023b005cbf78a928233046454582ef150204741cd86fb0b1a0e9208ec1191502190c43e88ff0cc21a1c33d866b0ede2a3c52687b114ce5f0c32a85cb0dba2a2c40d883126c2191454684392502645cc624119873221f42c384d30cee624c078810f315904269af89968207))))) (q (q (q (ReplayFast.packedGroup 6 0x551c17e965f0496275a036c38f01aa3b2415284e10cbe610c343867500da54bc296986b008a162c339438faa5e1c8c0228673071e14b42c5438f8e460114339952f0b16035401187150a5e07d430441cb8b9e648a036d52f08863d2c1c780a50396254c562806c83973d2c01186fd042a1b5436581ca871f110c0118999134226744c186cb00e10df61aa8a6c840f171c3118526840b3a3c379418d840e08140c6927a80b70fbc1fa805b0f790de609e961285731f6c15c43678d7e28e2196c59d104e627217bc1f3082e0b8212dc55531ad095e2d28eec84a7096c129914b04c2454a129c25704a6457212dd1432282096c8a4426384c6095c12a8fca84c746dc1318fac854f11fc95240c7818e1032144d335026d09ce1e68916844f190c004966084030c049ba956a82f7171c33240f981f204dc0bd8529156105ee07c813701be1524081800f156e05ec1398aba81f303e45578abb0ca6255c0bd8aab0b520cb207ccaab0b5207cc4408abb02f6047c07c8ab713e2015207cc9570cc21dbc47d83e10cf619f438596bb12ce03e4081840d22b23e5c20b8641054e11c48bc417b81be05ec2a1810304022ae4314811e8403080455b8881123105ee02a80df04022adc558817b023e18a455c87292f3a0f1c4af4201823e037c317817a81bf2af402a80df156e080411342599d921c5412c422780121dc43288aba81bf2af406f885313de2a540e4c0190db1037e55e80550392037c0078a9506021b3411396f31561089e17b837881bf072454a8055157a037c37e41c9957a01540e48ab3044e2abc37e8215051229ac32d87ae8513012c4408667008a3b2438a83990f62646c07887310aa1089e44082270ada29aa113cabb12ae2af435e86551071072655e86bd11021b7c0e4856d14d620e432a8aba83932af402a80191102246455c86cb0da621443ca800f0dbe154c35e8aaf0dfa08540e48a6b008a0894113867306aa29b42c5831705fe51aa10bc5c70a42087c31195708313176c10f822b2351057e10f831d02be085c3cd410395b6024c0c4888b051229bc08186db001e0d2c2b68ad5157e20ec4738ace8513040c55f800f15aa195441d98c48403087c08f418980aa2b74004888b1076024c48c8ad90d965bcc36a8ad10caa194c53782a9159d047e08f81890a5a1d9208fca65023e015407e8a5f0512295a0c4c18901fa297c08f8a570cae01545e6852d14c9062607e8a5f023e295c32b805514b226f42d8411f823e299407e8a5f00aa005c00c9647149619a40c48a5106fe0e1c50a8a588313047c532801700321b840c49786823f047c2998a5c823f015407e8a5f040229443708303023e01547b7852d14b108060c482010dbe0e3a100ca5301fa297c35f98c4831303f452f811f8ca2298a07ec00f018503ce36f843a8187030c079887711f619f476489190cbe14dc4b382e10db60d2c38a80f101fa1c2c26b8aad082d03f60618a630dba14dc17080fd14b2295c1e586530eca52aa07ec52d0187299400b8a6506ce01541d288510f2a030c43b801904020df41c986fd01fa16ac1f3858909da174c08f803703121d9a100c05514ca29441008a05042a04cc2d586fc81871b343658a4f14c2173c07e8c2d01850e9636b86d90d9a0064527438f8896296a1bec2150f2a0d9c18e813306f2295c1c88a6286f30f9c295907486cf299452c96f300a9030e0618a5086c707cc107c769041d02b60568984819f044406741619ea20582032c9b50aa100fe01f806485db0bb4220435d8d8e136a0b4c169093d0cde004893c866b194ca5c42e1866e0b845be8b6701260cd441d865f0bf6633c5c183c731aa2de454d8b770ca62cc41a8c6c331890cde19b8093066a03fc52a834916862cc4180865f15d217ec1e38888867f14ec0f94335842a2cc419b8093066a0cfc5a197150f36204c1808b6706873ad43cb433f81fe0d2452a8b6702720c743cd879510261eec1d083830df6163417085ad16f90cde36d80fe865b07cc07c40ff90762e1407f8b77170600243298173042a0cb45984335801e2df2196c6bd15c90bde004859481ff03fc5be82e1801e024a07fc5a916622df45c28b67119e234c17080930c0a2e0436580fe85c328645c242d9ade6357a013c5cb004d08a613d8a0a843324fc10c82290a0a32aa152c53703220032114c229054a32bc59b862905ed0a963138b3684530a9410c893f0ada08a2152c2a504533d2411442a58452086433185fd127e2cdc15288fb08de5fb4079867b14e201540b68c7b12ce01ec7cb416d873206940b68082854b190c1148ca905b20bdc04897ed054a015216cc2290bfa151c0f982d90c86322464f9789087e45e2114ccaf0d7a1b2c369885105c208a2184c6532aa10b8649f8caf043215b400b42299912638c32142198c860b846558229026e24fc10c8919195108665e48b37043232bc63582f1061218bc17b422985c232ac1968ca90e520f1c10c8caf0cbe173c0ff893f2f3a2f2432186550dba1b14a318989258e22b411484e32a4a0242196cbc9166e190c36e8c6b064f0bc4625975c85ef14dc63d42e185ee0c9c32f8219195e2cdc63d862905c10c9e59b82f718f618a43218ca90c665b9217bc2190a6e32ba170c52d0a7602440a5805512ce04ec19b4279869a04ba10ccbc90c86195436e80090432) (q (ReplayFast.packedGroup 6 0x26e40a089ea835f06bc2459470835f051c02581490132025c0d7879b0ec226e4048821d038906be025956b144e0874048414983e2012c0a4813712e20e4ca3e4149828e14b40a381f1029225e44aa898715c606ba0a4c2a3028e1b141bf8a3f0b0608a44b189690282052429b895c84535d9c2b296fe844b0a8cc8d421d8096086409c8547114107c604c809b28e21d64991850306c1062e2998146830f1d84a384147a8e21d7c3ac8763105e4a640a38a230dbe07c4489818b148d051ea3887592646051c4cf875f105e1d8c04e809b089627dc52386dd0ca6061a0f8c099013a51a40468a0e83734a2cbb088ca835f5fb443f418b813a026c32a81878c961a44372418388ea52c20b8c8b1114e025c04d94a90f021de20b7c655012e026c10e94a90f020a820b5d46910061d8c04b89b8828f51244a84143802e006432c96470286087400c821502e65e1c36f86e1166a112c5964143802e006432c818682271b242a840af80aa4cdc07c408f8a5e1cbc4e3408d8a5a015e00680170a5e14a4295800d008a13a41a981f300ae617405782a90cc6023cc8d812108aa25cc04640af803a023e022866332360d640dc40578a5207cc006835309d23024891808f00ae42240c580af08aa023409c814280af006c00f804500ba015c3dc8757008a198c7648112815f023c00d852903e600341a986631d921d5c1ca87b1055602bc03e4143934e3182047c6c909d23024294800d0a56011404785892549023e0f9835308aa02348b187a3011e580c31c40ef8146008c53e40b9a6b20b0a046c35303e6005c11b916280e723c4097897480bf0d340b3855b171e04bc674400d8d9213a4046800d00be01cc32e897e80e713a4006805f0d9201cc3768209045e006c3b740738d92017c2748209001a09f4117405f8a5e14ac331800d0a5a017cb0b852900e63fbc01281f302e625dcbbe824b06aa457c8b385e1228901ce28580450d921bca031c47d07261be202fc663008a1b2428686f2809b253c254841f0c7500362978073001a0234a3585d10ba613a4a3986670a5a011436484c1257e05bc02f85850b12160412080b90672050c56380ef0452013402b80ba809b0114046946b0ba613a4a3992bf0a5a174436484c102de017c2c2858901720ce41148ac7028605c4333804d0a3a018c05781f1018319c455040b98cce006c06a80e301160b043b684e10be20c1a02fc6c9011a13a4a3984c102de51ac333804500be144406082c10285017e364808d09d251cc260816f28d6174c95f814700ba017a046c6b501726374296852b011a02e4187830d0616060a046c52f017205ac187830b059a06e4046830d045e016442682ce811b0c2c05c830d008a13a404685110cc606ba046c52f061602e4166852902e602340b5830d008a1bb4c3982c12bd208941aa82f50ce2223430042258dda14a4186830b008a13a436484c31f0e642cc2d4183830614bc0a38fee81730894186830f048a027c01b81430cba0f64185804510ca02e2125c0931c465bbc6f442458d9201142858225061a0c2c3dc86f3061a5562112c30d06160114030833c830701142748669016a062c02e987282d714a429781f282271ec416140bb82e607cc1aa800722be45147c59163207609542308b8e811b36f40818c83067634a203fce33211101b614482188087167c2ea896e805701b4764808d029e5dd4015859f12de5bfc2ea402b80da0a94015814f0cbe096403f8113020e010c05d86fd021a246438a86c70d1219acbcd86b30d6a4a1c02482450a5a050c2978b2902de047c287818281770184963946302860fc2021c6c7008a010c3398225017617c42af830b113d01fe01587151d9201fc0158715054a01b40a7816b1232197c343979b0d6a174c94382450a5a0fb4297837c848b49f42c583f9048a0e020b5c7151d921b1c03085f1296660b43d881432589053eb978399005624640b5814f011a01b432f87151d920a94125827705b21ec44c4986685b300ac1cc891902d6053ca594277873200ac48c816b029e52cc1c9827707f20a94015806d011a0e6448c816b029e092cb9782590e2a3b2436382b90f620414963986328c606cca96858b09d214bc3a682cf86aa01f2125c9190cbe1b1c47d852d049652ccb12949d10221f7a125c6db06660cbc4df41b78ba20f120b5c24b273217fa0a7c14f137e00ac04682a504b2044c08681b702d605bc99486db132e0d8c07f41b7811a1e94015825902263daa0a7c6b52c49023601589191d920a94182840d0ba25892036c02b07321c5426482591232197c76482a50e1652cc343840d05de3a5c15c81050c5a0b8c1f583e707b6023403697ed2f2e0e0c1c986f502d25a24399814f042a0b3c30881b70dfe0b6463142cf80321e3c0b3408d89e2167c16794a080db1c2c01583990e2a1324764865f04b252cc08282e307ce0f1c2b682b91d2e2464152840d05ee105c0468be918c601b46af408d854a040c41d8a3d071e023410c864317821954c62438f907636c421e8bf6811b2b8c5fd806d843658ca015c715003600ac06a802300da3d440fa814f011a24cc84b408d813e110c04680450cbe00b4c39821500da3d44a9797ed071e254c51289a11c7628421c7c4431ea2008c36c88510f2a0fcc99a95270c39023606a801b005a197c1cc82a5011a) (ReplayFast.packedGroup 6 0x294145991300761b24092874d0d060614020c2e72e7100ee1459913032e10a41dd803b2aee6594068804105ce5f5414140d1a7a6538a020c683030900ee238989e8017126424e849309420314068828b0b1a061c87e910d222e441c1dd800b20e60484087803b008240bc8818477084e143cc4f4121832e0eec0528ea7051652dc23185150a560484092874d21be5f3c0a6902f003e0a4414a90f32ef643ea090c0a51d4e572c42e81210e9a6454bea8566821f065c88a8ea70bfa1834309812521ce09740be92ef0e2e020421092cb2205002e24984a1222e12748838499221a3a9c246828b021e4344005860d03d9002e1dd94b708c607b4ae596c30b0606fc1d685ef00160b8a0dfc567003e576cc01410f8926128488b849d220e126488680c501a212342c681bf21a21ad435b803d222a3a9c14581d7038617f430990e704ba05f4977871701021084881892521be55dc23b902f052a0a4487d90f3021e221a0e1c6b50d6e3a9c23181d724e655dccb2844b191d06fe35b83bb1e59061e28e849d092612842c691f52432484479881b908d221740c3983483730ccc37d40a98a3a02a20d7c1af205a4f3c88084292222108417041af85160a5414790dd0e8243c20d5c1ab21de1d0400190db052a40aa0d5c28b051e0a3481590db030701640c1418b85164a1c8aa917322b60a3cae584752081061e8ba832f02524f220bec23f25fe07f4879874121bd05c624e849309421234c35937102e209740be9117240246bc11191ce82fb1c4c874851d239905c688c851d243905be10982113069053e25389e081fb126424e9113296e442a06bc04b1c45030e04b8acc815f137c33180b32b89025e06b8057012d027636186e50ec603f4521409780aa1b0c5888097161619440578afd0dbe1b943e080c3074e0b2c04e84590ec62bcc719843b01fb071c10f8158812f035c00780fd15ce046400781f30cc616241f388ab09da181429595b10206621c04b40fd962202bc57e843f001e015436186df0ca61b943e0845903e6030c1aa838311fa458a06bc0550d862c4453d8655015e2bf436f80d681bf188cb7c40af81fa037c22580fd01be02bc58586c700aa1b0c45b8ae716221b7432986e50ec6053c0b7986505fe4aac09983dd004905be2c08ae70af6068c0468bf314f5053e025811986aa01fa07ec0af1616015408c80fd02664cdc3c9932300aa2c44604808d034664a453d411980aa0c0c1ab80af1616012c5798e332d66167c08c8ae72a0e068c23682d3078e053c3fc41198ca62c4207ec04b160a01542c08025078e0f8c1f3810315ce26dc04684bb087229ecada865b0fc24e12057c055015e2b9c32b80fd15e60f4c71985b081fb16040578ae70cae176c0258b050a56024c4db83cd08720a02057c0550b0602bc275844b01f21b84bf4808d14f502be58880550d86012c36e86510dca1e743b18af31c6601fc08081c1015e0d4c5178a7a81af1b943e0934b14c901fe0a581f300fd030e1d08acc813b2b9c5858b110186027457940c396162c443288ae70dba17240468a99122e0f342958adc813b04643c84099992202ac5e84095831e0d52031c095013202744f98063002e00240a1890f01ae05c204ec099012a018c00481930185026604a8063001202640b794a88133025403180170286243c0b8806300121b6442887fb0f4e026404e9469143e112c07e4171801a281a0b7c2d11065025604a80630293005c04dc00f0055025604a890b02de214441887a700c6005c04e809b146e05242e583930356193204ac063002e604c0b788510f4e052404a891882df018c0b5c0090db105264a194491325051e2b1836482771df405640fd8c8651244cd40c3acc252d4a54409786aa19c2031c0c300c6221404b81391241025e06180fd1356232c0318885028e026404b81c50eba1d1c2a194cf134903f6061814701fa14dc4d240fd8186026404b8063110a04ec0e2875d0e8e533c46540638186018c29781ae80c7030c490816b12b2018c47c81b90eb9030e03180c311e6030c03194710eba1d8494587470f7e03f443c83a702fa22e207ec0630186051c07e97ed11e903f603180c328e21d749458147144e151c48140c38132025c0e1875d251603f406188c3028e22fc513956d11b6151c43a40fd8132025c0e187610f7e4d2a061c0c3042a051c031809b02921b6c007865f2f3a5e6cb97834903e6174c25c9405190a263413188bf01fa04e48424149818605bc110821b11c5030e0618097013622fc178814882df190c45f894305e205ba061c099012e030c0b58171027206fa0b5d7ed028d030e0b5814701320bbc17886db001e52cc1a488e1096e030c09c960c82d7025c04d8149853a061c3c34063828e14b40a48099013a025c0318939126213942b040638316051c0a486c50132027404b809b03e207cc0a5816b13f6224ca388af502720cec3ac856120ee42148488969130e4a64271981d2d3a018a0b5c16b142626bc571889883e3051cbf6818b0546051c0a486c50132025c02286f30b1608744d5896903e2631c4c3421d8132025c4dc816b0eba25b49458a2683e325a4a38875d251607c20b5c099013a05aa0f8d715042a0e2a0d7c099012e24844dc89aa8293052449094710ec21efc284414983e2026404b8149035e25e41bf82251356))) (q (ReplayFast.packedGroup 6 0x23cc2f84810b9a135c968405d80ba5daa01dc44b0075031650a8d2a80c72d945af8143162d00fe031803e815f018c064407580c61cda037c0630f99014e86581a10185013600685508043176c029822b324a13340108ba100a6008458f865900de61ac47f9371270e007406280d105de103c2ed86c50b8e02bca5f8b4910460e643c4879d1d2e0a7c18b933504da0bfc5ad80fd02b6013430384ef15390086037805330d6007406280d100421b6c47f840f00ea0622010c06f00a6007406280d105de103c18280fd0db6100429691a306160f3c01040d180de0bbc029801d19462f1c3108659297e208c3bb8b3504ce310c135807b2fda0152037c053003a176c068862100de31a45e3822b099a03dc59a406f80a6133400e80d10c42649403788230f3a0c74296853b1cc903f6362825681a3649465180d100a6176c6c48c21044208ac5d080f785e2464a068c01d324a0312057c659044255c4b8a4085848656e203ad1ad119a10647d4406facc2386c61193611745014e03a806f0d8a014c02282a680a7023403a80af00a61554331876f003a0214062964d00390316317862117410216068801c80df01d405780531cf6155407686630ede00742ed806f010a031442783cf01a3324c6fb8df50c4227c45c840c58cc6021475096d905c61bc447f86bb058502162e684570a8e13b2037c075015e014c73d855501da0364331876f003a103c2ed8305008a658c03780850c0e3aa41cf86108167078c37d40af8bb6027c05280230c322884378859b2885014e03a801d081e176c76480af018a014c331803c80a71ec433184c901e227b434580b302aa049c029840a818b1ec433186170f521324093806f05861974ba782e2815f624c0698449015e557c2aa98ab01e101d6299808d008a01d204bc4e1307e50aa03ac58b32c500ce3308922803b0074019809300ea14dc70c8ca70cc6309411086611bc2387c29587911bf101d600e8033012614dc03a8e1881034e7c6c64075944a1dbc0b38e1f0ca25df46538751108a207c06f8ba48067197c0078033139e20ec6de8c791ac236d447d86c30cf636ecb608075318a194c32a8d9f17f20f2454d83e7056901d66da8c791b522b8c29d8102806701d401985370ea2329c6128e1f1b1a020404b85451bf25d2c3b083e11eb23782054c655060625f2040c00f1c2a329c571852b1bf101d64478a25127628844f3854f0a861b74329889b084a27f2019c1cb0cbe00cc9af954d02ce2e941a6812f19f900f633e803c80e311bc32f96bb321600f617c8688806711bc32f97ab131a05b2010cb91182237dc5658d34803b00cc00e802118f2024c68f8d9f0dfa08542bc86531b750086010803d1276321c65080f71232328c365800900e900f6010803d1a8634b40e58d450d96002407480711a8d00f60c9830300125a8a010c0090042315c0bc8d2c80430024370802103f20512010cc870cae24ec0a18bc70daa14142c8401d806600f404986610012007449d8ca101ee1dbc65186cb0c86194436a401d8a56002433080811a86262c3b78d450d96007401040818606198404096f313fa2e443b7821f071a37d2040d6f31be500f601980810da20f8407f89cf18f2347c48c83032de636e46d486cb0c4e16540b04033806600f4004801707264b0c05484cd02862f1cb2396e5184502a660f8d871c2e2e7c1b48724807b00f4040c3e1139e2fe46b089191b721b2c004934505e20b8201ec033029200ee115817280671b4400b837f2ec6110c18583930a0a547cc3340218da621443ca93352de634d200ec21f16b5002e09e8ad68007000c14882951df5000e76d828f1db90006005800100661a0c2c6848d093a126400e851d00420a2c01d8003007a063c04081b9306a04a440640818b1a127424c801d10ba077c28e8021031e02049d5818a8103127424c851d0b82062a01ece791e020a3c784403b85ce48cc141803508ae112c39540218516477c01087410006277c8cb4021a3be0a2c8ea88a5051a060c8cb401d8a3a478c010801d025204ac797828b0d724a1c8ec828f261e4192010c51d23c6008428e91e31e5e145c01d91d9051e0a3483291a5013e016434b403b8a3a00ec8b94021806a1474145851700420eac8ec402180423cbc145828f051a41948d293cf036e4faa01dc1d911d900ce000851d00160004019828b0b1a128424e80a90006419c8ed828f05224794250849d2356380c9048685243a108401d96bf045900ee246845109a205c417040338b1a128424e80a900761234145851d23f200cc22b8451089605bc1434033806a00cc1e1828301d6057201dc51d1e6900060058499093a128414580012226442c21480fd0a2a000c70192732aee3ab4145872908961134818822b21c1000600580010516163427b84990d0643e48888265035d0006005849d000200ec34190f680770a2c0d5400180163bdc005858d0852145400085c1022211cc33c927311be15da000c00b0002184c2fe90d3007a002c145803b1d3643140408041218d0206062828b25fe4bbc38b8081084243349e790210d060a3c864403b84ba099434190e2800318341dd80a50516000474f9071024a644c28a874d008215ca000c3bb085200ec3bf868320de0344000810708ea4fea068c28b051e0a54836874120d500ee28a860d0776) (q (ReplayFast.packedGroup 6 0x674bf6934302963a24321806b2c66177421d406b843e177c2128a628083176c06780ed0082190c0a080e101260f3c32181410cae176cb15888900d608541808cc10c4a0e2c67340cf81da010437186430bb601c46cd8d09144e2b7c3c987bb07420e0c961947d02ce387c067896a81db0104371864300e203b47148d9b15be139a076c64301da5fb49a040ed8c86176c0708093079e057c5d58b7315c65fb453140e18a9e052c0f990968083190c03880e10f7603b46cd8a29008234241808f6f1c6e0adcbbe859f034608ea020c64300e201e4b5997311c6e0e841e383d31ab6071c0d183831bde029cbb38a2d181a1bbc37586f109125bfc37c83c1008103b632180ed01de040410f979308d5040632195eb0d460c0c0808e3716c628bc59340ef8d8a190c35f80ee81db1b1432186bf01da03be3cc879d2516207c37282d70dbe1a7c37083d30042179c10f89c916c6225c5c640ed8c860504321956b063a087c5a740e18c861afc3ca88350d4657aa038c0170012072442887950fde01c407080ed0c8605042f1846681db01c400b81c90f6a2142038c14900e203b4b7980e1801201c407040ed801208641ff8c6c81c302441ff805880e3005c038867731260e64068c4d32abe19842c3804b315a1ea492384c680e3005ca11800f0392214402586bd072603a441a8173042a0724428881b00e2089c474407182e608540e488510f2a006403840cf8b8e172c71740c5845605da036c63300d9016eba7805a808754b402189090f5a6192060c0292cd9020e04d805280e34cd418e8a1d0ca60312029c01700e201f42378667069a020c0b3824d00e61bec560808900a6013c35984f509e62b1c2fa40538cce11bc03e807101061bec1a68017049a059c0398ac101120784764803d284e023402986c7077a10340d284f5026214e40a54053869a11bc00786670d6e1ad4cb383150bea63740918129064259a4c26840d05f603b40294083ab7201c6022807d08de003c333803d00e200ac2d38ec9002e1004124839d0db64b0c0b380730f6200cc15d8017018101f61bf800f0cce1b1c01e975f020601f435a91870192033c37d83970105033e1bf91870d8e5d7c333803d001e0ddc041c7b10066034203ec1030136005c333803d06fe637420087571d921b6cb60810f01de19d437a978101061ec407094b300660424067807c81df1b6c077869c821f026c20086db1d921d5c333803d08de09240ff98dd06fe1b1c37d95b902ce01cc04487b1123a52cc1dc810706da0afa081c6c72ebe051c06d86c72ebe1ad408195ef0aca1bea081c66706fe1ad48c380f70e3e174435983970dea1ec427f94b303622b1c18940f78d121be449b86f681b751f4c32836f2a590346046858a8183059c10a9279069a001c05d80c1198633a40f78d08818308e41808b7530f22d9205dcc4d04722cfa029d3b103ea014a047c5a30df501f631c916280f724444ca405996d601646be805d00f6005c6c1407b80f62dac02c802b1af9016603e80591afe023c3118b6a811f5b946c0407b96d6003c6be807b00fb087c633407b8a66360c03d8cc90392214440d800f1afa01646bf861f00f901ee2998d83001e35f402c8d7f034e319a02cc07b1b0601640078d7d0c7e319a03ed6611b0101ee02c854d1586319c2a48d5f1b02003c6be8b6b09aa01ec317821f2cc2208c3bb8269046a01f202cc9ad18ce24649618d7d00b20e4c68680bb1b0607244288795011e4cd205dd2c3072634344d689191afa1dbc2628d810cc617145f581bd03d101664d68cc90ede3604330866300b1023e10f8b6a80fb360436289ad00fa35f44f88c6680fb197c2e795fb03fe102445a81ec80bf171c31486cf055e1e8441292a32d725f6202ec00f0a7600acbf740598dba301402c809100260794c62405998ce0c0418f80171b0635b45f580131afa0884b0a85370649013e2d396e92301011e5538ccd19fe2b8c6794013813600a402383c7002e100436d801317362d441798b3e8027026c00b84010db6017c0278167000e011c1e380130052276c11c821519ea31340e6962a808f004c04d865f0d8e17ec2f995470d66032402e804701d603648c08555284e005c20086db00a5011e32f85fb2a8e17cca31891f00b21b1c359805d0192026c04480db00fa06d40d9813b0896011a03ec40100fa021c94a83448113032407888d10d120b7c37c40138cbe004c04488c108621a3a044c6c70bf617cc35998f8810f0774344405f8cbe1d0c4c6804f900a2462023c00f0052197c363802b09e254bca3e995d2a5a24641c1867d03c210ac078839d2ee606c4128835d002e100436d807f2ee259b4043801513b6042449797212d420342014c65f00521604106991a8053003c0158017011e14b4bb8977d008e25d448a8953005223c2023c4e90d8e003c0158919317214ac060852d011e3b24c318017008e14b4007852f0a1e013cc9380ba808f003c015834d002e023cbb884e90d8e2464c5c852b01823b24c31852f0186013c02f851b0df60e0c02386c303e606ec00a405f80a62a94b3c929501123f345d6404f809e50e4c45805e81832464007802b002e13a476486c70412518c02e98f9258e23bc206852f0a5a07cc1a980c081a3005c02f40c98cf6046ca15408f8c0a0f9c2c4865f001e00ac7648fef0a56) (ReplayFast.packedGroup 6 0x29cc02292a480a30024005854100a90076004800f0012002c2a08af68017002c00e402b801e0022005c00b0a520022005c021001601c4653400b82ea399401080711bf2002c3a28e60804314cc004c02b00ba00240108ca0809f14dc02f400980560144027805d004200747078af7173e04e4a6781170e96002440b845d2dfd01460278051005601740108e0f15ee33e4073956c80a300ac02e80211b0d013e29d802b8ea200ac6c68c692de6016400b8d8b03922144336800d17d900ae0158e150292005c0e488511c26086470780030ca228cc09b402b80ca013c0158d490ea25df470f807d184a19540284065809e329c3a88e192efa387c328883901024e0c3f882cb00ca37e40a08275013901963a8804f2efa386470f8651010200ac6a489d50ea219449c1838306fe4b0c00e874f02ce19bc6f04051b0a20202027c0170136005c0e4885100561d4400180e91a8e5bb46a1402b8056013c653402b860600ac10a93350f36204c1a1402b80a24cd43ce885b02d60144015857900b738643288e1e80a3013c08e802b8ea25e740b38e1f0b9602a401580531849013e00b8069039100be00080bc801301746a14003800201c400b83930df60c2c37c92c303ce000c0b9800910da30b4046928702b5002600085812ebe17a2001c00107261bec0f384430df2234433d92c307320c2c330844b070e1324093969d016251841ec800108860c2c4368c2d02b6084c01b4001805e0004001819f009e000c00080510d8e1bac36286c90dce09ecaf482c31c66002403c404f80060004017819f00021ba4373827b152205ca017c001086a03b2004c0010d9206540a540038002014400184351289000e00186c5022600040cd8ec080071b1c36286c901da1364269805f1e360fbc78880090d350006001800100a21b9c37a86888007000c02886e70d1e137401786c70ece54cc4eb403f8c0608f2017c03f000603b426e802f0d5a1abc0279923049a00b44548246807f01443738689000603b426e80010d620bac37a803f0146082c0a7877a807f000417580510d8e1bac36286e701820aec01f8023003209bc5788eb8807f3bbc36386c50d92020a001c003005e017c04986c70d92000c02d803f280601447258e4304c2396a02dc6c70d920fbc028847b128900fe36486c707de116400194031c6a014472586eb0dce390c161815905920b1c7238f891c9100be28c80008007000428c800300be1b1c36483ef00ed000e02f807708b2000402886c70d8a1b240018f0901da16dc23d85511cf205d401789e905160a541498ee6805f0144784825f01723b9a001c05f0002106400184d30b723b32001c0ed0d8a1b2436386e70dd200bc02f841b0aa205d4000851b00a2135c238847b019e1a247858eab1e761aac24b8f230596074401f80b91ddd000600080f501da01440708ebf00021b24363806701ea1abc36280ed07de134c03283b32e9e11ec23893bb003e0144375805b0c0e1ba42ba86b101c22a8c143800301de15440ba84591cce3b4c13289e880cf000402f80ef01da03d4033842101c23b4a033c0e11d8d000607a80ef01da10a400085bd10123b3a000c0510dce1a24217842909b2137420785bd02a6040407f806701f6000424e806f1e563c8ca0681d5059601d2037c49d04ca01bc78f940d26e65132037c49d01f6075416580ae800303ec0338f251e663c84a2681d505961c6c1c4800100dd04061999935279503fe99d8ebe81eb3b04076880901da16f4214805f01de397407685bd085203bc02886e90d8e1bac36486e71d3e3c1c7888f7b07660fbcba78e730ad6116476f820504be0a540fd40ef81de03b42de8e4d0852038471f40ef81da202471f40938126396a076c0511289030602886c70dd61b9c10180c0800701440018e711cd20a3473740e18d8a1b242e09258819f014407d80f51ce10306261822a8173018402886c70dd61b24373822b0cba513c1fb847b017102aeb498b5080ef01dc1588093812621cc72940938826106c72740758fa601d2028c09300a21b141a686c70d9208ac0418ede81271ac4362809305be0b74c33409380a24a54363822b0d8a1b2475c808380e22bc203ccaf11d15017e02f805d0125017e049809b002e017a026c52f0099017e03c809313c6014c601805f1b7a337448c80290182320c0b38dd11b660c043b5405f9906017c601883b00f2337418080830896369c32d80ab15ea030c7b7852f1b65020e03c8cdd00be300c361883b0106369c32d925d0602300cbb780fe8107160c04989e312321c0a03cc09b0125017e0418092808f01c4703805f008e243202fc0710db6381a023c0711c0e5fb402c8399172a01c470386c5140607940238d3907265bfcbeb92c303ce017c331975f06fe1ec43aa822903ed017e70286dd182a183c954404795da011c6ea8c9706061b84ae092ab0ca63812023cb95192e045c0b284fb0125010603880411c1a011cbf686430082016404893431732087c073831c808f190c0208059012233cc023934301ce55aa023ca0900e2383432185db0a9e024c5cc805f063238242ae8dd88083011c32180711452010401185db00f2193c3b7833680f301e4b5983d30bc2356c6f7843b00d7112cbbe40478082190c36d819d00d6050429d814b008e3a2418088890bba3dba035c0410db6)))) (q (q (ReplayFast.packedGroup 6 0x24008807d2cda000c328810109ca056402f81432ec905660408663004a01f4001826d09a2272c34340118a56004402f408180fa051404082ef004a0e0c0aac6dd2c2e029c001883924761fc40898275011a01620a1c40f06820a62040c02506e209b403e8003010200240e795d70cd610e445d95288103020403e81452c2e000c012826d07061b7447b80a6810300bc040805f02670e0c008c44b0012009436e807d0022000cb0b865110721fc4b0b80032fc204069c18058814f4e0c08b4081804a09b403e80032c2e19442e4808109a2029a040c02500fa000c2e486512c2e0dc417280a304da009436e83830e0e527c335868d117613743f381ad2706050a017c081072e198c1bf805b05da00bcb8887ab0d1d02de91d806a8103003c1bf8397312618643d8403b83b6020405b803b29f902de04082fb03b602dc0079893000600943d884f9025203846408100816f076ca7e80818cc6020434740a7a8ea1c1a040c08103b64ad2040c6630b7e0114010403b8b7e016a00cd5ad10421f8c3fa83352fc2048a008c01906fe186401280030ca2585c36e86e5108a207c417803b0022058c056403b8ec6029c01d8fef0266071a01dc0b50a56017c1bf8663078e0f643e193ed069e0c4410a862f007602dc1d1806a80771724328868d2fee4f02008c58906fe198c2e680810021006601d80528007000c00c40fb800603ea055c003015502ee00180ba818b000c06241198006046204cc0030131030e00180c280e7000c03941538006285a01cc003007100560018014829f000c577414d8006059a0a5c00315e1052600189a8828f000cc234145800625da0a1c003131d050600188948277000c4254135800604d2098c0030d3504be00198f68257000c4fc41298006254a093c00312e9049600189c08247000c6ed4121800633a208ec003181d046e0018c90822f000c6bb4113800631ca087c00318c104260018c4c8207000c6674101800623c207fc003183503d6001891481df000c69940ed80062f9a073c0031985038600189a081af000c5ee40cf80062d92049c003171d01fe0018b2880eb000c59f406b80062dd202bc00316a100960018d9b000601d401283932586059c02b8c39013600643808bb880af0e4c37d81e725860c2c1bf95ef00fa016c41b8229012606d2012c0030c8634240128e0d1452289c3cd87f500ae38a402595550011015e00186431a1200947068a270f361d84514807500ae30e47ac838500d637ba02bc003004a16a40208053003100960018d090a5238a402b80030c860c0461c80290032009400585812ef900960018301003204d400582212e2e1a7cbbe87990f3613ac40f8761102617ac1e38025026622f203ac0031ab6190c03a8e0d314238ec3ca80090f76142203ac003109601fc03a80030c860a2c1c28029145101fe00186431ab60c0c425801900fe002c61c407f8006356c03f8e290a52000c02580090c8638ec706407f800600642d48057008101d602b8c3880e3000c04d8134809b19ac0ab403b8a560132001c071011a000a00bc95b011e03c2001c0170392214c03886bd007600243fe802900e235d42c48002807701c42c088c502e600a401d80748007000c03ac38100e9006603f80cf018632d409c8d9701ae07cc00c80e12e6203d40e086df1d12068c0048c090295038606b8e23019e030c65a81391b2e03bc619808d01cd006606780c3196a04e46cb8d5700320d7c281800881af01fc06780c3196a04e46cb96170096035c00482bd0dbe03d46ab407f819e0d4c0618cb50272365c0708383284607cc03f8ec3070a0402070ccb5019e030c682956d0f2a1eec1d08d96819f033c07080fb1bd2388c65a8e2f0722203c2a2983700bd038607d89771c0e038465a8141019e03ec71b96b30346355c02d858b0b3e0d94a9640e1996a050407d8de9186605fcb988f58819f03ec2948cb5009600240768d571c0e13940a08de90dbe38bc4bb80e12f4e033a07dc0ff01f504060468c3281ff160c10680b881f732d46cb80090dbe14bc7038141070a30cc33480fb06fe139451d83951d921d5c26487b11c5e1a2c33a8167096a172c1b98d0481f7002465a8d571c7614bc70340ed81da32d207ac6c327065cc41c181c1038e068c38495f1186503be14d829681af14a42d480d7161600240768d571c0e04e44bb802f1866365c14d81c713661d72076ce3b1c0d03a6361886081cf381c5718cb481c34b0c37d86f902ce163433587fe81b7050416940cf87263412060c05d0455010e37689e48003000402140bd8002036a05cc00113a502c6000872c815f000414240498002012204ec0011551024e0008a9c81070004c78408180021f7203cc00105a901de000847c80eb0004952406f800248ba034c001243d019e00081ec80cb00041b5405b80025d7a02ac0012581014600083bc805700041dc402180021bca00ec0010d71006665a98991aad002e32c959280130024007800b003200742a68e18803b00240058019003a1534653401d8012002c00c801d0a9a2e9200ec021043e00740058019001215042a58df909fa017a00ec019004200ac02d400b8032002c00485330185006603880090a8201440b98215003a005c00c800b00aa6564570405180121504000801d002e00640e4885100a2121400485850016) (q (ReplayFast.packedGroup 6 0xec00f868132b9007e377801500221e2c0028013287e00ec16d83750dda1a3437a827e802b00b400f839500420044002824f002600c437b942b0df60e0c1cb88d1006a1a3c74b840104561b6c4ed9617026a005201ac011001e004c1158021000a0e54127864f0cc21a0405f803d00861b6cc8480348087067c1a5403d845604541948367067e0052018c013045600840028395049e00b4008803107060e5c37a868d0d0e4e1c74b864f08021b6c4ed8035ac2e0052018c6f9006a1bbc0184035806a007c1ba8065116500c6008868f002608ac0108005072a093c01a80ad005a1bc417e937126a6042c5348d750b3e100400486db000e276c36f814d029602ac05d4021802200141cc809b07260c2cb7f86f903ce02bc37786f127e60084018803d1f12032c041856f02b500f6008844307320e4cbeb96ff03ce03c40828035015a121c00f810b06161a641a3852513b24fe41fb8543012900861c980112dfe079c04d800505b63034a3e803a8023001400880210732026c1c9830b2dfe032c0f3803b0ade020a010c011000a0e54127401b8042006c1bd8569007500463ab801080470ca4055807480370e5c07580b310bd00461ca8005001e006c12384c900be008c331807d00b623fcc2186890222041c086866b100e010c1368215002200f40a680250006188440c403d800a1b6c37d8519007a159401d401180b6198c0079843020e010c403810d022201f400283930022531c1b686db01fa00f602f803d07de182c0589362807b1434285860a8047008c00d84c9001e47b4123898100a6017447f809701ba0154321803d01820ca45d88b8d10d62c9a02ac6dd007b01746ba86db001e001402b800900c208ac194836700aa14b402f832307de00f47d14061881a52dc1df80bc80af017c2a9822b06520d9c02a803b1106065c0638056807706d4915812d0075015e25c820e80ab235cc62863280a7006c123805f000a05340128013000618840a596e48047003c00d84c9048e0434468983f0ded006e00780a1013e035401184430096006c0fa8053004a03d409481270dba195418092ab3202411a029c6db086a067c045404b80fa0dfc30c401b88865a8400d802d13ae0854118805d004a03d409481270dba1954b49403d807a106c20a91a2807b467c21091a880533d24014403ba512007201bc055049900be11093350f321e4c41793230606066200cc1410c420062014c00511ba00a4029802f0cc200a41a68005029a01cc0038037000602ec36193d70192009415c865122ce188c0254037800a0a6401e9167007609bc37d4029800a053401480bb01c900a6002814d004a172c02b852b00520a64001814f026a55c401b40578d8600140a685cb00ae033c054807e80af00140a6805701da035c11c86cf02a60184bbf820080c303fc71d859f0011015e32a805701ce2b4c0814057800a053410b8013000500be002814d005e024c0908279000a2372017c02f00a6004a017c005029a000cb0b8657005e012c10f8109021e044c37089048097033c02b8ddf00d500be0018657000a0534b0b802f0f324a2c40f94bf0c4604fc067402f8006195c002814d0b8e00bc03a810f0c46231a017c00300961484017404b8006195c002814d0b8e012c2f3881f270a033a025c005029a188c0254037806e012e99a80ce806f5574017d33501cd001633a80371ed600143318688800b00dc33a868d009600b400d82310046038c06a80a5013e028c01b802f001e1384002890101ea153c96a842f0559012e01b92c3010a19d4115804b0db6052c03081d3072a0ba41729909230a009403f8271019d0186025805f0db6052c001802f045600dcadc8675001e1a34c1f8107209a466c3178148809700bc96183831aea64940a5802506aa1b742978060806f00dc29b82ef005e4b0c1c1804b025204ac01286c30dba194c91d8124809700dc012802f1232141433a92c32b720b7c1d897a32f82175c141822b029606448cc40378cea657401b891900be0bbc01792c30706002436f804b0c9e198cc9280250296000cb0b85c904e60202025c037258656e431e958e806f00bc33a800f01aa038c27086870046198c32f9925004a000c09796e4805f4b0c01b82df005e198404295b9001e6494025834105f601141c3811910e203ec30c84c901e212b4241859b0049012e33092c3006e0b7c33a8086806f198433a8688805f198433a809f01ed003e03785290a66003c0018037023600bc08e82210a66012c091811b004a19440798008805f012c29980a7006e046c0078003004a19440049423070600bc07781a92d66036c09c81230a82030a053c53301a6112401d86fa806f14cc0258009004a10fc2998025001e000c298980f26f2017c01b814d0cd618841f44037804a017c2ed804b26f2603c29480090cd60534310803700de04c4349811b04420472037d3790cfa3b242c384d3065a034201bc05f301e0534310804b001214a42cc94230bb6198c022801100de05a4bc4813107de2152008c08d06fe198c00880a705760bbc01b8383004a01f40a28154814f00dc1c18215004a01f40a286dd00c1020691d811680c3000cb3680a70f22040201bc08109a20e2c1bf807d0c32112c9ad865d031a02b401b80b500c2120a040c05f005e04ca008c02f0706009436e80810896) (ReplayFast.packedGroup 5 0xa400b8011004a000c3289617000a05342e580130e0e575c335843f02ae0072006c013000e00a400a87150026198c34784b7000e00a400b8003004a00140a6800100120e64019824700be003400c4017800e005a00ac0452ae5004e00380290136000400480070052001400780150036004c36d8349003e00840238023005a04f40158e59026d00b607c811f14ee2b4c564402ba9962b8c1818d12804735547a38b0880431b7c01089c900462c9c5d58b730cb20d42011c6df0056008c5f283271a2d008e18193350f32207c0118c19299629e2011c65926c2008c586402b826e38941ad8c2a8043008410f802b026e0244181802f063629d2015c6510dbe008cace80f880471b7c1a8805906f25eb2010c6510dbe047c0108303005e532c58e4021826e0d445a9401f83ca000400486df000a24a43218021003e013a010cb3917964aa4636401f8dbe007c27297650c423a3200fc059178a0c9c59940138036004a00ec11d01de00bc08d401b800e00a417d80450c32096200ac08d0a5a004e001800700020024002802502965b94001814d0c46018c0d480388003001c01480010b025524009995d002a0bec1c08068802f026c0144015800e00a40009549002603641cc803328fa001c014800132ba552400980d90b021c7c37a8f990fa2054449540018b3e001c01480010cc21bb437d89b7138a55dc03c40138e3e0e6400b4011804a000c07a80e1005e04a2000c0070052026c0088001000e657402284f10d0602e403b971080030044003802907320014119995d0e2a54bca3e84f10cd61a0c26482470112041c086822b0092004c36d800106560272009c3d700fd00462cf800700521c7c347952f0572004404d81e505de0e6400286fb07363a5c00d833106560054009853701f9006e11586db02964512009c68f000e00a41cc871f2a5e1bec1cd8e970022026c1778013283a25ba00ac0070052026c11586fb070604ec03881bb016d004e11586db13b6018c012814b00ea0acc03f40118d1e001c014952f05f61c7c4ad808f0f61001e003804b0022198c343867b0d1e1d5c3d84007800a008400386b7006e004c115801b0c9e198400e8f49004a052c00a86dd03d6008a00ec70f0456010c36d80c5029a000c0a586230292413200dc01100420e54347801304564a540c040159aea08ac012814b069a1b7482689db01560262003c005002a004c00380510bb2019a003c3950022005416d801f0d1e0bf4085937126a661ac009822b0042001412689d9005602b42ec801d00361bc4534802d02960d348cb919b007e001a016c2c52a9a0fba00fc013002a0014377943f0f16))) (q (ReplayFast.packedGroup 4 0x2c006822b2732198c347819d00f60042006c0070052000c36d8349001e07cc005800d000e00a400186db06920174009800100120e64002801104a6020c53892830d66186c0338cad2b82150c283820f00bd0036003802900061b6c1a4805d00260004004800f04b6003412980119672297c19d8b5e801b001c0148399000a020c003802900061b6c19885130df5002e2e486510d7e004c00586630d1219ac0068961001e086400381370026198c56285ae801b004c00586630d1e12dc32886bf0002002436f8f5c8017172432886bf000e00a400186db06920174009800100121b7c002800f045620fc0068011005e09c410c98c500161c1c0268c6480231b7c35f86e510721e7440e806d318a2efc58c80df17e10036003800300ba08ac328800100121b7c0078137001a2f7c1a88bbc801b001c0148003000a1b6c1a48013107e004400080090dbe002c0064011800e00a400983990e2a00ca006cb57040e34c2005c00100121b7c35f865110c21edc43187e30b92004c22c843f06125e2443785b50cd60f7a001c0130002002436f8007000a053401280170006585c328800d00220054076817b001603a431086a90f6e017c9eb801d004e5f1491c4015804a005c001800d002200bc3288005029a033403f4011800200240068007028e) (q (ReplayFast.packedGroup 1 0x160078005000e00a400080090006017436d8349001602342968643004200360118e048017001c01480030db60d2402e8013000200241cc8005001e) (ReplayFast.packedGroup 0 0xf000e00a400080090006017436d83490016190c00280410019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39991 : (runProg 6 (evenMask 217) (s39991,get4 s39991 0) p39991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h46 h64 h78 h84 h90 h96 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39991 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,Z6884,(R u1 Z4 1)⟩,⟨(R u1 Z823 1),Z4564,(R Z7762 u28 28),(R u1 Z823 1)⟩,⟨(R Z1789 u43 43),(R Z5254 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2620,Z5772,Z2620,Z2620⟩⟩,⟨⟨Z164,Z3996,(R Z7068 u16 16),Z164⟩,⟨Z1070,(R (R Z4786 u90 90) u96 96),Z1070,Z1070⟩,⟨Z1971,(R (R Z5359 u90 90) u117 117),Z1971,Z1971⟩,⟨(R u120 Z2908 120),(R Z6094 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4212,Z7266,(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),Z4884,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5494,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3318,Z6466,Z3318,Z3318⟩⟩,⟨⟨Z575,Z4377,(R Z7499 u116 116),Z575⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5133 u84 84),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u126 Z2380 126),(R (R Z5613 u96 96) u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3527,Z6772,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3782,(R Z6902 u16 16),(R u65 Z23 65)⟩,⟨Z882,(R Z4636 u117 117),Z882,Z882⟩,⟨Z1834,Z5287,Z1834,Z1834⟩,⟨Z2669,Z5838,Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4023,(R Z7105 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1099,Z4806,Z1099,Z1099⟩,⟨(R u7 Z1997 7),(R Z5391 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2943 57),Z6198,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4263 u90 90) u96 96),(R Z7296 u16 16),(R u65 Z418 65)⟩,⟨Z1352,(R Z5066 u84 84),Z1352,Z1352⟩,⟨(R u107 Z2228 107),Z5525,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3359,Z6574,Z3359,Z3359⟩⟩,⟨⟨Z593,Z4416,Z7541,Z593⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5167 u84 84),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2441 127),Z5657,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3574,(R Z6796 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R Z6939 u16 16),(R u1 Z39 1)⟩,⟨Z942,(R Z4696 u117 117),Z942,Z942⟩,⟨Z1888,(R Z5317 u90 90),Z1888,Z1888⟩,⟨Z2729,(R Z5971 u16 16),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4128 u84 84) u90 90),(R Z7170 u116 116),(R u7 Z304 7)⟩,⟨Z1127,(R Z4827 u96 96),Z1127,Z1127⟩,⟨(R Z2053 u56 56),(R Z5427 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6310 u16 16) u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4289 u90 90),(R Z7398 u16 16),(R u14 Z459 14)⟩,⟨(R Z1390 u123 123),(R (R Z5089 u84 84) u96 96),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u108 Z2281 108),Z5559,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3428,(R Z6710 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R Z4464 u96 96),(R Z7590 u28 28),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5196 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2498 108),Z5688,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3619,Z6818,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R Z6996 u28 28),(R u65 Z71 65)⟩,⟨Z983,(R Z4763 u84 84),Z983,Z983⟩,⟨Z1931,(R Z5338 u90 90),Z1931,Z1931⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6030,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4163 u84 84),Z7214,(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),Z4851,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2078,Z5456,Z2078,Z2078⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6363 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z520,Z4325,(R (R Z7446 u16 16) u28 28),Z520⟩,⟨(R Z1471 u30 30),(R Z5110 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2320 u46 46),(R Z5590 u96 96),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3456,Z6742,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),Z4506,(R (R Z7695 u28 28) u116 116),(R u71 Z745 71)⟩,⟨Z1750,Z5223,Z1750,Z1750⟩,⟨Z2576,Z5730,Z2576,Z2576⟩,⟨Z3675,(R (R Z6846 u28 28) u116 116),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3754,Z6888,(R u1 Z10 1)⟩,⟨(R u65 Z847 65),(R Z4576 u117 117),Z7802,(R u65 Z847 65)⟩,⟨(R u107 Z1805 107),Z5262,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2635,(R Z5779 u117 117),Z2635,Z2635⟩⟩,⟨⟨(R Z188 u84 84),Z4002,(R (R Z7072 u16 16) u28 28),(R Z188 u84 84)⟩,⟨(R Z1075 u117 117),(R Z4791 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1975,(R Z5366 u90 90),Z1975,Z1975⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6111 u16 16),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4232,Z7275,(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),(R Z4890 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,(R Z5504 u117 117),Z2171,Z2171⟩,⟨Z3323,Z6506,Z3323,Z3323⟩⟩,⟨⟨(R u108 Z579 108),Z4384,(R Z7510 u116 116),(R u108 Z579 108)⟩,⟨Z1556,(R Z5142 u84 84),Z1556,Z1556⟩,⟨(R u126 Z2391 126),(R Z5627 u96 96),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3534,(R Z6782 u16 16),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,(R Z6907 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4654,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u108 Z1849 108),Z5293,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2676,(R Z5848 u117 117),Z2676,Z2676⟩⟩,⟨⟨(R u14 Z265 14),Z4028,(R Z7130 u28 28),(R u14 Z265 14)⟩,⟨Z1104,Z4811,Z1104,Z1104⟩,⟨(R u71 Z2013 71),(R Z5397 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),Z6222,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4268 u90 90),(R Z7300 u16 16),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R Z5071 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5530,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3378,Z6618,Z3378,Z3378⟩⟩,⟨⟨(R u14 Z609 14),(R Z4430 u96 96),(R Z7550 u116 116),(R u14 Z609 14)⟩,⟨Z1659,(R Z5173 u84 84),Z1659,Z1659⟩,⟨Z2454,Z5664,Z2454,Z2454⟩,⟨Z3593,(R Z6804 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3837,Z6947,(R u1 Z43 1)⟩,⟨(R Z964 u84 84),(R Z4716 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1898,(R Z5322 u90 90),Z1898,Z1898⟩,⟨Z2743,Z5982,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4138 u84 84) u96 96),(R Z7191 u16 16),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R Z4832 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2059 120),(R Z5433 u96 96),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6322 u16 16),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4296 u90 90),(R (R Z7409 u16 16) u116 116),(R Z488 u78 78)⟩,⟨Z1430,(R Z5094 u84 84),Z1430,Z1430⟩,⟨(R u108 Z2285 108),Z5564,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3437,Z6718,Z3437,Z3437⟩⟩,⟨⟨Z705,Z4475,(R (R Z7595 u28 28) u116 116),Z705⟩,⟨Z1714,(R Z5201 u90 90),Z1714,Z1714⟩,⟨(R u57 Z2512 57),(R Z5694 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,Z6822,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3877,Z7037,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z994 u28 28),Z4769,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1943,(R (R Z5344 u90 90) u96 96),Z1943,Z1943⟩,⟨(R u126 Z2818 126),Z6046,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4170 u84 84),Z7226,(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),Z4860,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5462,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3205 126),Z6378,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4331,(R (R Z7452 u16 16) u28 28),(R u107 Z526 107)⟩,⟨Z1476,(R (R Z5116 u84 84) u96 96),Z1476,Z1476⟩,⟨Z2328,(R (R Z5594 u96 96) u117 117),Z2328,Z2328⟩,⟨Z3498,(R Z6749 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z751 71),Z4526,(R Z7734 u28 28),(R u71 Z751 71)⟩,⟨Z1756,(R Z5235 u96 96),Z1756,Z1756⟩,⟨Z2584,Z5741,Z2584,Z2584⟩,⟨Z3691,(R Z6854 u116 116),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,Z6892,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z4584,Z7818,(R u65 Z854 65)⟩,⟨Z1819,Z5269,Z1819,Z1819⟩,⟨Z2655,Z5818,Z2655,Z2655⟩⟩,⟨⟨(R Z192 u84 84),Z4010,(R Z7076 u16 16),(R Z192 u84 84)⟩,⟨Z1082,(R (R Z4795 u90 90) u117 117),Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R Z5371 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2935 57),Z6134,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4240 u117 117),(R Z7281 u116 116),(R u71 Z369 71)⟩,⟨(R u121 Z1279 121),(R Z4899 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2187,(R Z5514 u96 96),Z2187,Z2187⟩,⟨Z3333,(R Z6538 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z583,Z4396,Z7516,Z583⟩,⟨Z1591,(R Z5149 u84 84),Z1591,Z1591⟩,⟨Z2405,(R Z5636 u96 96),Z2405,Z2405⟩,⟨Z3550,(R Z6786 u16 16),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,Z6916,(R u65 Z31 65)⟩,⟨(R Z915 u90 90),Z4674,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1857,(R Z5299 u117 117),Z1857,Z1857⟩,⟨Z2686,(R Z5864 u117 117),Z2686,Z2686⟩⟩,⟨⟨Z286,(R Z4035 u117 117),Z7145,Z286⟩,⟨Z1113,Z4816,Z1113,Z1113⟩,⟨(R u71 Z2021 71),(R Z5403 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2953 121),Z6238,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z436,(R Z4275 u90 90),Z7309,Z436⟩,⟨Z1372,(R (R Z5076 u84 84) u90 90),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5537,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3385,Z6634,Z3385,Z3385⟩⟩,⟨⟨Z644,(R Z4442 u96 96),(R Z7566 u116 116),Z644⟩,⟨(R u1 Z1674 1),(R (R Z5179 u84 84) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z5668 u117 117),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3609,(R Z6808 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R Z6957 u116 116),(R u65 Z63 65)⟩,⟨Z969,(R Z4754 u84 84),Z969,Z969⟩,⟨(R Z1920 u117 117),(R Z5328 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2777 62),Z6001,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4142 u84 84),(R Z7197 u16 16),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),Z4839,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2068 120),Z5444,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3071,(R (R Z6341 u16 16) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4307 u90 90),(R Z7418 u16 16),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5100 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 Z2294 108),Z5570,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3445,Z6722,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),Z4486,Z7637,(R u7 Z722 7)⟩,⟨Z1727,(R Z5206 u90 90),Z1727,Z1727⟩,⟨(R u121 Z2541 121),(R Z5703 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,Z6832,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3966,(R Z7043 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,Z4774,Z1032,Z1032⟩,⟨Z1951,(R (R (R Z5348 u90 90) u96 96) u117 117),Z1951,Z1951⟩,⟨(R (R Z2849 u56 56) u63 63),Z6058,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4184 u84 84),Z7232,(R u71 Z333 71)⟩,⟨Z1193,(R Z4864 u117 117),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5468,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3209 126),Z6398,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4343,(R (R Z7466 u16 16) u116 116),(R u107 Z538 107)⟩,⟨Z1487,(R (R Z5122 u84 84) u96 96),Z1487,Z1487⟩,⟨Z2336,(R Z5601 u96 96),Z2336,Z2336⟩,⟨Z3505,Z6757,Z3505,Z3505⟩⟩,⟨⟨(R Z806 u78 78),Z4536,(R Z7743 u28 28),(R Z806 u78 78)⟩,⟨Z1760,(R Z5242 u96 96),Z1760,Z1760⟩,⟨Z2596,Z5761,Z2596,Z2596⟩,⟨Z3710,(R Z6861 u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,Z6896,(R u65 Z19 65)⟩,⟨Z873,Z4630,Z7826,Z873⟩,⟨Z1825,(R Z5273 u117 117),Z1825,Z1825⟩,⟨(R (R Z2663 u116 116) u123 123),Z5826,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4019,Z7083,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1092,Z4801,Z1092,Z1092⟩,⟨(R u7 Z1992 7),(R Z5377 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z6150,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4254 u90 90),(R Z7292 u116 116),(R u1 Z389 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5060 u84 84) u96 96),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5519 u96 96),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3352,(R Z6558 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z589,Z4404,(R Z7525 u28 28),Z589⟩,⟨(R u127 Z1597 127),(R (R Z5153 u84 84) u117 117),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z5645 u96 96),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3568,(R Z6792 u16 16),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z35,Z3817,(R Z6935 u16 16),Z35⟩,⟨Z926,(R Z4680 u117 117),Z926,Z926⟩,⟨Z1871,(R Z5308 u117 117),Z1871,Z1871⟩,⟨Z2722,Z5962,Z2722,Z2722⟩⟩,⟨⟨(R Z295 u78 78),(R Z4123 u84 84),(R Z7156 u116 116),(R Z295 u78 78)⟩,⟨Z1123,Z4821,Z1123,Z1123⟩,⟨Z2035,(R Z5410 u90 90),Z2035,Z2035⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z6294 u16 16),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4283 u90 90),(R Z7353 u28 28),(R u14 Z452 14)⟩,⟨Z1379,(R (R Z5082 u84 84) u90 90),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5545,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3422,Z6662,Z3422,Z3422⟩⟩,⟨⟨(R Z650 u78 78),(R Z4451 u96 96),(R Z7578 u28 28),(R Z650 u78 78)⟩,⟨(R u65 Z1695 65),(R (R Z5188 u84 84) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2487 108),Z5682,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3614,Z6812,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R Z6990 u116 116),(R u65 Z67 65)⟩,⟨Z976,(R Z4758 u84 84),Z976,Z976⟩,⟨Z1924,(R Z5333 u90 90),Z1924,Z1924⟩,⟨(R u62 Z2790 62),Z6018,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4150 u84 84),(R Z7205 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),Z4844,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2073 120),Z5449,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6350,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4319 u96 96),(R (R Z7432 u16 16) u116 116),(R Z515 u43 43)⟩,⟨Z1461,(R Z5105 u84 84),Z1461,Z1461⟩,⟨Z2313,Z5579,Z2313,Z2313⟩,⟨Z3451,Z6735,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z736 71),Z4494,Z7667,(R u71 Z736 71)⟩,⟨Z1743,Z5216,Z1743,Z1743⟩,⟨(R Z2556 u117 117),(R Z5713 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3668,(R Z6840 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z158,Z3983,Z7059,Z158⟩,⟨Z1046,(R Z4780 u117 117),Z1046,Z1046⟩,⟨Z1961,(R Z5355 u90 90),Z1961,Z1961⟩,⟨(R u120 Z2858 120),Z6074,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4203 u96 96),Z7242,(R u7 Z338 7)⟩,⟨(R u120 Z1212 120),Z4878,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2128 121),Z5482,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z6446,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4371 u96 96),(R (R Z7477 u16 16) u116 116),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R Z1497 u125 125),(R Z5128 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2345 u125 125),(R Z5609 u96 96),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3517,Z6765,Z3517,Z3517⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4548,(R Z7753 u28 28),(R (R Z810 u78 78) u96 96)⟩,⟨Z1764,Z5250,Z1764,Z1764⟩,⟨Z2611,Z5766,Z2611,Z2611⟩,⟨Z3733,(R Z6867 u116 116),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,Z6885,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),Z4568,(R (R Z7768 u28 28) u116 116),(R u65 Z840 65)⟩,⟨(R Z1790 u43 43),Z5256,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2623,Z5774,Z2623,Z2623⟩⟩,⟨⟨Z165,(R Z3998 u96 96),(R Z7069 u16 16),Z165⟩,⟨(R Z1072 u117 117),(R Z4787 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1972,(R Z5361 u90 90),Z1972,Z1972⟩,⟨(R u120 Z2914 120),Z6098,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4215,Z7267,(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),(R Z4885 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2161 u46 46),(R Z5495 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3319,Z6470,Z3319,Z3319⟩⟩,⟨⟨(R u108 Z576 108),Z4380,Z7501,(R u108 Z576 108)⟩,⟨Z1553,(R (R Z5134 u84 84) u117 117),Z1553,Z1553⟩,⟨(R u126 Z2382 126),(R Z5615 u96 96),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3530,(R Z6779 u16 16),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3783,Z6903,(R u65 Z24 65)⟩,⟨Z887,Z4643,Z887,Z887⟩,⟨Z1837,(R Z5288 u117 117),Z1837,Z1837⟩,⟨Z2670,Z5841,Z2670,Z2670⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4024,Z7107,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1101 u30 30),Z4807,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2007 71),(R Z5392 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2944 57),Z6202,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4264 u90 90) u96 96),(R (R Z7297 u16 16) u28 28),(R u65 Z421 65)⟩,⟨Z1358,(R Z5067 u84 84),Z1358,Z1358⟩,⟨(R u107 Z2230 107),Z5526,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3372,(R Z6594 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z599,(R Z4422 u96 96),(R Z7544 u116 116),Z599⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5168 u84 84) u117 117),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u127 Z2443 127),Z5658,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3575,Z6798,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R Z6940 u16 16),(R u1 Z40 1)⟩,⟨Z943,Z4702,Z943,Z943⟩,⟨Z1893,(R Z5319 u90 90),Z1893,Z1893⟩,⟨Z2735,Z5974,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z305 7),(R Z4131 u84 84),(R Z7172 u116 116),(R u7 Z305 7)⟩,⟨Z1128,(R Z4828 u96 96),Z1128,Z1128⟩,⟨(R Z2054 u56 56),Z5429,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6311 u16 16) u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z470,(R Z4291 u90 90),(R Z7400 u16 16),Z470⟩,⟨(R Z1391 u123 123),(R Z5090 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u108 Z2282 108),Z5560,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3430,Z6713,Z3430,Z3430⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),Z4472,(R Z7591 u28 28),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z5197 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2504 u128 128),(R Z5689 u117 117),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3620,(R Z6819 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z87,Z3874,(R (R Z6999 u28 28) u116 116),Z87⟩,⟨Z986,(R (R Z4764 u84 84) u117 117),Z986,Z986⟩,⟨Z1934,(R (R Z5340 u90 90) u96 96),Z1934,Z1934⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6031,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4167 u84 84),Z7216,(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),Z4853,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z5457,Z2083,Z2083⟩,⟨(R u62 Z3181 62),Z6366,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z522,Z4327,(R (R Z7447 u16 16) u28 28),Z522⟩,⟨(R Z1472 u30 30),(R (R Z5111 u84 84) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2323,(R Z5591 u96 96),Z2323,Z2323⟩,⟨Z3458,Z6743,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z746 71),Z4508,Z7712,(R u71 Z746 71)⟩,⟨Z1752,Z5228,Z1752,Z1752⟩,⟨Z2579,(R Z5734 u117 117),Z2579,Z2579⟩,⟨Z3677,(R Z6847 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,Z6889,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4581,(R Z7806 u116 116),(R u65 Z849 65)⟩,⟨(R u107 Z1808 107),Z5263,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2637,Z5781,Z2637,Z2637⟩⟩,⟨⟨Z189,Z4004,(R Z7073 u16 16),Z189⟩,⟨Z1076,(R Z4792 u90 90),Z1076,Z1076⟩,⟨Z1976,(R Z5367 u90 90),Z1976,Z1976⟩,⟨(R (R u120 Z2928 120) u128 128),Z6114,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4235,Z7277,(R u71 Z366 71)⟩,⟨(R u121 Z1274 121),Z4892,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2173 108),(R Z5509 u96 96),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3325,(R Z6526 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z580,Z4392,(R Z7512 u28 28),Z580⟩,⟨Z1559,(R Z5143 u84 84),Z1559,Z1559⟩,⟨(R Z2396 u78 78),(R (R Z5628 u96 96) u117 117),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3545,(R (R Z6783 u16 16) u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3799,Z6910,(R u65 Z28 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4658 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1851,(R Z5294 u117 117),Z1851,Z1851⟩,⟨Z2680,(R Z5853 u117 117),Z2680,Z2680⟩⟩,⟨⟨(R u14 Z267 14),Z4030,(R Z7131 u28 28),(R u14 Z267 14)⟩,⟨Z1105,(R Z4813 u96 96),Z1105,Z1105⟩,⟨(R u71 Z2016 71),(R Z5398 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2948 57),(R Z6226 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4271 u90 90),(R Z7301 u16 16),(R u65 Z428 65)⟩,⟨Z1368,(R (R Z5073 u84 84) u90 90),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5532,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3380,(R Z6622 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z625,(R Z4431 u96 96),Z7551,Z625⟩,⟨(R u1 Z1663 1),(R (R Z5174 u84 84) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5665,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3595,Z6805,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3841,Z6948,(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R Z4751 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1899,(R (R Z5323 u90 90) u117 117),Z1899,Z1899⟩,⟨Z2744,Z5986,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4139 u84 84) u96 96),(R (R Z7192 u16 16) u28 28),(R u7 Z312 7)⟩,⟨(R u7 Z1137 7),(R (R Z4834 u96 96) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2061,(R Z5437 u96 96),Z2061,Z2061⟩,⟨(R u57 Z3020 57),(R Z6326 u16 16),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4298 u90 90) u117 117),(R Z7412 u16 16),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5096 u84 84),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u108 Z2286 108),Z5566,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3439,Z6719,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z716 7),Z4476,(R Z7596 u28 28),(R u7 Z716 7)⟩,⟨Z1723,(R Z5202 u90 90),Z1723,Z1723⟩,⟨(R u57 Z2518 57),Z5696,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,(R Z6827 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3878,Z7039,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z996 u28 28),Z4770,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1945 u46 46),(R (R Z5345 u90 90) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2825,Z6047,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),(R Z4172 u84 84),Z7227,(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),Z4861,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),Z5465,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3206 126),Z6382,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4332,(R Z7454 u16 16),(R u107 Z529 107)⟩,⟨Z1481,(R (R Z5117 u84 84) u96 96),Z1481,Z1481⟩,⟨Z2330,(R Z5596 u96 96),Z2330,Z2330⟩,⟨Z3500,Z6751,Z3500,Z3500⟩⟩,⟨⟨Z754,Z4531,(R (R Z7739 u28 28) u116 116),Z754⟩,⟨Z1757,(R Z5237 u96 96),Z1757,Z1757⟩,⟨Z2585,(R Z5743 u117 117),Z2585,Z2585⟩,⟨Z3696,Z6856,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,Z6893,(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z4623,Z7820,(R u65 Z856 65)⟩,⟨Z1821,Z5270,Z1821,Z1821⟩,⟨Z2658,(R Z5819 u117 117),Z2658,Z2658⟩⟩,⟨⟨(R Z193 u84 84),Z4011,(R Z7077 u16 16),(R Z193 u84 84)⟩,⟨Z1086,(R Z4797 u90 90),Z1086,Z1086⟩,⟨(R u7 Z1986 7),(R Z5374 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2936 57),Z6138,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4247,Z7282,(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),(R (R Z5057 u84 84) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5515 u96 96),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3337,(R Z6542 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u108 Z585 108),Z4399,(R Z7520 u116 116),(R u108 Z585 108)⟩,⟨(R u127 Z1592 127),(R Z5150 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z5638 u96 96),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3563,(R Z6787 u16 16),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R Z6932 u16 16),(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4675,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u108 Z1859 108),Z5301,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2687 u56 56),(R Z5947 u116 116),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨Z289,(R Z4036 u117 117),(R Z7150 u116 116),Z289⟩,⟨Z1114,Z4818,Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R (R Z5404 u90 90) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z6254 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,(R Z4276 u90 90),(R Z7322 u28 28),Z440⟩,⟨Z1373,(R (R Z5078 u84 84) u90 90),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5540,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3386,(R Z6646 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z646 u78 78),(R Z4446 u96 96),(R Z7568 u28 28),(R Z646 u78 78)⟩,⟨(R u65 Z1689 65),(R Z5181 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z5670,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3610,Z6809,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R Z6961 u28 28),(R u65 Z64 65)⟩,⟨Z971,(R (R Z4755 u84 84) u96 96),Z971,Z971⟩,⟨(R Z1921 u117 117),(R Z5329 u90 90),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2780 62),Z6002,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4143 u84 84),(R (R Z7200 u16 16) u116 116),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z4841,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2070 120),Z5446,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z6342 u16 16) u116 116),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z493,(R Z4308 u90 90),(R (R Z7421 u16 16) u116 116),Z493⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5102 u84 84) u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2295,Z5572,Z2295,Z2295⟩,⟨Z3446,Z6724,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),Z4489,(R Z7641 u116 116),(R u7 Z723 7)⟩,⟨Z1729,(R Z5209 u96 96),Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z5710,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,(R Z6837 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3978 u84 84),Z7048,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,Z4776,Z1038,Z1038⟩,⟨Z1952,(R (R Z5350 u90 90) u96 96),Z1952,Z1952⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6062 u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z334,(R Z4191 u90 90),Z7233,Z334⟩,⟨Z1196,Z4866,Z1196,Z1196⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5469 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z6410 u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z540,Z4352,(R Z7468 u16 16),Z540⟩,⟨Z1490,(R (R (R Z5123 u84 84) u96 96) u117 117),Z1490,Z1490⟩,⟨Z2339,(R Z5602 u96 96),Z2339,Z2339⟩,⟨Z3506,Z6759,Z3506,Z3506⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4539 u117 117),(R (R Z7746 u28 28) u116 116),(R (R Z807 u78 78) u96 96)⟩,⟨Z1761,(R Z5245 u96 96),Z1761,Z1761⟩,⟨(R Z2607 u116 116),Z5762,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3712,Z6862,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,Z6898,(R u65 Z20 65)⟩,⟨Z875,Z4631,Z7831,Z875⟩,⟨Z1828,Z5275,Z1828,Z1828⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z5828 u117 117),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4020,Z7084,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1095,Z4802,Z1095,Z1095⟩,⟨(R u7 Z1993 7),(R (R Z5378 u90 90) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),(R Z6174 u16 16),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4255 u90 90),(R Z7293 u16 16),(R u1 Z392 1)⟩,⟨(R Z1312 u28 28),(R Z5062 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5521,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3353,(R (R Z6562 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u108 Z590 108),(R Z4407 u117 117),(R (R Z7529 u28 28) u116 116),(R u108 Z590 108)⟩,⟨(R u127 Z1598 127),(R Z5155 u84 84),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2435 127),(R (R Z5648 u96 96) u117 117),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3569,Z6793,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,(R (R Z6936 u16 16) u28 28),(R u1 Z36 1)⟩,⟨Z935,Z4688,Z935,Z935⟩,⟨Z1873,(R (R Z5314 u90 90) u96 96),Z1873,Z1873⟩,⟨Z2723,Z5966,Z2723,Z2723⟩⟩,⟨⟨Z296,(R Z4124 u84 84),Z7158,Z296⟩,⟨Z1124,(R Z4822 u117 117),Z1124,Z1124⟩,⟨Z2041,(R (R Z5413 u90 90) u117 117),Z2041,Z2041⟩,⟨Z2965,(R Z6298 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R u14 Z453 14),(R Z4284 u90 90),(R Z7355 u28 28),(R u14 Z453 14)⟩,⟨Z1381,(R (R Z5083 u84 84) u90 90),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5546,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3424,(R Z6666 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z651,(R Z4452 u96 96),(R Z7586 u116 116),Z651⟩,⟨(R u65 Z1698 65),(R Z5193 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,(R Z5683 u117 117),Z2489,Z2489⟩,⟨Z3615,Z6815,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R Z6993 u28 28),(R u65 Z68 65)⟩,⟨Z977,(R Z4760 u84 84),Z977,Z977⟩,⟨Z1925,(R Z5334 u90 90),Z1925,Z1925⟩,⟨(R u62 Z2792 62),(R Z6022 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4151 u84 84),Z7208,(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z4845 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2074,(R Z5450 u117 117),Z2074,Z2074⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),Z6354,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R Z517 u43 43),Z4322,(R Z7437 u16 16),(R Z517 u43 43)⟩,⟨Z1464,(R Z5107 u84 84),Z1464,Z1464⟩,⟨(R Z2316 u46 46),(R Z5582 u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3452,(R Z6738 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z739 71),Z4496,Z7672,(R u71 Z739 71)⟩,⟨Z1744,(R Z5218 u117 117),Z1744,Z1744⟩,⟨Z2560,Z5715,Z2560,Z2560⟩,⟨Z3670,(R Z6841 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z161,(R Z3986 u90 90),Z7061,Z161⟩,⟨Z1049,Z4782,Z1049,Z1049⟩,⟨Z1963,(R Z5356 u90 90),Z1963,Z1963⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6078,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4206,Z7243,(R u7 Z340 7)⟩,⟨(R u120 Z1224 120),(R Z4879 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2136,Z5483,Z2136,Z2136⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z6450,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z4372 u96 96),(R (R Z7481 u16 16) u116 116),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R Z1498 u125 125),(R Z5130 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2346 u125 125),(R Z5610 u96 96),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3519,Z6766,Z3519,Z3519⟩⟩,⟨⟨Z811,Z4559,(R Z7754 u28 28),Z811⟩,⟨Z1768,Z5251,Z1768,Z1768⟩,⟨(R Z2612 u116 116),Z5768,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3735,Z6868,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3752,(R Z6886 u16 16),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),Z4570,Z7798,(R u65 Z843 65)⟩,⟨(R Z1791 u43 43),Z5258,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2632,(R Z5775 u117 117),Z2632,Z2632⟩⟩,⟨⟨Z166,(R Z3999 u96 96),(R Z7070 u16 16),Z166⟩,⟨(R Z1073 u117 117),(R Z4788 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1973,(R Z5363 u90 90),Z1973,Z1973⟩,⟨(R u120 Z2920 120),Z6102,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4226,Z7272,(R u71 Z363 71)⟩,⟨(R u57 Z1244 57),Z4887,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5497,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3321,(R Z6486 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z577,Z4382,(R Z7502 u28 28),Z577⟩,⟨Z1554,(R Z5136 u84 84),Z1554,Z1554⟩,⟨(R u126 Z2386 126),(R Z5625 u96 96),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3531,(R Z6780 u16 16),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3786,Z6905,(R u65 Z25 65)⟩,⟨Z897,Z4644,Z897,Z897⟩,⟨Z1845,Z5290,Z1845,Z1845⟩,⟨Z2674,(R Z5843 u117 117),Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4026,(R Z7116 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1102 u30 30),Z4808,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2010 71),(R (R Z5393 u90 90) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z6206,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4266 u90 90),(R Z7298 u16 16),(R u65 Z422 65)⟩,⟨Z1359,(R Z5068 u84 84),Z1359,Z1359⟩,⟨(R u107 Z2233 107),Z5527,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3373,Z6602,Z3373,Z3373⟩⟩,⟨⟨(R u14 Z602 14),(R Z4423 u96 96),Z7546,(R u14 Z602 14)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5170 u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z5659 u117 117),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3589,Z6799,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R Z6941 u16 16),(R u1 Z41 1)⟩,⟨Z958,Z4704,Z958,Z958⟩,⟨Z1894,(R Z5320 u90 90),Z1894,Z1894⟩,⟨Z2740,Z5977,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z306 7),(R Z4134 u84 84),(R Z7189 u16 16),(R u7 Z306 7)⟩,⟨Z1129,(R Z4830 u96 96),Z1129,Z1129⟩,⟨(R Z2055 u56 56),(R Z5431 u96 96),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6314 u16 16),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z481,(R Z4292 u90 90),(R (R Z7401 u16 16) u28 28),Z481⟩,⟨(R Z1392 u123 123),(R Z5091 u84 84),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u108 Z2283 108),Z5561,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3433,(R Z6716 u16 16),Z3433,Z3433⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z4473,(R Z7592 u28 28),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1706,(R Z5198 u90 90),Z1706,Z1706⟩,⟨Z2507,Z5691,Z2507,Z2507⟩,⟨Z3632,Z6820,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z7016,Z88⟩,⟨Z989,(R Z4766 u84 84),Z989,Z989⟩,⟨Z1937,(R (R Z5341 u90 90) u96 96),Z1937,Z1937⟩,⟨(R u126 Z2815 126),Z6034,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4168 u84 84),(R Z7217 u28 28),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),Z4854,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z5458,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6370,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u107 Z523 107),Z4329,(R (R Z7448 u16 16) u28 28),(R u107 Z523 107)⟩,⟨Z1474,(R Z5113 u84 84),Z1474,Z1474⟩,⟨Z2325,(R Z5592 u96 96),Z2325,Z2325⟩,⟨Z3489,Z6745,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z748 71),Z4515,Z7717,(R u71 Z748 71)⟩,⟨Z1754,(R Z5231 u117 117),Z1754,Z1754⟩,⟨Z2581,Z5738,Z2581,Z2581⟩,⟨Z3689,Z6849,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,Z6890,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z4582,(R Z7810 u116 116),(R u65 Z851 65)⟩,⟨Z1814,(R Z5264 u117 117),Z1814,Z1814⟩,⟨Z2651,(R Z5784 u117 117),Z2651,Z2651⟩⟩,⟨⟨(R Z190 u84 84),Z4006,(R Z7074 u16 16),(R Z190 u84 84)⟩,⟨Z1077,(R Z4793 u90 90),Z1077,Z1077⟩,⟨Z1977,(R Z5368 u90 90),Z1977,Z1977⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6115,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),Z4236,Z7278,(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),(R Z4894 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2175 108),(R Z5511 u96 96),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3326,(R Z6527 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u108 Z581 108),Z4394,Z7513,(R u108 Z581 108)⟩,⟨Z1574,(R (R Z5144 u84 84) u117 117),Z1574,Z1574⟩,⟨Z2401,(R Z5630 u96 96),Z2401,Z2401⟩,⟨Z3546,(R Z6784 u16 16),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3800,Z6911,(R u65 Z29 65)⟩,⟨(R Z913 u84 84),Z4666,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 Z1853 108),Z5296,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2681,Z5855,Z2681,Z2681⟩⟩,⟨⟨Z270,Z4032,(R Z7132 u28 28),Z270⟩,⟨Z1107,Z4814,Z1107,Z1107⟩,⟨(R u71 Z2018 71),(R (R Z5399 u90 90) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z6230,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4272 u90 90),(R Z7302 u16 16),(R u65 Z430 65)⟩,⟨Z1369,(R (R Z5074 u84 84) u90 90),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5534,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3382,Z6626,Z3382,Z3382⟩⟩,⟨⟨Z638,(R Z4432 u96 96),(R Z7559 u116 116),Z638⟩,⟨(R u1 Z1666 1),(R Z5176 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z5666,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3596,Z6806,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R Z6949 u28 28),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),(R (R Z4752 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1902,(R Z5325 u90 90),Z1902,Z1902⟩,⟨Z2745,(R Z5990 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4140 u84 84) u96 96),(R Z7194 u16 16),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R Z4836 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2062 120),(R (R Z5439 u96 96) u117 117),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3022 57),(R Z6330 u16 16),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4299 u90 90) u117 117),(R (R Z7413 u16 16) u28 28),(R Z490 u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5097 u84 84),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u108 Z2287 108),Z5567,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3441,Z6720,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z719 7),Z4482,Z7617,(R u7 Z719 7)⟩,⟨Z1724,(R Z5203 u90 90),Z1724,Z1724⟩,⟨(R u57 Z2525 57),(R Z5698 u117 117),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3645,(R Z6829 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3879,Z7041,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z4771 u96 96),Z1023,Z1023⟩,⟨(R Z1948 u46 46),(R (R Z5346 u90 90) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2838,Z6050,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4176 u84 84) u117 117),(R Z7228 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),Z4862,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z5466,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),Z6390,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z531,Z4339,(R (R Z7459 u16 16) u116 116),Z531⟩,⟨Z1484,(R (R Z5119 u84 84) u96 96),Z1484,Z1484⟩,⟨Z2332,(R Z5598 u96 96),Z2332,Z2332⟩,⟨Z3501,(R Z6754 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z791,Z4532,(R Z7741 u28 28),Z791⟩,⟨Z1758,(R Z5239 u96 96),Z1758,Z1758⟩,⟨Z2586,Z5745,Z2586,Z2586⟩,⟨Z3707,Z6857,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,Z6894,(R u1 Z17 1)⟩,⟨Z864,Z4624,Z7822,Z864⟩,⟨Z1822,Z5271,Z1822,Z1822⟩,⟨(R (R Z2660 u116 116) u123 123),Z5821,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z194,Z4012,(R Z7079 u16 16),Z194⟩,⟨Z1088,Z4799,Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R Z5375 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2937 57),Z6142,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z386,Z4248,(R Z7285 u116 116),Z386⟩,⟨(R Z1282 u90 90),(R Z5058 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5516 u96 96),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3341,(R Z6546 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z586,Z4400,Z7521,Z586⟩,⟨(R u127 Z1594 127),(R Z5151 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u107 Z2428 107),(R (R Z5639 u96 96) u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3564,(R Z6788 u16 16),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R Z6933 u16 16),(R u65 Z33 65)⟩,⟨Z917,Z4676,Z917,Z917⟩,⟨(R u108 Z1862 108),(R Z5303 u117 117),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2689 u56 56),Z5954,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z292,Z4042,Z7153,Z292⟩,⟨Z1119,Z4819,Z1119,Z1119⟩,⟨(R u71 Z2023 71),(R Z5406 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z6262,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u14 Z446 14),(R Z4281 u90 90),Z7326,(R u14 Z446 14)⟩,⟨Z1375,(R (R Z5080 u84 84) u90 90),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5543,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3388,Z6650,Z3388,Z3388⟩⟩,⟨⟨(R Z647 u78 78),(R Z4448 u96 96),Z7572,(R Z647 u78 78)⟩,⟨(R u65 Z1692 65),(R (R Z5183 u84 84) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,Z5680,Z2482,Z2482⟩,⟨Z3611,Z6810,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R Z6972 u28 28),(R u65 Z65 65)⟩,⟨Z973,(R Z4756 u84 84),Z973,Z973⟩,⟨(R Z1922 u117 117),(R Z5330 u90 90),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2781 62),Z6006,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4144 u84 84),Z7203,(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),Z4842,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,Z5447,Z2071,Z2071⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6343 u16 16) u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z499,Z4315,(R Z7427 u16 16),Z499⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5103 u84 84),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2306,(R Z5573 u117 117),Z2306,Z2306⟩,⟨Z3447,Z6732,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z725 7),Z4490,(R Z7645 u28 28),(R u7 Z725 7)⟩,⟨Z1735,Z5211,Z1735,Z1735⟩,⟨(R u121 Z2547 121),Z5711,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,Z6838,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3979 u84 84),(R Z7051 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,Z4777,Z1041,Z1041⟩,⟨Z1954,(R Z5352 u90 90),Z1954,Z1954⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6066,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4195,Z7237,(R u7 Z335 7)⟩,⟨Z1199,Z4876,Z1199,Z1199⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5471,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u127 Z3257 127),Z6422,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z546,Z4364,(R Z7469 u16 16),Z546⟩,⟨(R Z1495 u125 125),(R (R Z5125 u84 84) u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2342 u125 125),(R Z5603 u96 96),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3509,(R Z6762 u116 116),Z3509,Z3509⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4540 u117 117),(R Z7749 u28 28),(R (R Z808 u78 78) u96 96)⟩,⟨Z1762,Z5247,Z1762,Z1762⟩,⟨(R Z2608 u116 116),Z5763,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3713,Z6863,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R Z6899 u116 116),(R u65 Z21 65)⟩,⟨Z877,Z4632,(R Z7832 u116 116),Z877⟩,⟨Z1830,Z5285,Z1830,Z1830⟩,⟨(R Z2665 u123 123),Z5830,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4021,(R Z7097 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1097 u30 30),Z4803,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1995 7),(R Z5380 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z6178,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4256 u90 90),(R Z7294 u16 16),(R u1 Z398 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5063 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5522,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3355,(R (R Z6563 u28 28) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u108 Z591 108),(R Z4408 u117 117),(R Z7530 u28 28),(R u108 Z591 108)⟩,⟨(R Z1600 u96 96),(R Z5165 u84 84),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u127 Z2437 127),Z5653,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3570,Z6794,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R Z6937 u16 16),(R u1 Z37 1)⟩,⟨Z938,(R Z4694 u117 117),Z938,Z938⟩,⟨Z1874,(R Z5315 u90 90),Z1874,Z1874⟩,⟨Z2725,(R Z5969 u16 16),Z2725,Z2725⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4126 u84 84) u90 90),(R Z7161 u116 116),(R Z297 u78 78)⟩,⟨Z1125,Z4824,Z1125,Z1125⟩,⟨Z2048,(R Z5418 u96 96),Z2048,Z2048⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6302 u16 16),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z456,(R Z4286 u90 90),(R (R Z7360 u28 28) u116 116),Z456⟩,⟨Z1384,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1384,Z1384⟩,⟨(R u108 Z2279 108),(R Z5547 u117 117),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3425,Z6670,Z3425,Z3425⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4454 u96 96) u117 117),(R Z7588 u28 28),(R u14 Z657 14)⟩,⟨(R u65 Z1700 65),(R Z5194 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2491 108),Z5685,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3616,(R Z6816 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R Z6994 u28 28),(R u65 Z69 65)⟩,⟨Z980,(R Z4761 u84 84),Z980,Z980⟩,⟨Z1927,(R Z5335 u90 90),Z1927,Z1927⟩,⟨(R Z2795 u56 56),Z6026,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4160 u84 84),Z7209,(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z4847,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2075 120),Z5452,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6358,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z518 u43 43),Z4323,(R (R Z7442 u16 16) u116 116),(R Z518 u43 43)⟩,⟨(R Z1469 u30 30),(R Z5108 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2318 u46 46),(R Z5587 u96 96),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3454,Z6740,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z740 71),(R Z4498 u117 117),(R Z7676 u116 116),(R u71 Z740 71)⟩,⟨Z1746,Z5220,Z1746,Z1746⟩,⟨Z2572,Z5725,Z2572,Z2572⟩,⟨Z3672,(R Z6842 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z162,(R Z3988 u90 90),Z7062,Z162⟩,⟨Z1051,(R Z4784 u90 90),Z1051,Z1051⟩,⟨Z1965,(R Z5357 u90 90),Z1965,Z1965⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6082,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4208,(R Z7252 u28 28),(R u7 Z341 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z4881,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2145,Z5486,Z2145,Z2145⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z6454 u28 28),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4374,Z7490,(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R Z1499 u125 125),(R Z5131 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),(R Z5611 u96 96),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3521,(R Z6769 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z814 1),Z4560,(R (R Z7757 u28 28) u116 116),(R u1 Z814 1)⟩,⟨(R Z1787 u43 43),Z5252,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2613,Z5769,Z2613,Z2613⟩,⟨Z3737,(R Z6876 u116 116),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3753,Z6887,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z4575 u117 117),(R Z7801 u116 116),(R u65 Z845 65)⟩,⟨(R u107 Z1799 107),Z5261,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2634,Z5777,Z2634,Z2634⟩⟩,⟨⟨Z178,(R Z4000 u96 96),(R Z7071 u16 16),Z178⟩,⟨(R Z1074 u117 117),(R Z4789 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1974,(R Z5365 u90 90),Z1974,Z1974⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z6110 u16 16),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4231,Z7273,(R u71 Z364 71)⟩,⟨(R u57 Z1245 57),Z4889,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2164 108),Z5501,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3322,(R Z6494 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z578,Z4383,Z7506,Z578⟩,⟨Z1555,(R Z5138 u84 84),Z1555,Z1555⟩,⟨(R u126 Z2388 126),(R Z5626 u96 96),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3533,(R Z6781 u16 16),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3787,Z6906,(R u65 Z26 65)⟩,⟨Z909,Z4650,Z909,Z909⟩,⟨(R u108 Z1846 108),Z5292,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2675,Z5845,Z2675,Z2675⟩⟩,⟨⟨Z247,Z4027,(R Z7126 u116 116),Z247⟩,⟨Z1103,(R Z4809 u117 117),Z1103,Z1103⟩,⟨(R u71 Z2012 71),(R Z5395 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z6214,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4267 u90 90),(R Z7299 u16 16),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R (R Z5069 u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z5528 u117 117),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3375,Z6610,Z3375,Z3375⟩⟩,⟨⟨(R u14 Z603 14),(R Z4424 u96 96),Z7547,(R u14 Z603 14)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5172 u84 84),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z5661,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3591,Z6801,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,(R (R Z6944 u16 16) u116 116),(R u1 Z42 1)⟩,⟨Z961,(R Z4715 u117 117),Z961,Z961⟩,⟨Z1897,(R Z5321 u90 90),Z1897,Z1897⟩,⟨Z2741,Z5978,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z308 7),(R Z4136 u84 84),(R Z7190 u16 16),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),(R Z4831 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,(R Z5432 u96 96),Z2058,Z2058⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6318 u16 16),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4295 u90 90),(R Z7404 u16 16),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1393 u123 123),(R Z5092 u84 84),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u108 Z2284 108),(R Z5562 u117 117),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3434,Z6717,Z3434,Z3434⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),Z4474,(R Z7594 u28 28),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨Z1712,(R Z5200 u90 90),Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z5693,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,Z6821,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3876,Z7021,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z992 u28 28),(R Z4768 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1940,(R (R Z5342 u90 90) u96 96),Z1940,Z1940⟩,⟨(R u126 Z2816 126),(R Z6042 u16 16),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4169 u84 84),Z7222,(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),Z4857,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2100 57),(R Z5460 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3204 126),Z6374,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z525,Z4330,(R (R (R Z7451 u16 16) u28 28) u116 116),Z525⟩,⟨Z1475,(R (R Z5115 u84 84) u96 96),Z1475,Z1475⟩,⟨Z2326,(R Z5593 u96 96),Z2326,Z2326⟩,⟨Z3491,(R Z6746 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z749 71),Z4524,(R Z7732 u116 116),(R u71 Z749 71)⟩,⟨Z1755,Z5233,Z1755,Z1755⟩,⟨Z2582,(R Z5739 u117 117),Z2582,Z2582⟩,⟨Z3690,Z6850,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,(R Z6891 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z4583,(R Z7815 u116 116),(R u65 Z853 65)⟩,⟨Z1818,Z5266,Z1818,Z1818⟩,⟨Z2652,Z5817,Z2652,Z2652⟩⟩,⟨⟨(R Z191 u84 84),Z4008,(R Z7075 u16 16),(R Z191 u84 84)⟩,⟨Z1079,(R Z4794 u90 90),Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z6130 u28 28),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4239 u117 117),Z7280,(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),Z4896,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2177 108),(R Z5513 u96 96),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3328,(R Z6534 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u108 Z582 108),Z4395,Z7515,(R u108 Z582 108)⟩,⟨(R Z1579 u63 63),(R Z5146 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2403,(R (R Z5634 u96 96) u117 117),Z2403,Z2403⟩,⟨Z3547,(R Z6785 u16 16),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,Z6912,(R u65 Z30 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4668,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u108 Z1855 108),Z5298,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2682,(R Z5858 u117 117),Z2682,Z2682⟩⟩,⟨⟨Z285,(R Z4034 u117 117),(R (R Z7135 u28 28) u116 116),Z285⟩,⟨Z1108,Z4815,Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z5401 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),(R Z6234 u16 16),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4274 u90 90),(R (R Z7305 u16 16) u116 116),(R u65 Z431 65)⟩,⟨Z1370,(R (R (R Z5075 u84 84) u90 90) u96 96),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5535,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3384,Z6630,Z3384,Z3384⟩⟩,⟨⟨Z641,(R Z4439 u96 96),Z7560,Z641⟩,⟨(R u1 Z1672 1),(R Z5178 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z5667,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3608,Z6807,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,Z6953,(R u65 Z62 65)⟩,⟨(R Z968 u84 84),(R Z4753 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1919,(R (R Z5327 u90 90) u96 96),Z1919,Z1919⟩,⟨Z2772,Z5998,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z315 7),(R Z4141 u84 84),(R Z7195 u16 16),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z4838,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2064 120),(R Z5441 u96 96),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3033 57),(R Z6338 u16 16),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4300 u90 90) u117 117),(R Z7416 u16 16),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5098 u84 84) u117 117),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u108 Z2288 108),(R Z5568 u117 117),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3443,(R Z6721 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),Z4484,Z7626,(R u7 Z720 7)⟩,⟨Z1726,(R (R Z5204 u90 90) u117 117),Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z5700,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,Z6830,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,Z7042,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1030,Z4772,Z1030,Z1030⟩,⟨(R Z1949 u46 46),(R (R Z5347 u90 90) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2848 u56 56),Z6054,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4182 u84 84),Z7231,(R u71 Z332 71)⟩,⟨Z1182,Z4863,Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z5467,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3208 126),(R Z6394 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4342,(R Z7461 u16 16),(R u107 Z535 107)⟩,⟨Z1485,(R (R Z5121 u84 84) u96 96),Z1485,Z1485⟩,⟨Z2334,(R Z5600 u96 96),Z2334,Z2334⟩,⟨Z3503,Z6755,Z3503,Z3503⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4535,(R Z7742 u28 28),(R (R Z805 u78 78) u96 96)⟩,⟨Z1759,(R Z5241 u96 96),Z1759,Z1759⟩,⟨Z2593,(R Z5748 u117 117),Z2593,Z2593⟩,⟨Z3708,Z6858,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,Z6895,(R u1 Z18 1)⟩,⟨Z866,Z4628,(R Z7825 u116 116),Z866⟩,⟨Z1824,Z5272,Z1824,Z1824⟩,⟨(R (R Z2661 u116 116) u123 123),Z5823,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4017,(R (R Z7080 u16 16) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1089,(R Z4800 u96 96),Z1089,Z1089⟩,⟨(R u7 Z1990 7),(R Z5376 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2938 57),Z6146,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z387,(R Z4253 u90 90),Z7286,Z387⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5059 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R (R Z5517 u96 96) u117 117),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3351,(R Z6550 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u108 Z588 108),Z4403,(R Z7524 u28 28),(R u108 Z588 108)⟩,⟨(R u127 Z1595 127),(R Z5152 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2430 127),(R Z5641 u96 96),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3566,(R (R Z6791 u16 16) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3808,(R Z6934 u16 16),(R u65 Z34 65)⟩,⟨Z921,(R Z4679 u117 117),Z921,Z921⟩,⟨(R Z1867 u116 116),Z5305,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2692 u56 56),Z5958,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R Z294 u78 78),Z4044,Z7155,(R Z294 u78 78)⟩,⟨Z1121,Z4820,Z1121,Z1121⟩,⟨Z2030,(R (R Z5408 u90 90) u117 117),Z2030,Z2030⟩,⟨(R u121 Z2963 121),Z6266,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4282 u90 90),(R Z7341 u116 116),(R u14 Z447 14)⟩,⟨Z1378,(R (R Z5081 u84 84) u90 90),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5544,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3390,Z6654,Z3390,Z3390⟩⟩,⟨⟨(R Z649 u78 78),(R Z4450 u96 96),(R Z7576 u116 116),(R Z649 u78 78)⟩,⟨(R u65 Z1694 65),(R Z5185 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2485 108),Z5681,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3613,Z6811,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R Z6980 u116 116),(R u65 Z66 65)⟩,⟨Z974,(R Z4757 u84 84),Z974,Z974⟩,⟨(R Z1923 u117 117),(R Z5332 u90 90),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2789 62),Z6010,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4148 u84 84),Z7204,(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),Z4843,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2072 120),Z5448,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6346 u16 16),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z514,(R Z4318 u96 96),(R Z7428 u16 16),Z514⟩,⟨Z1447,(R Z5104 u84 84),Z1447,Z1447⟩,⟨Z2310,Z5575,Z2310,Z2310⟩,⟨Z3449,(R Z6733 u16 16),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z733 71),Z4491,(R (R Z7650 u28 28) u116 116),(R u71 Z733 71)⟩,⟨Z1741,Z5212,Z1741,Z1741⟩,⟨(R u121 Z2548 121),Z5712,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,(R Z6839 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R Z3980 u84 84),(R Z7053 u16 16),Z141⟩,⟨Z1044,Z4778,Z1044,Z1044⟩,⟨Z1957,(R Z5353 u90 90),Z1957,Z1957⟩,⟨(R u120 Z2857 120),Z6070,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4200,Z7241,(R u7 Z337 7)⟩,⟨(R Z1205 u56 56),Z4877,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2126 121),Z5481,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z6442 u116 116),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z548,(R Z4370 u96 96),(R (R Z7472 u16 16) u116 116),Z548⟩,⟨(R Z1496 u125 125),(R Z5127 u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2344 u125 125),(R Z5606 u96 96),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3515,(R Z6764 u16 16),Z3515,Z3515⟩⟩,⟨⟨(R Z809 u96 96),Z4547,(R (R Z7752 u28 28) u116 116),(R Z809 u96 96)⟩,⟨Z1763,Z5248,Z1763,Z1763⟩,⟨(R Z2610 u116 116),(R Z5764 u117 117),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3715,Z6864,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,Z6900,(R u65 Z22 65)⟩,⟨Z879,(R Z4635 u117 117),Z7834,Z879⟩,⟨Z1831,Z5286,Z1831,Z1831⟩,⟨Z2668,(R Z5833 u117 117),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4022,Z7100,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1098 u30 30),Z4805,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1996 7),(R Z5390 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2942 57),(R Z6194 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4260 u90 90),(R Z7295 u16 16),(R u65 Z415 65)⟩,⟨Z1341,(R Z5065 u84 84),Z1341,Z1341⟩,⟨(R u107 Z2226 107),Z5524,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3357,Z6570,Z3357,Z3357⟩⟩,⟨⟨(R u108 Z592 108),Z4415,Z7539,(R u108 Z592 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5166 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z5655,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3572,Z6795,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R Z6938 u16 16),(R u1 Z38 1)⟩,⟨Z940,(R Z4695 u117 117),Z940,Z940⟩,⟨Z1879,(R Z5316 u90 90),Z1879,Z1879⟩,⟨Z2726,(R Z5970 u16 16),Z2726,Z2726⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4127 u84 84) u90 90),(R Z7165 u116 116),(R Z298 u78 78)⟩,⟨Z1126,(R Z4826 u96 96),Z1126,Z1126⟩,⟨Z2052,Z5424,Z2052,Z2052⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6306 u16 16),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u14 Z457 14),(R Z4288 u90 90),(R Z7375 u116 116),(R u14 Z457 14)⟩,⟨(R Z1389 u123 123),(R (R Z5086 u84 84) u90 90),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u108 Z2280 108),Z5549,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3427,(R Z6682 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R Z4462 u96 96),(R Z7589 u28 28),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R u65 Z1701 65),(R (R Z5195 u90 90) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 Z2493 108),Z5687,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3618,Z6817,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R Z6995 u28 28),(R u65 Z70 65)⟩,⟨Z982,(R Z4762 u84 84),Z982,Z982⟩,⟨Z1928,(R (R Z5336 u90 90) u117 117),Z1928,Z1928⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6029,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4162 u84 84),Z7210,(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),Z4849,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2076 120),Z5454,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6362 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),Z4324,(R (R Z7445 u16 16) u28 28),(R Z519 u43 43)⟩,⟨(R Z1470 u30 30),(R Z5109 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2319 u46 46),(R Z5588 u96 96),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3455,Z6741,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z742 71),(R Z4499 u117 117),(R Z7690 u28 28),(R u71 Z742 71)⟩,⟨Z1749,(R Z5222 u96 96),Z1749,Z1749⟩,⟨Z2573,(R Z5728 u117 117),Z2573,Z2573⟩,⟨Z3674,(R Z6843 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z163,Z3995,Z7063,Z163⟩,⟨Z1054,(R Z4785 u90 90),Z1054,Z1054⟩,⟨Z1968,(R Z5358 u90 90),Z1968,Z1968⟩,⟨(R u127 Z2868 127),Z6090,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4211,(R (R Z7255 u28 28) u116 116),(R u7 Z344 7)⟩,⟨Z1235,Z4883,Z1235,Z1235⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5490 u117 117),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3317,Z6462,Z3317,Z3317⟩⟩,⟨⟨Z574,Z4376,(R Z7491 u28 28),Z574⟩,⟨(R u126 Z1535 126),(R Z5132 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2377 126),(R Z5612 u96 96),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3524,Z6770,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),Z4562,(R (R Z7761 u28 28) u116 116),(R u1 Z817 1)⟩,⟨Z1788,Z5253,Z1788,Z1788⟩,⟨Z2619,(R Z5770 u117 117),Z2619,Z2619⟩,⟨Z3738,(R Z6883 u116 116),Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39991 ok39991)
