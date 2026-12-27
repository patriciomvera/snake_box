import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s35321 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12214951990) (lf 155653) (lf 155653)) (node (lf 10994736874783047434250) (lf 139649520484392) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1761367) (lf 1080983770222166106) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 134703329247300) (lf 17114783959) (lf 17114783959))) (node (node (lf 79791760605869320014209030) (lf 123155772080152) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 169328146415636) (lf 1144040757645852712) (lf 169328146415636) (lf 169328146415636)) (node (lf 122610245001371) (lf 8265105231896812109908) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 7969741112153366380552) (lf 3211543) (lf 3211543))) (node (node (lf 117108525670547) (lf 1008922871206674456) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235342531) (lf 123157516910646) (lf 15235342531) (lf 15235342531)) (node (lf 195719848542276) (lf 1103464381204840456) (lf 195719848542276) (lf 195719848542276)) (node (lf 3375445) (lf 8191102047635353419796) (lf 3375445) (lf 3375445))) (node (node (lf 14966579355) (lf 100066027978806) (lf 14966579355) (lf 14966579355)) (node (lf 182524098199564) (lf 119860458373196) (lf 182524098199564) (lf 182524098199564)) (node (lf 140203907735783) (lf 1130514567211335702) (lf 140203907735783) (lf 140203907735783)) (node (lf 3219847) (lf 828755801064947750) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335431) (lf 15033524320) (lf 1335431) (lf 1335431)) (node (lf 1062946280693907620) (lf 15435874344) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 118211661586583) (lf 1008922871206674504) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056429) (lf 1103490773510832196) (lf 2056429) (lf 2056429))) (node (node (lf 1206973497100812292) (lf 117659287601176) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 100617327796375) (lf 14362706006) (lf 100617327796375) (lf 100617327796375)) (node (lf 8265136760400524181660) (lf 8486529211176512684116) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3309863) (lf 7969876220142187741192) (lf 3309863) (lf 3309863))) (node (node (lf 84023517546408279848181766) (lf 1026940568519524376) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 125908377182341) (lf 8412634131997808754742) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012121219142) (lf 1130512367248523272) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3211615) (lf 6125057705276382412822) (lf 3211615) (lf 3211615))) (node (node (lf 2886000675) (lf 17046929534) (lf 2886000675) (lf 2886000675)) (node (lf 8707854107422429315212) (lf 126458199326806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194289) (lf 1130525562596212762) (lf 16175194289) (lf 16175194289)) (node (lf 1138712) (lf 972878685991010346) (lf 1138712) (lf 1138712)))) (node (node (node (lf 4630618117) (lf 123154362794056) (lf 4630618117) (lf 4630618117)) (node (lf 11879702695) (lf 139646433034280) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882121) (lf 1144034160575987784) (lf 66526426882121) (lf 66526426882121)) (node (lf 1148555359906676926) (lf 1130525566756962392) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 647179) (lf 1572888) (lf 647179) (lf 647179)) (node (lf 69823216672799) (lf 12886311018) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202699612319) (lf 9371954913417183887446) (lf 140202699612319) (lf 140202699612319)) (node (lf 3473717) (lf 7453151215494289850380) (lf 3473717) (lf 3473717))) (node (node (lf 10404368998033136959498) (lf 100066027552808) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 127008023044291) (lf 8855419040162426601526) (lf 127008023044291) (lf 127008023044291)) (node (lf 16711999717) (lf 1130514566540247052) (lf 16711999717) (lf 16711999717)) (node (lf 3408231) (lf 882806692101259286) (lf 3408231) (lf 3408231))) (node (node (lf 125905692565637) (lf 1035940074951065676) (lf 125905692565637) (lf 125905692565637)) (node (lf 5704933395) (lf 136354475212896) (lf 5704933395) (lf 5704933395)) (node (lf 2007251) (lf 138001058676774) (lf 2007251) (lf 2007251)) (node (lf 119857237147659) (lf 1071964475802632260) (lf 119857237147659) (lf 119857237147659)))) (node (node (node (lf 319495) (lf 1144034160575987719) (lf 319495) (lf 319495)) (node (lf 132503030849709) (lf 1026938369496236072) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709622509781) (lf 8265096220299510841420) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293449) (lf 6124994647185017716744) (lf 3293449) (lf 3293449))) (node (node (lf 1812127763) (lf 139650862661656) (lf 1812127763) (lf 1812127763)) (node (lf 1144019320927797406) (lf 1035947772606201946) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1843423) (lf 9371981937213971415130) (lf 1843423) (lf 1843423)) (node (lf 3211591) (lf 6124994653782087483412) (lf 3211591) (lf 3211591))) (node (node (lf 14832345229) (lf 112161730035788) (lf 14832345229) (lf 14832345229)) (node (lf 58829040083011) (lf 16107700336) (lf 58829040083011) (lf 58829040083011)) (node (lf 16175177901) (lf 1130514567077117972) (lf 16175177901) (lf 16175177901)) (node (lf 3482023) (lf 828753601907441700) (lf 3482023) (lf 3482023))) (node (node (lf 127005875298467) (lf 1035951070067343456) (lf 127005875298467) (lf 127005875298467)) (node (lf 1531272257522515988) (lf 116561118134344) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023543) (lf 1103500667370799146) (lf 2023543) (lf 2023543)) (lf 136348502523944)))) (node (node (node (node (lf 286731) (lf 1572875) (lf 286731) (lf 286731)) (node (lf 95669055742090) (lf 981884780365135912) (lf 95669055742090) (lf 95669055742090)) (node (lf 52232641470487) (lf 125357211336804) (lf 52232641470487) (lf 52232641470487)) (node (lf 16577650871) (lf 138002266783818) (lf 16577650871) (lf 16577650871))) (node (node (lf 9195012228) (lf 131951865233432) (lf 9195012228) (lf 9195012228)) (node (lf 65425170161703) (lf 12215222326) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224362949183415074970) (lf 8855401042256591503444) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326231) (lf 828759097586614280) (lf 3326231) (lf 3326231))) (node (node (lf 116558702747794) (lf 1080980466318344216) (lf 116558702747794) (lf 116558702747794)) (node (lf 46734412161093) (lf 131953610063926) (lf 46734412161093) (lf 46734412161093)) (node (lf 195719848296484) (lf 1130493675550572552) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490133) (lf 7969786154746709934100) (lf 3490133) (lf 3490133))) (node (node (lf 12953313437) (lf 1573020) (lf 12953313437) (lf 12953313437)) (node (lf 15906480331) (lf 139651667968076) (lf 15906480331) (lf 15906480331)) (node (lf 139654084813030) (lf 1130525562327777302) (lf 139654084813030) (lf 139654084813030)) (node (lf 3408255) (lf 7969786164642314584102) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597579) (lf 15436177510) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 17046683688) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 1117009263874179144) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1941725) (lf 1130525565414785092) (lf 1941725) (lf 1941725))) (node (node (lf 112710479093893) (lf 136350985551896) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925142) (lf 15436447846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701911) (lf 9372026969911710318676) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522857) (lf 8191327221019652587528) (lf 3522857) (lf 3522857))) (node (node (lf 819742003734659206) (lf 1035951066443415576) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1026937276495052932) (lf 8486457137089800208438) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504007367) (lf 1103503963624030216) (lf 15504007367) (lf 15504007367)) (node (lf 3375457) (lf 8191093041535610290198) (lf 3375457) (lf 3375457))) (node (node (lf 15235063971) (lf 112160655638600) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 139652339056726) (lf 6375989319) (lf 6375989319)) (node (lf 16175177905) (lf 1103478676735262756) (lf 16175177905) (lf 16175177905)) (node (lf 116557292929048) (lf 972878686393663536) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 10000343173) (lf 1026932871938015243) (lf 10000343173) (lf 10000343173)) (node (lf 12819226795) (lf 1080976068271767592) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 1117015860944044104) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 5460866824533992112136) (lf 3252619) (lf 3252619))) (node (node (lf 1302667) (lf 14362001432) (lf 1302667) (lf 1302667)) (node (lf 11732696719070564040734) (lf 136350985551944) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1144037465621479582) (lf 1035945569153761366) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3408183) (lf 828744804203675660) (lf 3408183) (lf 3408183))) (node (node (lf 120407060603027) (lf 112160655638568) (lf 120407060603027) (lf 120407060603027)) (node (lf 126458200121478) (lf 9371954895824997842998) (lf 126458200121478) (lf 126458200121478)) (node (lf 136355549855972) (lf 1130534357749841932) (lf 136355549855972) (lf 136355549855972)) (node (lf 3391851) (lf 999900282413105174) (lf 3391851) (lf 3391851))) (node (node (lf 1026915284114751620) (lf 1026937273742819412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916739) (lf 131956697071716) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 1130512369261789222) (lf 2023635) (lf 2023635)) (node (lf 1138728) (lf 972888582535184458) (lf 1138728) (lf 1138728)))) (node (node (node (lf 1368199) (lf 1144037459715145824) (lf 1368199) (lf 1368199)) (node (lf 131953275027628) (lf 1080983764853276712) (lf 131953275027628) (lf 131953275027628)) (node (lf 1117015867454570708) (lf 9371900864724097204300) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244301) (lf 7305586267904576503816) (lf 3244301) (lf 3244301))) (node (node (lf 12013707411) (lf 123151745351704) (lf 12013707411) (lf 12013707411)) (node (lf 12953526449) (lf 1035951071141085280) (lf 12953526449) (lf 12953526449)) (node (lf 1843417) (lf 9372063002007264231514) (lf 1843417) (lf 1843417)) (node (lf 3342663) (lf 7231817312605183361044) (lf 3342663) (lf 3342663))) (node (node (lf 2080595991) (lf 123156846313568) (lf 2080595991) (lf 2080595991)) (node (lf 99739700883462732043010058) (lf 14227767368) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 1130488178931875862) (lf 1957999) (lf 1957999)) (node (lf 3391859) (lf 828759099465662500) (lf 3391859) (lf 3391859))) (node (node (lf 1035927981061849222) (lf 136349911810154) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311307530389) (lf 12885770312) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147447) (lf 138001058758704) (lf 8121147447) (lf 8121147447)) (lf 11543830600)))) (node (node (node (node (lf 548899) (lf 13691347020) (lf 548899) (lf 548899)) (node (lf 97318390292621) (lf 1144014369366392872) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215052822) (lf 1144040762075234406) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 206716307161176) (lf 138004682702958) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 221195) (lf 12885229592) (lf 221195) (lf 221195)) (node (lf 101717107957927) (lf 1008906383632629814) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853197) (lf 981901274113589332) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 891813890416492552) (lf 3244315) (lf 3244315))) (node (node (lf 1237015) (lf 1008923970718318616) (lf 1237015) (lf 1237015)) (node (lf 97926090784102505085681668) (lf 1144019870683217974) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 1103478674856214536) (lf 15906676933) (lf 15906676933)) (node (lf 3490135) (lf 1071957876316946452) (lf 3490135) (lf 3490135))) (node (node (lf 12886196380) (lf 14362574934) (lf 12886196380) (lf 12886196380)) (node (lf 130305886871693) (lf 126458065109076) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654017630382) (lf 1130496975293464602) (lf 139654017630382) (lf 139654017630382)) (node (lf 1138695) (lf 909828290939273254) (lf 1138695) (lf 1138695)))) (node (node (node (lf 7158066364012550996100) (lf 16107266160) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449485359) (lf 119859653066792) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 1026938369496236104) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640414) (lf 1103503967784779846) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 918820095354028164) (lf 954863182198259736) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 136902151184567) (lf 17047060606) (lf 136902151184567) (lf 136902151184567)) (node (lf 105785658228184424664121374) (lf 981902373625217110) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260715) (lf 6051198665889813790732) (lf 3260715) (lf 3260715))) (node (node (lf 7896026205551422750854) (lf 1035953265466703896) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 56630151028807) (lf 8043744286519220420662) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911015) (lf 1130484879725854732) (lf 16040911015) (lf 16040911015)) (node (lf 3514795) (lf 7969741119849947774998) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 125354795368520) (lf 12013887651) (lf 12013887651)) (node (lf 16107962572) (lf 14630600794) (lf 16107962572) (lf 16107962572)) (node (lf 974899) (lf 1130514568150859812) (lf 974899) (lf 974899)) (node (lf 123154631229464) (lf 8191246178216592326704) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 11074117765) (lf 1117009264881107028) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 1008922871206674472) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865689) (lf 1080990361923141704) (lf 66526426865689) (lf 66526426865689)) (node (lf 3449251) (lf 6124985639985762959368) (lf 3449251) (lf 3449251))) (node (node (lf 1433759) (lf 15435874328) (lf 1433759) (lf 1433759)) (node (lf 140200686117039) (lf 1026937274816561236) (lf 140200686117039) (lf 140200686117039)) (node (lf 193520556818520) (lf 8412724223781565628506) (lf 193520556818520) (lf 193520556818520)) (node (lf 3277119) (lf 7969732107153134878732) (lf 3277119) (lf 3277119))) (node (node (lf 981870491076804746) (lf 123155772080168) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 48933166964745) (lf 13691781196) (lf 48933166964745) (lf 48933166964745)) (node (lf 16644964580) (lf 1130493676355878932) (lf 16644964580) (lf 16644964580)) (node (lf 3162479) (lf 7969876227838769135638) (lf 3162479) (lf 3162479))) (node (node (lf 56627600613411) (lf 1117009266290393172) (lf 56627600613411) (lf 56627600613411)) (node (lf 14430134419) (lf 131956831289446) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 1130525563401519142) (lf 2056371) (lf 2056371)) (node (lf 116557292929064) (lf 7969876249829001691198) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 22541666230281) (lf 10469310488) (lf 22541666230281) (lf 22541666230281)) (node (lf 1466419) (lf 1035951066443415592) (lf 1466419) (lf 1466419)) (node (lf 136354476007636) (lf 8486484170782192386124) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211535) (lf 7305604282303086018568) (lf 3211535) (lf 3211535))) (node (node (lf 14161207443) (lf 131948912115736) (lf 14161207443) (lf 14161207443)) (node (lf 5033730115) (lf 136350985551978) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 9371981940512506298464) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 7305649324896429572116) (lf 3162443) (lf 3162443))) (node (node (lf 6375596055) (lf 100066027700278) (lf 6375596055) (lf 6375596055)) (node (lf 981896882577490058) (lf 15301640264) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438324327) (lf 1130500273559961622) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375481) (lf 882806693040783396) (lf 3375481) (lf 3375481))) (node (node (lf 22542605918217) (lf 12886310952) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510599237781) (lf 1008922877649223764) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798679) (lf 1103490772168654896) (lf 7986798679) (lf 7986798679)) (lf 125355869397092)))) (node (node (node (node (lf 1204357) (lf 14362435670) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 14227767336) (lf 130304007577765) (lf 130304007577765)) (node (lf 122610110881943) (lf 1144046259633373296) (lf 122610110881943) (lf 122610110881943)) (node (lf 16711884985) (lf 1103500668712976446) (lf 16711884985) (lf 16711884985))) (node (node (lf 1269899) (lf 1409048) (lf 1269899) (lf 1269899)) (node (lf 101717107859607) (lf 1573036) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 1008922871877861460) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 1071957875511640072) (lf 3162407) (lf 3162407))) (node (node (lf 47832447000599) (lf 1080981565829988376) (lf 47832447000599) (lf 47832447000599)) (node (lf 125908377182403) (lf 1008906378532159542) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 1130507969201946632) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391835) (lf 8781532965983954173972) (lf 3391835) (lf 3391835))) (node (node (lf 15033958556) (lf 15436316774) (lf 15033958556) (lf 15033958556)) (node (lf 14832738445) (lf 139652204838996) (lf 14832738445) (lf 14832738445)) (node (lf 24696987696) (lf 1130511268944838682) (lf 24696987696) (lf 24696987696)) (node (lf 10470121496) (lf 7305793449980110340134) (lf 10470121496) (lf 10470121496)))) (node (node (node (lf 2483101701) (lf 17046790270) (lf 2483101701) (lf 2483101701)) (node (lf 4228243495) (lf 116553870278696) (lf 4228243495) (lf 4228243495)) (node (lf 48934106603545) (lf 1144031961552699464) (lf 48934106603545) (lf 48934106603545)) (node (lf 140203773386943) (lf 1130522267282505802) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 253969) (lf 1035927976698888216) (lf 253969) (lf 253969)) (node (lf 16644513974) (lf 119859653738586) (lf 16644513974) (lf 16644513974)) (node (lf 140202833862875) (lf 8486511197877514797142) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211569) (lf 828743704692031500) (lf 3211569) (lf 3211569))) (node (node (lf 48929945329673) (lf 131948912394264) (lf 48929945329673) (lf 48929945329673)) (node (lf 98531217785703672605851654) (lf 9150548930943806783542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 1130496974353940492) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457381) (lf 828759098526138390) (lf 3457381) (lf 3457381))) (node (node (lf 2751766563) (lf 136349911810120) (lf 2751766563) (lf 2751766563)) (node (lf 1966304) (lf 125359358771296) (lf 1966304) (lf 1966304)) (node (lf 1666396739890462770) (lf 1130496976098770982) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1278091) (lf 891820490707484740) (lf 1278091) (lf 1278091)))) (node (node (node (lf 13221798021) (lf 1035945568885194763) (lf 13221798021) (lf 13221798021)) (node (lf 11216124826914795094032) (lf 1117009263874179112) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426767385) (lf 139646433312840) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178761) (lf 7305577260705321746440) (lf 3178761) (lf 3178761))) (node (node (lf 3288473609) (lf 17046683672) (lf 3288473609) (lf 3288473609)) (node (lf 864796144030826654) (lf 1026938374328189014) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321437) (lf 9150593986731289870426) (lf 15101321437) (lf 15101321437)) (node (lf 3178821) (lf 7453376395475658784780) (lf 3178821) (lf 3178821))) (node (node (lf 14832345243) (lf 139648446742568) (lf 14832345243) (lf 14832345243)) (node (lf 1477229061188665352) (lf 15033958496) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1630363545428901930) (lf 1130507970007253012) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3375473) (lf 7969732114849716273178) (lf 3375473) (lf 3375473))) (node (node (lf 88859811084653856798556166) (lf 1026938373254447190) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1744981) (lf 16643981418) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 1130507971483648042) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 123154362794024) (lf 8191327254005001420868) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 79790579942186610048679940) (lf 10469572632) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100067571941522) (lf 1080989262411497512) (lf 100067571941522) (lf 100067571941522)) (node (lf 1558295504352788506) (lf 8412724216084984234060) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326223) (lf 7969732104954111623176) (lf 3326223) (lf 3326223))) (node (node (lf 1220629) (lf 1026932871938015256) (lf 1220629) (lf 1220629)) (node (lf 14161584323) (lf 12886392886) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 1117018059967381604) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 828753600833699860) (lf 3342667) (lf 3342667))) (node (node (lf 1564831) (lf 981884784794615862) (lf 1564831) (lf 1564831)) (node (lf 119860392116362) (lf 16643981384) (lf 119860392116362) (lf 119860392116362)) (node (lf 69826438291535) (lf 1103489670912180246) (lf 69826438291535) (lf 69826438291535)) (node (lf 3473785) (lf 999900283352629284) (lf 3473785) (lf 3473785))) (node (node (lf 1333088032240467976) (lf 123156845821992) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 9003002018649834406036) (lf 1008923977160851542) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130791) (lf 1130522265537675312) (lf 16712130791) (lf 16712130791)) (lf 136350985674872))))) (node (node (node (node (node (lf 286725) (lf 105565330522123) (lf 286725) (lf 286725)) (node (lf 1342130966160039946) (lf 12214255656) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 52232775721031) (lf 1117012567241195610) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783927) (lf 138001864130628) (lf 17114783927) (lf 17114783927))) (node (node (lf 9195012228) (lf 125354795368472) (lf 9195012228) (lf 9195012228)) (node (lf 1499191) (lf 131948912394280) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 8412679184486756958292) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227927) (lf 8191102041038283653128) (lf 3227927) (lf 3227927))) (node (node (lf 117108525670533) (lf 1026937269984591896) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161633475) (lf 125356540198966) (lf 14161633475) (lf 14161633475)) (node (lf 195719848542244) (lf 1130485978969063432) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391829) (lf 7969759133148945661972) (lf 3391829) (lf 3391829))) (node (node (lf 12819095703) (lf 1080963976596946998) (lf 12819095703) (lf 12819095703)) (node (lf 182524098150412) (lf 123158993305676) (lf 182524098150412) (lf 182524098150412)) (node (lf 132507192058031) (lf 1103500666028621846) (lf 132507192058031) (lf 132507192058031)) (node (lf 3416479) (lf 7969759143044550311974) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 15301640203) (lf 1597575) (lf 1597575)) (node (lf 1062946280693907596) (lf 868392) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122609976533143) (lf 1035944469373550664) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056413) (lf 1103500669115629636) (lf 2056413) (lf 2056413))) (node (node (lf 9887797105876965343236) (lf 119858310889496) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135802505322647) (lf 14631141466) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826911) (lf 9150611997831264501844) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 8191237149027105013768) (lf 3326247) (lf 3326247))) (node (node (lf 84023517546408279781031942) (lf 1080983764853276696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1026937276964839618) (lf 7896161326730020814902) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13208400242012121219110) (lf 1130514566271811592) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244383) (lf 6493992586751244533782) (lf 3244383) (lf 3244383))) (node (node (lf 11208532131) (lf 125357211746404) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 14362165334) (lf 5302214727) (lf 5302214727)) (node (lf 16175194289) (lf 1130534358689366042) (lf 16175194289) (lf 16175194289)) (node (lf 12886007832) (lf 882806693846089776) (lf 12886007832) (lf 12886007832)))) (node (node (node (lf 4630683653) (lf 123154631229512) (lf 4630683653) (lf 4630683653)) (node (lf 12819243183) (lf 954875276826345512) (lf 12819243183) (lf 12819243183)) (node (lf 48934106505241) (lf 1026943867054456904) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 1103512765085892696) (lf 3187075) (lf 3187075))) (node (node (lf 385055) (lf 589848) (lf 385055) (lf 385055)) (node (lf 1432179319744348190) (lf 136352328155256) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 140202699579551) (lf 8486529212276024311894) (lf 140202699579551) (lf 140202699579551)) (node (lf 3506485) (lf 7969660049559096819724) (lf 3506485) (lf 3506485))) (node (node (lf 1270064574955216906) (lf 1277992) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 117661100425350) (lf 9371927874227233570870) (lf 117661100425350) (lf 117661100425350)) (node (lf 16712081639) (lf 1103500665357533196) (lf 16712081639) (lf 16712081639)) (node (lf 3424615) (lf 891813891356016662) (lf 3424615) (lf 3424615))) (node (node (lf 94569074278532) (lf 112160655884364) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107619411) (lf 139653010145376) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 1130507971215212582) (lf 2007219) (lf 2007219)) (node (lf 11543052299) (lf 972886383511928902) (lf 11543052299) (lf 11543052299)))) (node (node (node (lf 581639) (lf 1026943869403299936) (lf 581639) (lf 581639)) (node (lf 132504104607919) (lf 1035945568885194792) (lf 132504104607919) (lf 132504104607919)) (node (lf 136903762043093) (lf 8486457149184428113996) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326217) (lf 6493929528659879837704) (lf 3326217) (lf 3326217))) (node (node (lf 5570224147) (lf 112155286896664) (lf 5570224147) (lf 5570224147)) (node (lf 106115691389105) (lf 119858311020634) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305049) (lf 1080983764853407834) (lf 15101305049) (lf 15101305049)) (node (lf 3227975) (lf 828744804740546580) (lf 3227975) (lf 3227975))) (node (node (lf 121506572181645) (lf 116559776546900) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829979623499) (lf 16644571256) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 1103500665894404116) (lf 15906676941) (lf 15906676941)) (node (lf 3506545) (lf 7305658340891777351716) (lf 3506545) (lf 3506545))) (node (node (lf 127005875364007) (lf 1080987066341130336) (lf 127005875364007) (lf 127005875364007)) (node (lf 1531270608053633044) (lf 117660629778504) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523817079) (lf 1130522265135022122) (lf 8523817079) (lf 8523817079)) (lf 1409031)))) (node (node (node (node (lf 548875) (lf 1105992) (lf 548875) (lf 548875)) (node (lf 94569476931722) (lf 1008906378532012072) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232641372183) (lf 126456722964582) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 134704671424600) (lf 2039929) (lf 2039929))) (node (node (lf 1122438) (lf 136349911810072) (lf 1122438) (lf 1122438)) (node (lf 11437512784544503578662) (lf 954863188104085558) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956382669815962) (lf 9150548947436481200212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522841) (lf 7305703361494888349704) (lf 3522841) (lf 3522841))) (node (node (lf 116558232961156) (lf 1117009263874179096) (lf 116558232961156) (lf 116558232961156)) (node (lf 55530505183301) (lf 136351656640566) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789637) (lf 1103473177297993736) (lf 15369789637) (lf 15369789637)) (node (lf 3539285) (lf 891813891221798932) (lf 3539285) (lf 3539285))) (node (node (lf 15100797085) (lf 1278024) (lf 15100797085) (lf 15100797085)) (node (lf 13758980237) (lf 117661971955796) (lf 13758980237) (lf 13758980237)) (node (lf 1144046262788341934) (lf 1130534358420930582) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3441023) (lf 855785095410728998) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1335443) (lf 1106026) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 12885491752) (lf 3288719403) (lf 3288719403)) (node (lf 9076770979996205891734) (lf 1144030862041055304) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 137455329968348) (lf 1130534361507938372) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 112711552835717) (lf 139649520484376) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076626847213796245654) (lf 1409130) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451415) (lf 9372062998708729348180) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 8781623031379431981064) (lf 3162411) (lf 3162411))) (node (node (lf 963857191810515078) (lf 123152416636952) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8412670172895966150788) (lf 8855392018564662329398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007335) (lf 1130525561388253192) (lf 15504007335) (lf 15504007335)) (node (lf 3408225) (lf 6494001593950499291158) (lf 3408225) (lf 3408225))) (node (node (lf 11476983971) (lf 116558702215240) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 123159932829786) (lf 7449731143) (lf 7449731143)) (node (lf 1974449) (lf 134702523777060) (lf 1974449) (lf 1974449)) (node (lf 117656804573208) (lf 7305793455477668479024) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 11074084997) (lf 112157300195339) (lf 11074084997) (lf 11074084997)) (node (lf 16040452267) (lf 1117004865827602472) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332377) (lf 1144037459110920264) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260675) (lf 828739306377019400) (lf 3260675) (lf 3260675))) (node (node (lf 1433739) (lf 14630469656) (lf 1433739) (lf 1433739)) (node (lf 106115691372719) (lf 139649520484424) (lf 106115691372719) (lf 106115691372719)) (node (lf 1144037465621446814) (lf 9371981935014948159574) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3506487) (lf 7305586270103599759372) (lf 3506487) (lf 3506487))) (node (node (lf 711654513434574986) (lf 116558702215208) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1035945575395639430) (lf 8855464076158700388406) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16108011748) (lf 1130485979774369812) (lf 16108011748) (lf 16108011748)) (node (lf 3441003) (lf 1071957876451164182) (lf 3441003) (lf 3441003))) (node (node (lf 125355869642884) (lf 1035944472997576788) (lf 125355869642884) (lf 125355869642884)) (node (lf 14295916691) (lf 136354743648356) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 1130514568285077542) (lf 2023603) (lf 2023603)) (node (lf 9060286504) (lf 999917876880851032) (lf 9060286504) (lf 9060286504)))) (node (node (node (lf 1630343) (lf 1117019160485757030) (lf 1630343) (lf 1630343)) (node (lf 1080969475564880044) (lf 1117012562409111592) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123159866687700) (lf 8043744298613848326220) (lf 123159866687700) (lf 123159866687700)) (node (lf 3260685) (lf 7969669054559328321544) (lf 3260685) (lf 3260685))) (node (node (lf 14161191059) (lf 125351037042712) (lf 14161191059) (lf 14161191059)) (node (lf 106115624272048) (lf 1117015864433901664) (lf 106115624272048) (lf 106115624272048)) (node (lf 1859683) (lf 8486529217773582450784) (lf 1859683) (lf 1859683)) (node (lf 3408201) (lf 6125057704176870785044) (lf 3408201) (lf 3408201))) (node (node (lf 4228112411) (lf 125355869569124) (lf 4228112411) (lf 4228112411)) (node (lf 99740291179273090748661770) (lf 14362001480) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 1130493676490096662) (lf 62129856929895) (lf 62129856929895)) (node (lf 3424627) (lf 7305703376888051138596) (lf 3424627) (lf 3424627))) (node (node (lf 1035927981531652230) (lf 1117024659453182064) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510330785989) (lf 136352327729224) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800679) (lf 1130507971886301232) (lf 8523800679) (lf 8523800679)) (lf 112161729380363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14227767307) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 1572904) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610110882003) (lf 131954281152618) (lf 122610110882003) (lf 122610110882003)) (node (lf 25233924184) (lf 1130511271360757822) (lf 25233924184) (lf 25233924184))) (node (node (lf 352267) (lf 4832165912) (lf 352267) (lf 352267)) (node (lf 101717107957911) (lf 1026920782142144566) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853149) (lf 8855419056655101018196) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 909828288926007304) (lf 3277083) (lf 3277083))) (node (node (lf 30238247673875) (lf 1026938369496236056) (lf 30238247673875) (lf 30238247673875)) (node (lf 97926681079912863791333380) (lf 918834384642572342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 1130500272620437512) (lf 15906676901) (lf 15906676901)) (node (lf 3178841) (lf 7305793440084505690132) (lf 3178841) (lf 3178841))) (node (node (lf 15033680028) (lf 14631010394) (lf 15033680028) (lf 15033680028)) (node (lf 14832738501) (lf 14227947604) (lf 14832738501) (lf 14832738501)) (node (lf 1974385) (lf 1130500273828397082) (lf 1974385) (lf 1974385)) (node (lf 117656804573195) (lf 972878685722574886) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 1089541) (lf 16643981323) (lf 1089541) (lf 1089541)) (node (lf 3154468903) (lf 12885770280) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348821) (lf 117654858416200) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563640382) (lf 1130525565549002822) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 918828891447050372) (lf 963870381587218456) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12886417590) (lf 12886310984) (lf 12886417590) (lf 12886417590)) (node (lf 105785658228184424395685918) (lf 9150566962934502342742) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309867) (lf 6124985642184786214924) (lf 3309867) (lf 3309867))) (node (node (lf 13745439023113) (lf 1144039658134208536) (lf 13745439023113) (lf 13745439023113)) (node (lf 56630687899719) (lf 8265105215404137693238) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 1130485979237498892) (lf 16577781959) (lf 16577781959)) (node (lf 3375461) (lf 8191102048734865047574) (lf 3375461) (lf 3375461))) (node (node (lf 15235113123) (lf 126454307012680) (lf 15235113123) (lf 15235113123)) (node (lf 1835212) (lf 131956025983066) (lf 1835212) (lf 1835212)) (node (lf 811091) (lf 1103500666968145956) (lf 811091) (lf 811091)) (node (lf 126452897726488) (lf 8191327243009885143088) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 13221601413) (lf 981902375571374166) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959783715651750) (lf 1026937269984591912) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769417) (lf 1144040757645852744) (lf 66526963769417) (lf 66526963769417)) (node (lf 3482023) (lf 6493920521460625080328) (lf 3482023) (lf 3482023))) (node (node (lf 95668115947654) (lf 868376) (lf 95668115947654) (lf 95668115947654)) (node (lf 140200686117023) (lf 1035944474071318612) (lf 140200686117023) (lf 140200686117023)) (node (lf 193520556818520) (lf 8486511200076538052698) (lf 193520556818520) (lf 193520556818520)) (node (lf 3309887) (lf 828753600296828940) (lf 3309887) (lf 3309887))) (node (node (lf 981871590588432522) (lf 10469851176) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 48933166948361) (lf 14228652116) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 1130494775867523092) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 7969885235038023893014) (lf 3285391) (lf 3285391))) (node (node (lf 30239724216359) (lf 1144030864054665300) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698569923) (lf 136354877866086) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 1130534359494672422) (lf 1859795) (lf 1859795)) (node (lf 117656804573224) (lf 7969885257028256448574) (lf 117656804573224) (lf 117656804573224)))) (node (node (node (lf 40133852274697) (lf 11544002584) (lf 40133852274697) (lf 40133852274697)) (node (lf 450611) (lf 1080987063388209192) (lf 450611) (lf 450611)) (node (lf 1794139) (lf 981896876067078220) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 6125057697579801018376) (lf 3244303) (lf 3244303))) (node (node (lf 12013756563) (lf 136347495497752) (lf 12013756563) (lf 12013756563)) (node (lf 5033746499) (lf 139649520484458) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 1117015860944126048) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 7969732111551181389844) (lf 3195211) (lf 3195211))) (node (node (lf 6375858207) (lf 918834390011314230) (lf 6375858207) (lf 6375858207)) (node (lf 112163810721930) (lf 15435874376) (lf 112163810721930) (lf 112163810721930)) (node (lf 61030076833871) (lf 134702523662358) (lf 61030076833871) (lf 61030076833871)) (node (lf 3408249) (lf 891813892295540772) (lf 3408249) (lf 3408249))) (node (node (lf 26940786663433) (lf 11543314472) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311307415701) (lf 1117009268706312276) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798647) (lf 1130512369932877872) (lf 7986798647) (lf 7986798647)) (lf 125355869110283)))) (node (node (node (node (lf 1335429) (lf 14630838362) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 14362001448) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311441649815) (lf 1035940071326974024) (lf 119311441649815) (lf 119311441649815)) (node (lf 1121531563521802424) (lf 1130522266477199422) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1400971) (lf 12886310936) (lf 1400971) (lf 1400971)) (node (lf 135802102669479) (lf 1409096) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804045) (lf 8855446078252865290324) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 7231979435594699227144) (lf 3211559) (lf 3211559))) (node (node (lf 84022336846697872777953286) (lf 1117010363385823256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125908377247941) (lf 100062672257078) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 1103489669972656136) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 7969885233938512265236) (lf 3440987) (lf 3440987))) (node (node (lf 1335331) (lf 1278058) (lf 1335331) (lf 1335331)) (node (lf 15906480269) (lf 119861129461846) (lf 15906480269) (lf 15906480269)) (node (lf 16175194349) (lf 1130512368456482842) (lf 16175194349) (lf 16175194349)) (node (lf 9060024344) (lf 7969876236634862157862) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 4630585349) (lf 12886007880) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 125351037042728) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348809) (lf 1008926169741606984) (lf 53332287348809) (lf 53332287348809)) (node (lf 1148555360443678942) (lf 1130525565817438282) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 385041) (lf 1080963973643681816) (lf 385041) (lf 385041)) (node (lf 136352328261814) (lf 123158188621920) (lf 136352328261814) (lf 136352328261814)) (node (lf 140202833862871) (lf 1008923971389489238) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244337) (lf 7010429357724455305228) (lf 3244337) (lf 3244337))) (node (node (lf 1261056275853262868) (lf 139646433312792) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 98531217821732469624815622) (lf 9371909859828724056118) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 1130500272888872972) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506533) (lf 7305703369191469744150) (lf 3506533) (lf 3506533))) (node (node (lf 6778331173) (lf 139648446742600) (lf 6778331173) (lf 6778331173)) (node (lf 1728595) (lf 126458870415456) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 1103478676869480486) (lf 2023669) (lf 2023669)) (node (lf 116558702633044) (lf 909834889216999492) (lf 116558702633044) (lf 116558702633044)))) (node (node (node (lf 1105927) (lf 1117010364392734806) (lf 1105927) (lf 1105927)) (node (lf 1369155862660497424) (lf 1144030862041055272) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 103971162662587912732344344) (lf 1144046255204073544) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211529) (lf 7969660047360073564168) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 119859653066776) (lf 1204243) (lf 1204243)) (node (lf 1144019871287656622) (lf 1035945573582946390) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101321437) (lf 9371972930014716657754) (lf 15101321437) (lf 15101321437)) (node (lf 3195205) (lf 7969885229540465754124) (lf 3195205) (lf 3195205))) (node (node (lf 86322065875085) (lf 100067102130230) (lf 86322065875085) (lf 86322065875085)) (node (lf 1477229061188648968) (lf 15302393956) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1630361895557480490) (lf 1103489670777962516) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408241) (lf 828753601236353050) (lf 3408241) (lf 3408241))) (node (node (lf 88859811120685952419553286) (lf 1035945572509204566) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933972369429) (lf 17046683754) (lf 48933972369429) (lf 48933972369429)) (node (lf 2040053) (lf 1130511270018580522) (lf 2040053) (lf 2040053)) (node (lf 126450682626059) (lf 8781623064364780814404) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 79791760533807327459983364) (lf 116558702215192) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 417829) (lf 1144039658134208552) (lf 417829) (lf 417829)) (node (lf 12765570287405265141786) (lf 8486529206778466173004) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178773) (lf 828753600028393480) (lf 3178773) (lf 3178773))) (node (node (lf 1677893637) (lf 1035940071326973976) (lf 1677893637) (lf 1677893637)) (node (lf 15235326147) (lf 12214403126) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 1130480481410842632) (lf 15504007331) (lf 15504007331)) (node (lf 3391821) (lf 7231871355800711905300) (lf 3391821) (lf 3391821))) (node (node (lf 1826975) (lf 1008906382558887990) (lf 1826975) (lf 1826975)) (node (lf 1679437) (lf 17046683720) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 1130511268676403222) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3506553) (lf 7969849213937586257956) (lf 3506553) (lf 3506553))) (node (node (lf 1333091880732491784) (lf 126455380754472) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 9002984002601856041108) (lf 117660629942358) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130775) (lf 1130525564072607792) (lf 16712130775) (lf 16712130775)) (lf 139649520558206))))) (node (node (node (node (node (lf 548869) (lf 963870384875814966) (lf 548869) (lf 548869)) (node (lf 10994736874783047434250) (lf 954863182198259752) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232775720983) (lf 1035951072483262560) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 134703463465030) (lf 16577781975) (lf 16577781975))) (node (node (lf 9195012228) (lf 126454307012632) (lf 9195012228) (lf 9195012228)) (node (lf 34638307680295) (lf 139646433312808) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956933029675162) (lf 8486466160781729382484) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277079) (lf 828755799051681800) (lf 3277079) (lf 3277079))) (node (node (lf 85771907383428) (lf 1035944469373550616) (lf 85771907383428) (lf 85771907383428)) (node (lf 15235375299) (lf 126456051843126) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 1130488177992351752) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424597) (lf 7231916391796985692180) (lf 3424597) (lf 3424597))) (node (node (lf 14966579351) (lf 1116992773615976502) (lf 14966579351) (lf 14966579351)) (node (lf 13758980293) (lf 13691076684) (lf 13758980293) (lf 13758980293)) (node (lf 140203907735727) (lf 1130522263792844822) (lf 140203907735727) (lf 140203907735727)) (node (lf 3359103) (lf 828759099599880230) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1204363) (lf 15301959780) (lf 1204363) (lf 1204363)) (node (lf 1062944631225090188) (lf 16107044904) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061571270) (lf 116555346772040) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007277) (lf 1130522266879852612) (lf 2007277) (lf 2007277))) (node (node (lf 9887797105876965343236) (lf 123156845821976) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7010591510958326464662) (lf 15033794656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034775) (lf 9371972926716181774420) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408169) (lf 7969885227341442498568) (lf 3408169) (lf 3408169))) (node (node (lf 118209782145171) (lf 1144034160575987736) (lf 118209782145171) (lf 118209782145171)) (node (lf 954875284410613892) (lf 8265096208204882935862) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400238163494748198) (lf 1103500665089097736) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3277151) (lf 828752501456273430) (lf 3277151) (lf 3277151))) (node (node (lf 11476967587) (lf 12886179946) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 131955757547606) (lf 6375989323) (lf 6375989323)) (node (lf 1974509) (lf 1103473179177041956) (lf 1974509) (lf 1974509)) (node (lf 9060286488) (lf 891813893100847152) (lf 9060286488) (lf 9060286488)))) (node (node (node (lf 4630814725) (lf 981896878281670732) (lf 4630814725) (lf 4630814725)) (node (lf 16040468655) (lf 1026932871938015272) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882073) (lf 123152416637000) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195139) (lf 1130534362850115672) (lf 3195139) (lf 3195139))) (node (node (lf 647199) (lf 13690830872) (lf 647199) (lf 647199)) (node (lf 1432213954964602910) (lf 139650863038590) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1144037465621479638) (lf 9150611998930776129622) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3522869) (lf 8191020978444014092300) (lf 3522869) (lf 3522869))) (node (node (lf 10404368998033136959498) (lf 12886179880) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 126457193447558) (lf 8412724203990356328502) (lf 126457193447558) (lf 126457193447558)) (node (lf 16712081637) (lf 1103503963892465676) (lf 16712081637) (lf 16712081637)) (node (lf 3457383) (lf 909828289865531414) (lf 3457383) (lf 3457383))) (node (node (lf 125355869642914) (lf 963886878959517780) (lf 125355869642914) (lf 125355869642914)) (node (lf 14430150867) (lf 126459138850916) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 1130511269750145062) (lf 2056439) (lf 2056439)) (node (lf 11543863336) (lf 999907981276201030) (lf 11543863336) (lf 11543863336)))) (node (node (node (lf 1122439) (lf 1035951068658057312) (lf 1122439) (lf 1122439)) (node (lf 132504104607917) (lf 1117010363385823272) (lf 132504104607917) (lf 132504104607917)) (node (lf 136904298930391) (lf 8855392030659290234956) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178765) (lf 828744803935240200) (lf 3178765) (lf 3178765))) (node (node (lf 10134659219) (lf 116553870278680) (lf 10134659219) (lf 10134659219)) (node (lf 12953575609) (lf 1117012565899018330) (lf 12953575609) (lf 12953575609)) (node (lf 15101305049) (lf 1144034160576118874) (lf 15101305049) (lf 15101305049)) (node (lf 3260743) (lf 7231799298206673846292) (lf 3260743) (lf 3260743))) (node (node (lf 990878240020267148) (lf 117659288174678) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829979639883) (lf 17047224446) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 1130525562193559572) (lf 15906676909) (lf 15906676909)) (node (lf 3539313) (lf 7969741127546529169444) (lf 3539313) (lf 3539313))) (node (node (lf 819750800901554310) (lf 1144039660147687524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1531272257522401300) (lf 119859653066824) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147495) (lf 1130525563669954602) (lf 8121147495) (lf 8121147495)) (lf 1409035)))) (node (node (node (node (lf 286739) (lf 1138760) (lf 286739) (lf 286739)) (node (lf 95668988559498) (lf 1035927976698888232) (lf 95668988559498) (lf 95668988559498)) (node (lf 65426780905495) (lf 1080990367291932774) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716307161176) (lf 138003206307928) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1138699) (lf 11543052312) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578646) (lf 963870387358842934) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305051) (lf 9371909876321398472788) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 7969786148149640167432) (lf 3162395) (lf 3162395))) (node (node (lf 954848892909928580) (lf 1144030862041055256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042054213) (lf 139650191573046) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789605) (lf 1130494775062216712) (lf 15369789605) (lf 15369789605)) (node (lf 3359063) (lf 972878684514615316) (lf 3359063) (lf 3359063))) (node (node (lf 15101075615) (lf 13691486284) (lf 15101075615) (lf 15101075615)) (node (lf 112713566560397) (lf 119860995244116) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436235950) (lf 1130493676758532122) (lf 131957436235950) (lf 131957436235950)) (node (lf 3473791) (lf 882806693175001126) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1597587) (lf 868363) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 112163071557672) (lf 3288719399) (lf 3288719399)) (node (lf 9076798002144061472918) (lf 981902372551442504) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089087) (lf 1130514570432561222) (lf 2089087) (lf 2089087))) (node (node (lf 112711552966797) (lf 12214255640) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651826838) (lf 16107536496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451407) (lf 8412697199984778100822) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 5534689831825006821388) (lf 3195179) (lf 3195179))) (node (node (lf 963870385950048390) (lf 1117015860944044056) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1026937276964839556) (lf 9150539923744552026166) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16577847527) (lf 1130534357481406472) (lf 16577847527) (lf 16577847527)) (node (lf 3440993) (lf 828753600967917590) (lf 3440993) (lf 3440993))) (node (node (lf 12013854883) (lf 117658213859400) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 125358956118106) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 138001058660388) (lf 974947) (lf 974947)) (node (lf 119856096296984) (lf 7969876242132420296752) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 13221568645) (lf 963886877550231636) (lf 13221568645) (lf 13221568645)) (node (lf 12819226791) (lf 963886874261880872) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 1117018059967332424) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293443) (lf 7305541231908302716936) (lf 3293443) (lf 3293443))) (node (node (lf 1302663) (lf 15033171992) (lf 1302663) (lf 1302663)) (node (lf 106115691372703) (lf 1117004869317623884) (lf 106115691372703) (lf 106115691372703)) (node (lf 1144036915530088606) (lf 1117010363385987158) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3211583) (lf 7969669056758351577100) (lf 3211583) (lf 3211583))) (node (node (lf 8043492070650799079562) (lf 117658213859368) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 48933166964805) (lf 9371981917422762115126) (lf 48933166964805) (lf 48933166964805)) (node (lf 16644882660) (lf 1130488178797658132) (lf 16644882660) (lf 16644882660)) (node (lf 3457387) (lf 7969849206241004863510) (lf 3457387) (lf 3457387))) (node (node (lf 1368103) (lf 116558702395476) (lf 1368103) (lf 1368103)) (node (lf 14698602707) (lf 139653278580836) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 1103500667102363686) (lf 2056419) (lf 2056419)) (node (lf 112159246352424) (lf 1071975470918910040) (lf 112159246352424) (lf 112159246352424)))) (node (node (node (lf 1122313) (lf 1144040758250029158) (lf 1122313) (lf 1122313)) (node (lf 131954281685166) (lf 1144034160575987752) (lf 131954281685166) (lf 131954281685166)) (node (lf 136354006221012) (lf 8486466156383682871372) (lf 136354006221012) (lf 136354006221012)) (node (lf 3293453) (lf 8191029983444245594120) (lf 3293453) (lf 3293453))) (node (node (lf 10403111059) (lf 126450682888216) (lf 10403111059) (lf 10403111059)) (node (lf 1597507) (lf 1144039661221429348) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 1026943867457142880) (lf 6913040483) (lf 6913040483)) (node (lf 3457353) (lf 6493992585651732906004) (lf 3457353) (lf 3457353))) (node (node (lf 6375596059) (lf 131952939335792) (lf 6375596059) (lf 6375596059)) (node (lf 99740291233317385788735498) (lf 14630469704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574827) (lf 1130494776001740822) (lf 69826572574827) (lf 69826572574827)) (node (lf 3506547) (lf 7969786163542802956324) (lf 3506547) (lf 3506547))) (node (node (lf 8486322024707295297670) (lf 100067101294632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117112149942421) (lf 954875284074168396) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800663) (lf 1103489672657010736) (lf 8523800663) (lf 8523800663)) (lf 116559776374868)))) (node (node (node (node (lf 1106053) (lf 14228217940) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 589864) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311441748119) (lf 136352327729258) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130777) (lf 1130512370872401982) (lf 16712130777) (lf 16712130777))) (node (node (lf 614411) (lf 116553870016536) (lf 614411) (lf 614411)) (node (lf 105015777091751) (lf 1080963977670688822) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305045) (lf 9150566961834990714964) (lf 15101305045) (lf 15101305045)) (node (lf 3293467) (lf 972878683709308936) (lf 3293467) (lf 3293467))) (node (node (lf 30238650343447) (lf 1035945568885194776) (lf 30238650343447) (lf 30238650343447)) (node (lf 117111747289283) (lf 954863182198407222) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369543845) (lf 134702523547656) (lf 15369543845) (lf 15369543845)) (node (lf 3277145) (lf 7453367392674450538516) (lf 3277145) (lf 3277145))) (node (node (lf 123158188507292) (lf 15033663584) (lf 123158188507292) (lf 123158188507292)) (node (lf 15906480325) (lf 131955623329876) (lf 15906480325) (lf 15906480325)) (node (lf 24696987758) (lf 138001058578458) (lf 24696987758) (lf 24696987758)) (node (lf 10470088728) (lf 999900283486847014) (lf 10470088728) (lf 10470088728)))) (node (node (node (lf 872488965) (lf 17046757502) (lf 872488965) (lf 872488965)) (node (lf 4228243499) (lf 139650862661672) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603593) (lf 1080981565829988424) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884563509310) (lf 1130534361642156102) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 918828892453707914) (lf 1008906378532012056) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 136352328261814) (lf 116561118855252) (lf 136352328261814) (lf 136352328261814)) (node (lf 105785658223678075989245982) (lf 9371927891819419615318) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326251) (lf 6272559594774731063308) (lf 3326251) (lf 3326251))) (node (node (lf 48929945346069) (lf 1080990361923141656) (lf 48929945346069) (lf 48929945346069)) (node (lf 56630687883331) (lf 8412679167994082541622) (lf 56630687883331) (lf 56630687883331)) (node (lf 16577781927) (lf 1130488178260787212) (lf 16577781927) (lf 16577781927)) (node (lf 3391845) (lf 828755799991205910) (lf 3391845) (lf 3391845))) (node (node (lf 8338730055520019054755) (lf 10469851208) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1966284) (lf 136354072559706) (lf 1966284) (lf 1966284)) (node (lf 811059) (lf 1130525563267301412) (lf 811059) (lf 811059)) (node (lf 136348502523928) (lf 909831590682116158) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 11074183301) (lf 1008923973335646294) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 1035944469373550632) (lf 1450033) (lf 1450033)) (node (lf 53332287234073) (lf 131948912394312) (lf 53332287234073) (lf 53332287234073)) (node (lf 3514795) (lf 828743704423596040) (lf 3514795) (lf 3514795))) (node (node (lf 1140957193) (lf 16107044888) (lf 1140957193) (lf 1140957193)) (node (lf 140200551833775) (lf 1117009267364134996) (lf 140200551833775) (lf 140200551833775)) (node (lf 193520556818520) (lf 1008926170412744794) (lf 193520556818520) (lf 193520556818520)) (node (lf 3350935) (lf 7305658327697637818380) (lf 3350935) (lf 3350935))) (node (node (lf 10537361557) (lf 131951865233448) (lf 10537361557) (lf 10537361557)) (node (lf 1477229061188665412) (lf 14362869846) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1630363545429098570) (lf 1130496974890811412) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3309935) (lf 8191327228716233981974) (lf 3309935) (lf 3309935))) (node (node (lf 56628540153895) (lf 981902376980660310) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698569875) (lf 139653412798566) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 1130500274902138922) (lf 1859763) (lf 1859763)) (node (lf 119855827861544) (lf 7969885260326791331908) (lf 119855827861544) (lf 119855827861544)))) (node (node (node (lf 40134926016521) (lf 100066027552792) (lf 40134926016521) (lf 40134926016521)) (node (lf 12282388643) (lf 1117015860944044072) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 8855419052257054507084) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 828752500516749320) (lf 3260687) (lf 3260687))) (node (node (lf 14161240211) (lf 139646433034264) (lf 14161240211) (lf 14161240211)) (node (lf 13356277955) (lf 1117024660526923888) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 9372063005305799114848) (lf 15369789635) (lf 15369789635)) (node (lf 3244363) (lf 8191093040436098662420) (lf 3244363) (lf 3244363))) (node (node (lf 1302683) (lf 954863187030343734) (lf 1302683) (lf 1302683)) (node (lf 119860459298954) (lf 868424) (lf 119860459298954) (lf 119860459298954)) (node (lf 61030076833839) (lf 138001058545686) (lf 61030076833839) (lf 61030076833839)) (node (lf 3424633) (lf 909828290805055524) (lf 3424633) (lf 3424633))) (node (node (lf 26940786647049) (lf 117659287601192) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510330671253) (lf 1144030866470584404) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 1130514568956166192) (lf 7986667575) (lf 7986667575)) (lf 11543592971)))) (node (node (node (node (lf 1597573) (lf 14630469643) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 14630469672) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804250415255) (lf 1117004865827602504) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089211) (lf 1130525565012131902) (lf 2089211) (lf 2089211))) (node (node (lf 1663115) (lf 11543314456) (lf 1663115) (lf 1663115)) (node (lf 135802102669463) (lf 13691617356) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803997) (lf 9150593983432754987092) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 8191210127429340741640) (lf 3227943) (lf 3227943))) (node (node (lf 84023517438318590189256710) (lf 1144031961552699416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 117111747289221) (lf 1116992771199664182) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 1130511267736879112) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473755) (lf 8191246162823429537812) (lf 3473755) (lf 3473755))) (node (node (lf 2617548835) (lf 16107405424) (lf 2617548835) (lf 2617548835)) (node (lf 121509793800333) (lf 123159664394326) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192107185) (lf 1130514567479771162) (lf 132507192107185) (lf 132507192107185)) (node (lf 100064618266648) (lf 7969885243834116915238) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 1409392645) (lf 117660630179926) (lf 1409392645) (lf 1409392645)) (node (lf 7449600047) (lf 126450682888232) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769431) (lf 119853881704520) (lf 66526963769431) (lf 66526963769431)) (node (lf 1148555360443678910) (lf 1130534361910591562) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 647185) (lf 1116992771199516696) (lf 647185) (lf 647185)) (node (lf 16644571321) (lf 125357211877476) (lf 16644571321) (lf 16644571321)) (node (lf 140202833862815) (lf 8855446079352376918102) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309873) (lf 7231790286609372577804) (lf 3309873) (lf 3309873))) (node (node (lf 1269787) (lf 1144046255204073496) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768226848774) (lf 8265123229802647207990) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 1130507969470382092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539301) (lf 7969786155846221561878) (lf 3539301) (lf 3539301))) (node (node (lf 10773348921001831055364) (lf 954875281658249292) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5839167571) (lf 15033253984) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 1130500274633703462) (lf 2056437) (lf 2056437)) (node (lf 116558702215179) (lf 972885284000301124) (lf 116558702215179) (lf 116558702215179)))) (node (node (node (lf 73735) (lf 1035947770391609434) (lf 73735) (lf 73735)) (node (lf 11216124826914795094032) (lf 981902372551442472) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103972048106303450790821912) (lf 1144050653250650184) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3227913) (lf 8191020976244990836744) (lf 3227913) (lf 3227913))) (node (node (lf 1543675923) (lf 123158187999256) (lf 1543675923) (lf 1543675923)) (node (lf 1144019871287656606) (lf 1117010366875762774) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101321433) (lf 1035947768177016922) (lf 15101321433) (lf 15101321433)) (node (lf 3227973) (lf 8191246158425383026700) (lf 3227973) (lf 3227973))) (node (node (lf 121506572230797) (lf 1409180) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663051) (lf 15436611686) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 1103490770289606676) (lf 16175177957) (lf 16175177957)) (node (lf 3441009) (lf 882806692369694746) (lf 3441009) (lf 3441009))) (node (node (lf 88859811120685952352403462) (lf 1035947771532460122) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933972254741) (lf 139654083887216) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007269) (lf 1130512369530224682) (lf 2007269) (lf 2007269)) (node (lf 9060565032) (lf 7969903275824812474438) (lf 9060565032) (lf 9060565032)))) (node (node (node (lf 79791760605864921497911300) (lf 117658213859352) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 417813) (lf 126450951569448) (lf 417813) (lf 417813)) (node (lf 122610379350219) (lf 9150611993433217990732) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195157) (lf 7231871349203642138632) (lf 3195157) (lf 3195157))) (node (node (lf 5704458261) (lf 963886874261880856) (lf 5704458261) (lf 5704458261)) (node (lf 13624729795) (lf 116560447045686) (lf 13624729795) (lf 13624729795)) (node (lf 1035953273856082082) (lf 1103463281693196296) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457357) (lf 7305658332095684329492) (lf 3457357) (lf 3457357))) (node (node (lf 10671579287) (lf 1026920781068402742) (lf 10671579287) (lf 10671579287)) (node (lf 42336231399437) (lf 116561923440716) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361578709332299202606) (lf 1103490770423824406) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3539321) (lf 7969885242734605287460) (lf 3539321) (lf 3539321))) (node (node (lf 1400875) (lf 11543593000) (lf 1400875) (lf 1400875)) (node (lf 9003002017000365523092) (lf 1117010368217940054) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 1130534360165761072) (lf 16712130743) (lf 16712130743)) (lf 12214255623))))) (node (node (node (node (node (lf 155659) (lf 1008906381149601846) (lf 155659) (lf 155659)) (node (lf 783720904639398026) (lf 963870381587218472) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48934106488855) (lf 1117015865776078944) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 138001998348358) (lf 16577781943) (lf 16577781943))) (node (node (lf 9195012228) (lf 10469851160) (lf 9195012228) (lf 9195012228)) (node (lf 34638307581975) (lf 1144046255204073512) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029609626) (lf 963886875604074580) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293463) (lf 7969759126551875895304) (lf 3293463) (lf 3293463))) (node (node (lf 954848892909928580) (lf 116555346771992) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1613893) (lf 12214681654) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 1103472077786349576) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473749) (lf 7305703368091958116372) (lf 3473749) (lf 3473749))) (node (node (lf 14966841503) (lf 1144014371380248630) (lf 14966841503) (lf 14966841503)) (node (lf 14832738507) (lf 136353133035596) (lf 14832738507) (lf 14832738507)) (node (lf 140203773452463) (lf 1103503964563554326) (lf 140203773452463) (lf 140203773452463)) (node (lf 3383707) (lf 7305703377987562766374) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 15435874315) (lf 1335435) (lf 1335435)) (node (lf 1062946280693858444) (lf 16643981352) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8191327264458147414166) (lf 1080980466318344264) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007261) (lf 1103503967650562116) (lf 2007261) (lf 2007261))) (node (node (lf 95118293049477) (lf 125355869110296) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651925158) (lf 15302230116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 1117009263874359380) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457321) (lf 8191246156226359771144) (lf 3457321) (lf 3457321))) (node (node (lf 118209782210711) (lf 1026943867054456856) (lf 118209782210711) (lf 118209782210711)) (node (lf 1026932878448541828) (lf 8412670160794827784246) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911075) (lf 1130522262853320712) (lf 16040911075) (lf 16040911075)) (node (lf 3318163) (lf 7969732112650693017622) (lf 3318163) (lf 3318163))) (node (node (lf 12013838499) (lf 136352328024184) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 136353804124246) (lf 7449731147) (lf 7449731147)) (node (lf 16175177905) (lf 1130494776941264932) (lf 16175177905) (lf 16175177905)) (node (lf 9328721944) (lf 909828291610361904) (lf 9328721944) (lf 9328721944)))) (node (node (node (lf 9463472261) (lf 1008918475777507404) (lf 9463472261) (lf 9463472261)) (node (lf 11745452199) (lf 112157300195368) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332425) (lf 1080987063388209224) (lf 53332287332425) (lf 53332287332425)) (node (lf 3219847) (lf 1130534363252768862) (lf 3219847) (lf 3219847))) (node (node (lf 81605370723245044590002182) (lf 14227767320) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11732696719070564040734) (lf 116559775957064) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1008928926708973726) (lf 9371972927815693402198) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3359031) (lf 8781316788803793485836) (lf 3359031) (lf 3359031))) (node (node (lf 120407194837147) (lf 10469572648) (lf 120407194837147) (lf 120407194837147)) (node (lf 1035945575395639430) (lf 9150593966940080570422) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549855972) (lf 1130525561656688652) (lf 136355549855972) (lf 136355549855972)) (node (lf 3359083) (lf 972878684648833046) (lf 3359083) (lf 3359083))) (node (node (lf 125355399856260) (lf 981901277469032532) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698586323) (lf 15301689444) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 1103490771497566246) (lf 2023651) (lf 2023651)) (node (lf 100064618266664) (lf 1071965575314260038) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 1237127) (lf 1117015861950873696) (lf 1237127) (lf 1237127)) (node (lf 105564995961004) (lf 1008926169741606952) (lf 105564995961004) (lf 105564995961004)) (node (lf 136904298930389) (lf 9150539935839179931724) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195149) (lf 7231799291609604079624) (lf 3195149) (lf 3195149))) (node (node (lf 10403094675) (lf 117653516124184) (lf 10403094675) (lf 10403094675)) (node (lf 12953575601) (lf 1026943871886327904) (lf 12953575601) (lf 12953575601)) (node (lf 1843421) (lf 9372026973210245202010) (lf 1843421) (lf 1843421)) (node (lf 3293511) (lf 7305586274501646270484) (lf 3293511) (lf 3293511))) (node (node (lf 1302559) (lf 119858311430234) (lf 1302559) (lf 1302559)) (node (lf 58829979607107) (lf 13690830920) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 1130534358286712852) (lf 15906480301) (lf 15906480301)) (node (lf 3359091) (lf 7969759141945038684196) (lf 3359091) (lf 3359091))) (node (node (lf 1035923583015338118) (lf 131951865233514) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311307530437) (lf 123158187999304) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147479) (lf 1130534359763107882) (lf 8121147479) (lf 8121147479)) (lf 1409163)))) (node (node (node (node (lf 548883) (lf 13690830859) (lf 548883) (lf 548883)) (node (lf 97318390292645) (lf 100062672109608) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151126) (lf 1117019164310962278) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 25233924214) (lf 138003608961118) (lf 25233924214) (lf 25233924214))) (node (node (lf 106507) (lf 327704) (lf 106507) (lf 106507)) (node (lf 11437512780695877238806) (lf 981884785868357686) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853205) (lf 8412697198885266473044) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 882806691161735176) (lf 3195163) (lf 3195163))) (node (node (lf 116558702747780) (lf 981902372551442456) (lf 116558702747780) (lf 116558702747780)) (node (lf 55531042086981) (lf 981890284097585206) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909316706469) (lf 1130496974085505032) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424599) (lf 999900282278887444) (lf 3424599) (lf 3424599))) (node (node (lf 15101075613) (lf 14228357204) (lf 15101075613) (lf 15101075613)) (node (lf 121509793849485) (lf 123159530176596) (lf 121509793849485) (lf 121509793849485)) (node (lf 139654084812974) (lf 1130494776270176282) (lf 139654084812974) (lf 139654084812974)) (node (lf 3506559) (lf 891813892429758502) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597603) (lf 1138794) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 116561118134312) (lf 4228259887) (lf 4228259887)) (node (lf 9076798001593970114710) (lf 1008923970718318664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826438225983) (lf 1103500669249847366) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 774704907278172292) (lf 918834384642424856) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076653868811560468630) (lf 16644407416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105784551419033653416149022) (lf 8486484176279750525014) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 5682263784414951669772) (lf 3244331) (lf 3244331))) (node (node (lf 963870386419851398) (lf 1144037459110920216) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1630279) (lf 9371900852629469298742) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1103463281961631756) (lf 16040911047) (lf 16040911047)) (node (lf 3490145) (lf 7305658333195195957270) (lf 3490145) (lf 3490145))) (node (node (lf 15235080355) (lf 123155772080200) (lf 15235080355) (lf 15235080355)) (node (lf 16175079629) (lf 126458467762266) (lf 16175079629) (lf 16175079629)) (node (lf 974931) (lf 1130507971080994852) (lf 974931) (lf 974931)) (node (lf 123154362794008) (lf 7969885249331675054128) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 10000375941) (lf 1008922873824018516) (lf 10000375941) (lf 10000375941)) (node (lf 16040452263) (lf 981901273039798312) (lf 16040452263) (lf 16040452263)) (node (lf 48933972287513) (lf 126450951569480) (lf 48933972287513) (lf 48933972287513)) (node (lf 3318163) (lf 6051198663690790535176) (lf 3318163) (lf 3318163))) (node (node (lf 1433735) (lf 15301640216) (lf 1433735) (lf 1433735)) (node (lf 140200686117047) (lf 963886880033259604) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843297) (lf 9372062999808240975958) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 828752500785184780) (lf 3244351) (lf 3244351))) (node (node (lf 981871590655615114) (lf 119857237147688) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 40136939708425) (lf 1572936) (lf 40136939708425) (lf 40136939708425)) (node (lf 16644964582) (lf 1103472078591655956) (lf 16644964582) (lf 16644964582)) (node (lf 3506539) (lf 7305793441184017317910) (lf 3506539) (lf 3506539))) (node (node (lf 30239321546787) (lf 1080980469271363668) (lf 30239321546787) (lf 30239321546787)) (node (lf 14430134467) (lf 15435907174) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 1130522264866586662) (lf 2056403) (lf 2056403)) (node (lf 112155286634507) (lf 1071978769453793374) (lf 112155286634507) (lf 112155286634507)))) (node (node (node (lf 22541666164741) (lf 1144040757645852683) (lf 22541666164741) (lf 22541666164741)) (node (lf 131954281685164) (lf 1026943867054456872) (lf 131954281685164) (lf 131954281685164)) (node (lf 136354476007638) (lf 9150548943038434689100) (lf 136354476007638) (lf 136354476007638)) (node (lf 3162383) (lf 828747002958528520) (lf 3162383) (lf 3162383))) (node (node (lf 12013723795) (lf 7114129432) (lf 12013723795) (lf 12013723795)) (node (lf 4765294659) (lf 1117019162968784998) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 9371972933313251541088) (lf 7181475939) (lf 7181475939)) (node (lf 3490121) (lf 828752501322055700) (lf 3490121) (lf 3490121))) (node (node (lf 4228112407) (lf 12215091254) (lf 4228112407) (lf 4228112407)) (node (lf 120410282221763) (lf 15033172040) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826572574823) (lf 1130496975025029142) (lf 69826572574823) (lf 69826572574823)) (node (lf 3252619) (lf 855785095276511268) (lf 3252619) (lf 3252619))) (node (node (lf 26940786663461) (lf 1409064) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510599237829) (lf 981896881838440524) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523800631) (lf 1130511270421233712) (lf 8523800631) (lf 8523800631)) (lf 117659288002646)))) (node (node (node (node (lf 1138821) (lf 14362001419) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 13690830888) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110881991) (lf 139650862661738) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130745) (lf 1130514569895690302) (lf 16712130745) (lf 16712130745))) (node (node (lf 1155211) (lf 125351036780568) (lf 1155211) (lf 1155211)) (node (lf 105015777091735) (lf 1116992774689718326) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305037) (lf 8412724220483030745172) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 999900281473581064) (lf 3195173) (lf 3195173))) (node (node (lf 47830836387863) (lf 117654858416152) (lf 47830836387863) (lf 47830836387863)) (node (lf 125907840311491) (lf 981884780365283382) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 138001058430984) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359067) (lf 7969876226739257507860) (lf 3359067) (lf 3359067))) (node (node (lf 15033958558) (lf 15302099044) (lf 15033958558) (lf 15033958558)) (node (lf 13758931085) (lf 136353669906516) (lf 13758931085) (lf 13758931085)) (node (lf 202317723713584) (lf 1130507970409906202) (lf 202317723713584) (lf 202317723713584)) (node (lf 10469179403) (lf 1071957877524906022) (lf 10469179403) (lf 10469179403)))) (node (node (node (lf 1409359877) (lf 17046683659) (lf 1409359877) (lf 1409359877)) (node (lf 7449468971) (lf 112155286896680) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882133) (lf 1117010363385823304) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884026638398) (lf 1103500669518282826) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7527046286980775231620) (lf 1026920777309929496) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 136352328261814) (lf 117660630483030) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195735) (lf 8412724221582542372950) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178801) (lf 6493920523659648335884) (lf 3178801) (lf 3178801))) (node (node (lf 48929945346057) (lf 1144040757645852696) (lf 48929945346057) (lf 48929945346057)) (node (lf 98530627489893313900199942) (lf 8855401025763917086774) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 1130494775330652172) (lf 15503777959) (lf 15503777959)) (node (lf 3424613) (lf 7969759134248457289750) (lf 3424613) (lf 3424613))) (node (node (lf 1351717) (lf 131951865233480) (lf 1351717) (lf 1351717)) (node (lf 16107962572) (lf 139652607492186) (lf 16107962572) (lf 16107962572)) (node (lf 679987) (lf 1130534359360454692) (lf 679987) (lf 679987)) (node (lf 1277963) (lf 972881985465417790) (lf 1277963) (lf 1277963)))) (node (node (node (lf 13221666949) (lf 1035945571099918422) (lf 13221666949) (lf 13221666949)) (node (lf 1369121227842846736) (lf 1080980466318344232) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 66526963769369) (lf 136347495776328) (lf 66526963769369) (lf 66526963769369)) (node (lf 3383707) (lf 7231790284410349322248) (lf 3383707) (lf 3383707))) (node (node (lf 3288473613) (lf 16643981336) (lf 3288473613) (lf 3288473613)) (node (lf 140200551833759) (lf 1008923975818674262) (lf 140200551833759) (lf 140200551833759)) (node (lf 23623114840) (lf 8855446081551400173658) (lf 23623114840) (lf 23623114840)) (node (lf 3547567) (lf 7305703363693911605260) (lf 3547567) (lf 3547567))) (node (node (lf 10537361549) (lf 136349911810088) (lf 10537361549) (lf 10537361549)) (node (lf 12101460469257547055112) (lf 14631305306) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1630363545429098538) (lf 1130500273425743892) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3342703) (lf 8781623039076013375510) (lf 3342703) (lf 3342703))) (node (node (lf 88858040197222780681601030) (lf 1008923974744932438) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8043744303020015894674) (lf 16107044970) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1728691) (lf 138001058709546) (lf 1728691) (lf 1728691)) (node (lf 119856096297000) (lf 8191246189211708604484) (lf 119856096297000) (lf 119856096297000)))) (node (node (node (lf 40134926082057) (lf 1277976) (lf 40134926082057) (lf 40134926082057)) (node (lf 12282388627) (lf 125351439925288) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275530) (lf 9371927886321861476428) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293455) (lf 7305649318299359805448) (lf 3293455) (lf 3293455))) (node (node (lf 7748434236364146507923) (lf 954875276826345496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624713411) (lf 1144050656337707128) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 9371981942711529554020) (lf 15369789603) (lf 15369789603)) (node (lf 3293515) (lf 6494001592850987663380) (lf 3293515) (lf 3293515))) (node (node (lf 1302679) (lf 963870386285101110) (lf 1302679) (lf 1302679)) (node (lf 981896882577490058) (lf 16107044936) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438324303) (lf 1130507970141470742) (lf 69826438324303) (lf 69826438324303)) (node (lf 3449251) (lf 972878685588357156) (lf 3449251) (lf 3449251))) (node (node (lf 1333091880732508196) (lf 119858310889512) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 9003002018649834406084) (lf 981902379396579414) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114800375) (lf 1103500667773452336) (lf 17114800375) (lf 17114800375)) (lf 11543863402)))) (node (node (node (node (lf 1204359) (lf 14630871130) (lf 1204359) (lf 1204359)) (node (lf 792728653582860428) (lf 15033172008) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609976631495) (lf 963886874261880904) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056411) (lf 1130534361105285182) (lf 2056411) (lf 2056411))) (node (node (lf 1155085) (lf 116559775957016) (lf 1155085) (lf 1155085)) (node (lf 105015642841239) (lf 14228488276) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832738461) (lf 9371954912317672259668) (lf 14832738461) (lf 14832738461)) (node (lf 3260711) (lf 7305793433487435923464) (lf 3260711) (lf 3260711))) (node (node (lf 84023517546404981246148614) (lf 1008926169741606936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 125907840311429) (lf 7822338321638029361206) (lf 125907840311429) (lf 125907840311429)) (node (lf 65427854647335) (lf 1103490769484300296) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490139) (lf 8191327227616722354196) (lf 3490139) (lf 3490139))) (node (node (lf 2885984291) (lf 16644276344) (lf 2885984291) (lf 2885984291)) (node (lf 130305886822541) (lf 125358687682646) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974511) (lf 1130522264061280282) (lf 1974511) (lf 1974511)) (node (lf 196619) (lf 8191327237512327004198) (lf 196619) (lf 196619)))) (node (node (node (lf 2483134469) (lf 117656804573256) (lf 2483134469) (lf 2483134469)) (node (lf 11879702699) (lf 7114129448) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348761) (lf 1080983764853276744) (lf 53332287348761) (lf 53332287348761)) (node (lf 1148555360443547838) (lf 1103503968992739416) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 253963) (lf 1144014369366392856) (lf 253963) (lf 253963)) (node (lf 1564735) (lf 126456723505254) (lf 1564735) (lf 1564735)) (node (lf 140202699612375) (lf 9150593984532266614870) (lf 140202699612375) (lf 140202699612375)) (node (lf 3391797) (lf 7305577262904345001996) (lf 3391797) (lf 3391797))) (node (node (lf 1270031589404983306) (lf 11544002600) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 98531217821735768159698950) (lf 8412697182392592056374) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175128805) (lf 1130512367516958732) (lf 16175128805) (lf 16175128805)) (node (lf 3359079) (lf 855785094336987158) (lf 3359079) (lf 3359079))) (node (node (lf 125905692565667) (lf 981896879422521420) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107603027) (lf 131956428636256) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 134702523793446) (lf 2007267) (lf 2007267)) (node (lf 116558702665812) (lf 999906881764573252) (lf 116558702665812) (lf 116558702665812)))) (node (node (node (lf 188423) (lf 119856096428122) (lf 188423) (lf 188423)) (node (lf 106114751783085) (lf 1008923970718318632) (lf 106114751783085) (lf 106114751783085)) (node (lf 103972048137830297584074776) (lf 8043735291414593568844) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3260681) (lf 6051207670890045292552) (lf 3260681) (lf 3260681))) (node (node (lf 1812111379) (lf 136352327729176) (lf 1812111379) (lf 1812111379)) (node (lf 1144019871287591070) (lf 1026940573351444570) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101321433) (lf 8855473103149164445786) (lf 15101321433) (lf 15101321433)) (node (lf 3162439) (lf 6051207677487115059220) (lf 3162439) (lf 3162439))) (node (node (lf 10537312397) (lf 11544002632) (lf 10537312397) (lf 10537312397)) (node (lf 58829174317131) (lf 1572970) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177933) (lf 1130512368053829652) (lf 16175177933) (lf 16175177933)) (node (lf 3457393) (lf 972878684917268506) (lf 3457393) (lf 3457393))) (node (node (lf 127005338427555) (lf 1080983767806247002) (lf 127005338427555) (lf 127005338427555)) (node (lf 1531272257522516036) (lf 112163071557704) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007253) (lf 1130514568553513002) (lf 2007253) (lf 2007253)) (node (lf 9329000488) (lf 8191327255104513048646) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 79791760605869319544422404) (lf 119857237147672) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 303125) (lf 1080990361923141672) (lf 303125) (lf 303125)) (node (lf 122610245066955) (lf 9371972922318135263308) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 7305658325498614562824) (lf 3162391) (lf 3162391))) (node (node (lf 10182981044251920580612) (lf 981901273039798296) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14161600707) (lf 119858981978166) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 1130484879457419272) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 7969741118750436147220) (lf 3490125) (lf 3490125))) (node (node (lf 12819095707) (lf 1035927980323160118) (lf 12819095707) (lf 12819095707)) (node (lf 182524098199620) (lf 117661435084876) (lf 182524098199620) (lf 182524098199620)) (node (lf 110621361574202983892762670) (lf 1130512368188047382) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3187075) (lf 8191327236412815376420) (lf 3187075) (lf 3187075))) (node (node (lf 1342097980609806346) (lf 136350985551912) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 9003002018649834291348) (lf 119859653197914) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114783975) (lf 138001461477438) (lf 17114783975) (lf 17114783975)) (lf 12214255627))))))
set_option maxRecDepth 524288 in
private def p35321 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x449635087270dcd448e03080631b9144868488e0ea23f06840ec50a1812e187c850511d85e6102c19f51158c3e187488a511ba10a092488cc02b0419445e124820ca22b108c26650fb8c3e0e9c1d5908b9bea41146f9493d8aa60bcc23a836c927302648454935926a24f42b88938a1db411471947f7a1da431484990fb0fee375a889c61f0c3a0eb48038de4a223036c07090af1b21443e6cd90451b391fde16e90ed21f6431412681790fed443603c80010235442e0259000a1f343e406347f780d2034c04e87f70aa63822884c0a104ae441e33391058f021ae2881c0490105440604e80d2a1f709348584c19a1f6031a609c76f0d05303630e8c19182615c460650ff8d0643f63b78672a1f719d481b811aa1f319dc87bc25b0d7b193c35e50f5a1e636840b88d68a1e705a40b68d88a1e3001419c50ef8122024c6c850ed849a025c03490eb82f2034a874cd9102d235ba57bc09702be2bda873c77f0cfd43962058122a1c70934034829503c943863a98692a1bf18744fe8a010ae227ea86ec1ab0419436e28d833ea1b306ec65b50d78c3a0b8c86ac29505b5433e14190ce85bb0b7485b8dfc8ebf011c80042dd8ebe0b743108255044209248588e10a1a308b403090888ebf05e43af50cb85ca06423c5c16902351d7e3c5828321960b7410b8dfd21a234b406c805d0426379c115861d0ebe0b7c0c8824d02be374c6b381f3211a00dc34c86430cb201e47088133052e362a869c1572169434686580512001433e12b903d03ad43363bf8698a1970b74864d0b72189431e3c0868ea18b1884861c223044e026c12490bea183089c85fc1a5041942f63bf86dea177031c34790b98f0219c285bc1790c3a090c17382dea16b187c859c099029d2ace2e885c500ce01a41558ab2a16318740bc82e505bd42be0bf9084a15b039409450ab8d0a1d4c34f50a9823601e433f877f0cb1429e3c0867c85bb42a470882e31bfa05e44f782dd0c3a07146db81ef1ba6429c14a82e0a15305e430e82df214f27bc16e824d0486374c6fe81ef038a36da852c37b06d1428e3c38766a127026c84950a187160dd284fc64f0d414276822842ea137011c04150998f121d263c18748a12f0a5c09450958d42031c3278676a117187c8455093849208220e5d0071c8d07160e2801b0395424630e8297211f0b9416d508d8342075a845c0ed02a5422612b9087818e1adc3bf866e95ef013c0574aef8c3e0ea41d28acb9c6a411471e4ab38c3a033406782e091571fe46db47fb80d209343fcc1a303c90b7616e878b8c3a0b6c3afc2e51c2118ce1f9810a85bb18cc16e86191c21195e034824d0346079a329c6530ebd18ce3198ac90cae34b44ff80771151195e3fc80888c670b74218861d057e18cc3fd8a010f1634b4044c65701111e2e30e8acb00ee22aa32bc6210b9a16f4025804d0a3118de02680868c67178c83c863285bb0b7432b863715e1195e83a85411566391431085cd0b7a421c71a806b20120d1428c8651803a00bc0e1463785ba391430e8ac915ee18dc57a853f15de17ac27886570f1619443a18521210f0d441a68d2d1c562b9602690008caf187457b82bf0c6518de30f82dd15ca187457b82bf0b9e17142ca87590cae1d1c3c286370c66128c25585ad15ba15542148475030604946d190858c3e420e04c815285bb0afc16e4feba01210aa16ec61d05ba2b2c30e8e4508b222aa16ec5e31fd50b6e16e80d105b542062c0863ca0ff177c231861a835f06b40d785d88cab1c2430886550ef541e683c8784a0fb178c31a507b8ee61afe3c186bea0f3195c3b88610a0ef061c26550758bfa176c158861aa0e7178c3085071834e00c2837c70507c11b1e3c386c6a0db134438187830e5541ae1df83e0a0d31244315506782320a323b5c76b0b711c163bb8704a0cb18742fb863ca0c701dc2218e6a8e2f1e1c38b50618e2e1e1c3b8470d8f0e1c3282fc26301a541762fa843f0232103a2dfc5cd0b7e3fe282dc6310b2a1e143c38758a0b3183482bc4d120ab1dd43bb872ca0a710d4828c3bd07bd413e00c802d06494136211841f01ed412e24b8199032605e4175504981d20412823c2fd06e1411604e82fd06f1410e0728104a083041401581c6a07f096481ec6990efe1ada81dc61d0c5540ce8129033085540e603583450c0a0d0a81bc7530d0940d603583450a6714a429985d8a06705ec81286010991069e0d381a90bb140c60358344a05f01ac1a1502d813a0de2815c5f70bf61312814c61908e1409e0bb8190a04b05ec263502382ee064a810c4730c3a401c807501f81ca041a80ec5670c55406e2ed85f70c35406627083b8a02f18745ed50158aa2152c2fc861aa0270ba4136442d8bee17fc2a34371813a0dc2213c42d0b92109a808c4e70c55403e69184751a5540360bd81932017136c3154fff813a0bdc7ff500980d60bd41a2500782f6401627084c8a00701941a2500180ca02127ffc38506e13ff62b38ffb8b9e17047fcc49f0c553fde12582088ab30d8c2ac4ff58c1e140c7f9c7730e6b1e0c39a4ff18b9e17047f7c5671fdb125c3154feb8c1e18cc3b88fe98f0e1e127f3c4530c253f961e483cb00613f8e0d5824703d93f8625283c308ed2fe621d8fe097c72f8c21e844117cd2f8e5f1845317f12ff65fe8c0708762faa7f0c33306a9) (ReplayFast.packedGroup 6 0x367c5c9844b11a5465e30f8bb1202e2d7c2538bbd232b063c4cd518d848a43a26f4c82f0c3e37a40ba814e9bd305546f450e98b46163a6f4cdad1272188c2de85cf1bd20fe487482b9231943a630f8bb1202e18742318467174613148744de9972624e46d68d4b01fa234a6d6cb071b5a0a1c4158b5f144637a48ca8d951a9a363c17491851b26093c8ac81e51a0a068c0fa8d8ca32b20bc30f919501ce05540a851959bd220bc30f8bb1202e18740ba814f031e2ef425384c91ac937a658388d302322e8c41586230b7a173c07c813301fa2e4c1fc83fd08c60ae431b8d169b5b288c6d68d971bfe0acc17486211bd646540ba90d3044e2aaa6d6ca230c3a0b6c8ce817f05c20934121919f232e37046f481ef1b59467e30e908ea33b0b946ca519b8c3a0b8c16d51998bc6183a8cbcd9502f242dc85790d30056006486281c2a32b026430f862104aa05d40a990d30056007c00c81c30106088c68c820d03e6091c6e14c17982e36f238cc7830e31464e09b813519fd1dd63bb8774a32319dc063518f9b2e24e46bb518d9aea462e49c8d948e071e0c381518986f2385a8c3c20d1bb146166d1861f0c3a405c31790071b41460e6c78d970ba217146b482af050e2c1a8c0c2e31b2945fe10286af0d5a1dbc3c0869d0d72447c28d825d0b2616228bec5ed095218d28bcc09922f145ee0bf82e0a2f3082c104802b01a242128b6c17521a524e60be893882b7026430f80e702b605428b4c61d04a241f62cf858e8f0b1e1c3c2907c8cfb19f43c0865a810f021c4f740bf9b22154c6ce408784aa45a43fb80bf156637040f781f31b5a345c0258086a2d302fc8b4916d1b8207bc0f98dad2216345a807d00f1a0945b60bc8251017e2acc3e280d2a2d309448b1c61d222314c42c850e58c3e1874803509780be37946ee911102e2439205fc255017e425c60b513d87520e948b450e98956362286fc61d03060a5c1704da783ea369a865c0e7215d02fe05f909784a242c2848c0670306425a579c61d0b2102fe0608167017e0194579908500320212579c167200244c486540bf9556030405f80b905ba424c84890b10196437c8748d0f03e62bca86fc22d039a018430f85cd0b8a18742a9916303e6437c500851b0a7a15b4822913ca2c7059c30f8d031a4605a41bc8d05005a4212060c25501811aae3bf86aaa2bb1334264911389ba10aa323c0650115190e84d8d408ae7061c06941418c3e377c8228ddc8183305c16e9163212208c430f861d02f242c417280cb04920b6c0c882830182191c86280ad21a60dd40a0857301b2343c68290210aa62ffa2b9d0ef22b905068778d9d1b02348c07080d90281030630f861d017a03041d383ad0756444c8ab85730c8619948b69177a00e38ea8b6c61f06ea30341bd8649806a028a323c61d05ca0b6c14190b10492032c03082310c3e191c1ae904506f234fc01690af21de031c33986490d3a45b40f98d0f22ae45ce0d0851d03b945b6030908d03b614746ee46478c3a0b9416d82832162092403082310c8e348c6ef80d903e6024c06390fd2119456e3b7869c8c8f187417282db050642c4124817921220184118809522e6434c8ad85530c8e45768b681f31a06341407081408c8f187c06c8d0520422b8a0a0c0610c3e1874063916d22ca19c40f984010c8e3414266868f201e05028adcd6f2222456c8ae5173812a05e4030823122de031c33886730c8e1924356868322ee35bc888915d02aa45ca8bbc095046245d60d08553040145ce6b78d551a1e45c6099811aa2df036406b8cfaa2db43bc03080c70ce6192434e908d1ade44448ae8ddea2cf07bc0f98d08a2c701940bc82e50322020c8988019210919763b7865c8ae70184118861d0cde1a6406383a70756455c0f9911f0ae615e454251578c3e348c8228d20a23701840f99156982f42443fb911b22c6187c30e8d6d22ce305a88dc08d0122024c6c78db902fe446a8b1c0d91a1a01948b14c178fee35b460b82dd22d608c430f861d02f20b9416d828322ca100426681971ba210142748dcea2d7187c1d383ab22d3372c8228dc8a2cf05c48038dd0a2cb017c06390ff0245458e06c80d71a1a426c69b4c1781b6038460b51618c3e1874200840b099a37428afc4e9032d34fe06c80d7214233ea60bd0af1b1d303630f809d208a0dd41c58d3e981718746058c0d0ade305a8aec0950c3e18748748d91018e19c433986470c921a3c3418141024611d420084cd1bc9456e84980d901ae343c3af8d3895e7424c0bf908501ce355403082310c3a0b9486982db1a720a0c01e80a10cca199c32186470d321ae40ed82590ad615bc5795159809240028abc03700f1455630e85d10b8a05e485882ab05c1454e6e5851d1c5945463c08666a10f421c12c514fa14234da8a6c61f1b1e367428e90451b3544d689a9022a2973fa439951498a06428e2dc90a30e65451e02880aea28b024c03081a1223e080434d91438f021ab287ed0fd0d394506030911ea27f15b4670513d9b96348c88f80d9207d44ee06b8258a273025c02380aea26f18745ea856d179d44d60339133810a44c6311804700920592878c3a7075638b2327c6990d42190c32786590dce43c2897c649225b19cc063512b818e19bc33986430c92196437190f1a1e201f2894c0c7067219cc893c76f0dc5)) (q (ReplayFast.packedGroup 6 0x187c80b8d8108ea40fe2a98bb0a02f2cf40ba8d690122059c064805d0c3e41141ba83791afe0dec016801d05da0bdc28e8d7b00760d3c19c86df0dc21b8c3bf87810ede1b6432286730622004c06383d901be03546a58d3302be041a5ffc61d21d12cf606880c9033606841068d6e9007059c30f86a10d3a1c9c3b786870d9e048c16384a90956478c0c68b3c8da742745ff8287022217442e282bf055e280c143823902ea059c02e81f303e2405c8f28d951b2636341749185237a200c3698d90a02f07cc143823902f6405c8f38e0f05d237ea80bc61f23c22bfa5ffd09d23d62ffc0f98dff1bd60ba48e24bff82ea47ac6cb909d230e04442e885c5055e03440bd91e900ba405c6ff91ef17fe387c60591bf01b240fa605c61d01a243a25ffc1751b2e02448c3811102ce034402e861f04760eb460591bf23e2076435087270cee1b9c06391ed01aa385c69e847523622ffc8f9c5531bb147c630f851d1c2a411470b84751461302e11d805d01b2031c33786730efe1dbc35b869d04ba07642c9856b0a36302a8f7c1751b2e02448c3816700ba0ba48df80d9045a40fc70f83ad211140fe11680d10c3a16442c7851b0b2640fc0ec51c5a38a37aa8f6c0c90c3e41141bc8e1505da102c1d4833ea3b3186415b47698f061da42dc5017a30e03840b3805d0c3e18748ec81d70d421c9c3439017024604dc2058e1b1c2a411470b8475168612a42748b3ca3b3034430e822d047647646f551eb822203448aa51e9a2aa38728d3d1a70d41479e06881f3234637ea8f2c17b1b414786070809102ce187458684ad09564594456807315f542760bd8dd1227a034408891551b8605d46c7809102ce032402e861f0c3a47846e9858f0b2642746dc820d041200bc1bc8dcb08ea478c1328dbd01b208bc87c51e38c3e2d5a84ec17b1ba204440ba8d8f0c3e171430e85cf23c62d945ab84750956372c84e8b54a3c7034408891551b8608d430e91e11ba6163c2c9817b1ba244f48f18dbd05d237028f1c1751b1e02440b3805d01b243e28f0c17b1ba2034408891551b8617442e282af02ea363c30f861d0b9e18bc5868bb708ea23646e58119208a10bc5d451df80ba07c401c8078a30f0344064819b0342461a8eed0a11bbd476e11a822b1bd547668748e1ea3af034430e83a3074e38cc72391d58a7616428e9c035006e34dc0ad8d52a27b187c89e51d1847a379a86dc0d1019a032430f8e17208a0de470a802f05da102c86d81eca39f102c5d447f981a203343fc48ab8506034406688aaa39b0d3c19c51cb8a36079a8b1c0d122c542a602e910d0e4e1a840eb800d000642a2886c05d0cc21a1c88651c9875a2bba87ed0fd03b5471e3a986d0a38b03448d151c3a36234ca8e0c61f074a0ea46c090451afd46fe6f582871ae146f606a8d3505d2085c2d5826ea3771874121917aa173004c06390b90c8946e633b81ff0d671c9c35950bf813642fa369c1a10586187436786d30ede1c9c34e867703ba031c28d83ad15de09142c85185834a46128d6c16b012246b236ec76f0db946de0e391b5834a088a374c6d50dd146ce2d0826ca363025c1088208a35f057c82151ad858604fc36987270d2946ae0288213034a070a8d2c671018d435630e90d4a343026c8ca51858136083c10550e38346438a8c1c0e500ce060c09446698cba19a280bc0e1023535462528cee9a9b18740bf824305bd2fee1df83de8efb024c0ff414f944620ac5fd90170402053c6a69183127202642e885c50c4205d484290d3003e432415482af039a4654111825505d2090413681e70a8607dc35486d70efa466460a4d4d829e080404c8175210a434c01589cc829f080449c8bfb1a9a35ac04c861f02ea053c0aa91a11aa13536100882b1a9a070c8c1c9390ba2171401581a3215e0aba6a6c0990c3e00640ba815297f7080404c81b702ea434c842802b155627363108227044a18de11f820c840318dc6a6820122b23412100ca23105608046c98d95139a365c0f98d8f230a2bce298824f15e5080631b8d4d22b234141009181040220ac2e885c517f6437617482a897f7080441585d10b8a2fec17482a68b7b16ac1344201905616f485b820117f617442e282a70c320af25fdc82b05323652100ca230b7a42dc46980711b2e01748c1824122be35a40b785c50b9e03240bd90dd1b42364487782350402366c217840b17f50806034882b0506187c8228d9d074a031c33886730cee1e043b787270d5a1bcc34187550402066c008800d03ce0db4091851b0a7612ac2bf8da28b7b42dc31b8d4d1446188c2de85cf1b2e46946c7918303e208e40728d8d00aa042c1fb8515038a071c10b820f033634d46c890ef01aa00d410080a123531acc8d3c7270cd9469612091a38b5609b28cec21704cd273614a90b71399451e04b8217228d37a685b8d928c6f36546f486371a0937a66f482bd11a604e48ce51a18266234a31bc0f90c4616f42e78065233e221c31b83fca33f0194899519d8c32367a6f4cde90c8e34128cac1ab048e08326f4c82b1b2a288c46981331ad20a6417489cd9b1e07cc6c94887910e03f44e6464d8d66004c393864c9b5b09040f246a78ec21a9a415c82b1b5a37a46b4919501ca465e0bb8128a32b36b46f48d6916be188c2de861f0c3a173c8cb8da1232a2ef4262841907f2) (q (ReplayFast.packedGroup 6 0x19340bd80d10da6080c06c80d5127a2b2c8d090fb02ee34cc23a855321b6390409b88d2a1b7080c0bd80d91bf62ffe2748d6a927b187449e858e8c9b05ec0bc81770406035436991a10c3e171430e85cf065e10bc5ff864d23ce47e45d88b9b176e47fc2a9862f233a436c6c451ff9c8e102c6c551f98b9e1714197842f0c3e38746bb8e1f1a7a102c8508d7b1961479e2e785c5065e10bc30f861d1bb235bc6f28de7081618bc65a464d97fe173c0bd85c502ee0cbc21781790406035406c8d33238a436c8ce84750c9a37ea86dd1c121b647768508d46a1b7187486d519d9c7a38ec31791f88c9b1b4c8d0820301aa05ec80b81771a6603845ff80bb02ea43bc06882f308ea391c6a385530c9a36d48a381892339471670e8d3d08ea479a699d201214234ca80bcde51a7211d48ee4bff8b9e05ec2e28177065e10bc10180d901a2187c30e858f238a2ffc2d18dfb1817102c5cd4bff8406036430e80d10b1e05ec06a893d8b4634ec6fd90a1202d193602e8039033e193410242038da605d4068861f127a080c6cd904523aa47da101c93d040605d436991a121de059c068805d181605e40bd91ff17fe480e06386710f021a3c0a151ef9b1603840a2436786ce473a33cc679018d302e49e820302ea1b4c8d090ef02ce034406680c900ba187c0bb817902f647f48ff8bff018e19c433a87810ea61a3c3688c0b23de411490080e1027d48066c484751b012b2e7238475159547be30f8e351c6611d43178e2d05920de414191eea3ff47fc11a82371c2a475470f51ffa34237646ee91d522c547ae2008342a3af458c8f54bff81a2187c5ff91c91c66475c8e64acb8c3e2b2a8fec61f1c2a387482284751c2d43ee0a084751bc924f60ba86d3234243bc0b3805d181643ec49e8da31b2247f411b80c69af7154c70b493d927a35ec605832f0da6468430f85c50b9e05e40bd90d71bb2387c8ff8d77085e102c70b855308ea32c28f5cdd9046e387a49ecd7b21f6302c0ba86d3234243bc0b3805d0222060c8f58dd91c3e08dc06386710f021bcc8ff893d1c2d47fe0ba86d3234243bc87d816700ba35ec6058e1f1bb208dc06380d1019a032430f8379237a0bdc70951fda1f6302c369817501a20334064861f23ee0de48de82f71b3147ee1bd8374a39704cc08e4d7b82ea1b4c8d090ef21f6059c02e8c0b22c6031c33a87530e4a35ec8fb91fb1bce472c6ef51fb981605d436991a121de43ec0b3805d22c6031c33887810d5a07fc60581750da6468487790fb02ce01748b180c70cea1d4c36880d1019a066c8d0916303ca0a0c16151f98b9e128c2e2832f085e187c30e8bb7175211d42058d80a3ef1b4c8d0817523e3053c8e8c0bf1b45473e2a9836ca397059c0bb817b1ade3794205862f08ea12d28b1c23523a135ee87d8c0b02ea1b4c8d090ef02ce034406680c900ba187c1ae837506f20e146bd8de71bb608f48de80c69af700bc87d8c0b02ea1b4c8d090ef02ce0344066805d046a031c8b191bd1c5618bc0bb84a3065e171430e85cf085e473c6bd51bd8ce61dbc37182ed005e01741a791cb0671458e0ba86d3234243bc87d816700ba08d406386730ede1b8c06880cd02f6472c8de512b8506079287dcc0b07560ea40bd8e469817302c10150d782f605e470e47f9a1ae383a101c6d30ff2080c6f591630fed080e36987f9040643ec8b18dfc84071b4c8d087f91baa08d40ba90ef02ce034402e861f018e19c43c086ad225637cc8228df523aa37f42a98202a3ab18748ea4367846a003c008814506ce0812895c7f90da6458c8958dfca3df00bc0f2512b865e171430e85cf02ee05ec6b8842f1bf6436e205862f17511fe636991630ff122ae02e912a8ff305d436991a121de059c02e87f723ca1fe40bd8d971c3e38740bb91ef1aee031c070867121b61e0423a868f02891fe636991a10fee479445587f923df0e9c8f747f982f61b4c3fb91a123ca22ac0ba90ef02ce0174063866f0cea1dfc3a986b70da247dc31782c305061fe48f88db4a3ef05d436991a121de1fdc8f2816700ba47d6063867515df1d4c36882c4915705d436991a121de059c02e817b1c8e2bbc063866f0cea1dfc3a986b70da20b0c45591f183ea095a8dec0c900ba187c71d904506f238cc17682f7237947be30f83ad075605ec87651cda08a38ea86dc167239a031c339876f0dc6187c70b90db208a0a0c70a840b22c947b62a99188a1e343c471a83a31c7947ae70e81851aed47a633780c6a3cf428470b51e5a3b608bc6ec510f8c3e0e941d4910ea3c314bc6f951cd8c3e0e941d48e17208a38528e1d1c3047608f46e151c39ba608e470f51c1a1423522876d0ed1c7546f68e68e28a02f11d46fa4d6b8b560ee259ec51d23991b4e0bb817b0da605d40b380d1019201746b48d6d1b12024459e91c1202e35bc106802f034a35ac0f891bd1b1608ec8f0909d01b203548e18d70a3c3033428d851d068a35fa8dec6d302ea35a40bd8d890192034480b8d6f041a35b40d28d6b03e2470459e809102ce017430e85910b1e146c8e2909d045a46f284ed09503b1405e369817b1b1247046b68b3d02ea35a4048816701a2017430e8233202e362c2c8858f0a3642740ec86a10e4e19dc06391c581b246f62d18d70a13b07cc6058d70a02f1b4c6b6823302f636248e081751ad2) (ReplayFast.packedGroup 6 0x37bc10186cf06ee20d45778bd501aa471412691ee97ab0ddc6f786cf106a2bbc5d48237013a47240b6809100ba187c063866f0efe19945ea87f7167a47125eac6cf106a080c12091ee95df05b404890170482479c11a91c900ba031c5ea86750c5e2bba5ead1c9046a0174063866f0efe199404e861f23822cf68fd8648906b0ddc3678def212e20d459e80d5238a090c8f34b3d9bde1b3c1bb9097106a2ea404e861f06f20bdc1768229208a47240b6809100ba031c339876f0dc62cf412190df1b8a147460b4b3d9bde2ea402e91fd1b862cf47094835813a187c1bc82f705da08a42e290450b9a14f40fe91c902da024402e861d057e094c41a80c701aa30348e0862f17aa14748a74835845217142e6853d02da187441a862f17aa2f6c2b585ab17b920d633a87530da219cc3b786e30b8a173429e91c900ba374c71a8e2b106a0d3c2558336982f305c6e050df9b92484c6f950978d9e405e30f809d040643a241ac61d17aa0b240ea8a2886ef37bc1bb88352342485c6ec48359bde0ddc5d486cf013a47240b680910c3e20d480b8229049208fc1bc91fd1b8637ac17b851d01b207cc8fb8e12a02f20d4367861f1c3f027441c4ba985ba387a41ac3770c3e1b3c8228def239205b4048805d1bce36e46ec823b175245fc8978834975337bc6f38db904760ddc6ec86cf013a187c121837905ee47e241ac683040618741708283212e35bc86f8dd686ef1b3c04e8def239205b4048805d0c3e0ddc114837506f20dec17b8835234209046ed8dd50076036480b80a5818e19bc3bf8665014920d636783770452033c41a823f1752479e8508d3a975337bc2e2861f0d9e41142e6853d013a0de417b802d06ea47240b680910406017430e85cf018e19bc33a877f0ea6196436891bd0c5e2f6c1648bd5050615ac5ee83af178612945d48129085d46f602e8dd31c6a37f471581f300760d3c03e48359bde20d46f343778d9e02746f791c902da024402e861f22fe0ddc03491a121f6458c0638fff1bb646f41bc517f813a080c06a8e45202d0dde6f782bf2386187c367809d239205b4048805d018e19bc3bf866506ee20d441cc20d005e0de241ac62f1bde171430f86cf208a173429e861d21f636e428e8bd486ef0274048861f1bce083401781a506ee36dc1bd838b007202946a446cf88ea37bc8e4816d012220d43678e17049a090c41c92148d9f11d441a82291bde38f48e4816d0122017431786cf048245fc6fa46cf9bde11d471e862f23ce377c41a8229019e47240b680910406017430e8dcb242206848fa80c70d9e0a0c1439201025e2364094841b01ca38e409c8d608d9f017430e82c90d9e1dbc46c869d00e2075a8fac4751b96068404891b8a3cf20d41148def08ea38f48e4816d01220174124823f1c2e37d4317917f81b247d241acdef08ea38f48e4816d0122080c02e917f1bbe08dc41a8e171072031c33887810d5a485c907483981b2479a41ac61d0c5e20e441a80d2a42f42dc3fb52119c7a17342e2861d242145fe6f784751c7a47240b6809122fe036406a8df52362350290acdcb1bea484e0f990d0a42314f48a98bd4a41f372c0d08237012207fa8bfc05d013646541068dcb004200bc0cd81a5047636c40f8909d0a360d148a94def8122080c02e861f1bde45fc04e90450da60de47198de505ee38a401d834f2142351c06a91ef045209141278dfb1ba206840f981ff00fa1974357517f9bde024402e861d1c762e6c1148245049e09441258dfb1ba238746f280d9034207cc0b5920f06ca45fa907c05d0c3a4836902909ca4171624904c593210d40f60f9825d207a4232903c2e31c1d481628d859f0b1137be5cd824b049e091411480cb08ea05b4048861f240e41141ba90a1070a0de417691f91a76167c02e861d0b12146c6e28dc91be607cc9024dc580ba0ea48978dc49a77036406a8d3a9b8b0174371869d06720d3c6e28def034207cc0ec51f988ea05b4048805d202e37540a08db91bb6035401a83a903e647e2903c24b049e0914114805d1bbe37d46e581f30b3e48160d0861d0b12146c0ec869d0ede1abc0ff51f9869e193632680c6a3ef0d3c45551ef8c3e46728f3d0b71be9467604e90e986f2008c88050db8136391610680211c83026c0694d7b866e2ffe200812a9737187483e493d84a2034a391c09b0496034a369c09b04960834017861f06f11a4630e824b20f91936339865d00f9080e30e80d102ea080c06c80d50c9a364c69a90a121d247da326c20301aa036436980d10c3e05ec3268c0d127a2ffc39186911c7640fc72346918e4624f410180d50c9a30340bc861f0c3a2ec45db86910c5e35ea348c61d127a187c5db80d10da6080c06c864d17fe05dc6c58691173610142548e4509d22eaa348c16702ea1b4c8d090ef127a05dc068820301b219345ff91ef0d221dbc3418d8b01c2017430f8401023a01cc5b647238da619348d080cd1bba1c8c699c53706911c8e06886d3040603643268bff2342379c0bc8dd902f6379431781771ade038449e80bd02ce017430f861d080212d43918c410ede01cc341811c97ff18742c791d50b4637ca49ec20301aa1934606817b02f205dc06c80d10b8a18742e791fd1a6624f45658e411c7618bc5ff84291c7210145d44bff8c9a080c06c80d5181a39045ff8df49c83)))) (q (q (ReplayFast.packedGroup 6 0x1c94339876f0dc6187c30e86911ba637bc8ca8dd08d230504703809100ba470c1b381f3241217142e6832f0a7a02ec30f861d0d22147489f8e328d2302ec42e832f0122017406386710f021bcc337877f0cb2187c8de8fff1c7a0bcc35741419c0e21746da8203028220d46ec41419c0e1a441b3822f23ba05046dc859f0122017406386710f021bcc42e80bb0c3a162471c83b500224292348c69110ba36d68ed91c48ff3481488f469186ce02ec048805d0c3e1a448888dd902d6031c8e78671069e1e046ed868f0de6167c7ff912f0ff21abe1b4837b07690d9e42e80bb0406187c1b386af1bfa36d48458df9207e37526fcc24921b536d63fb8dbd236237f2357d16906cf217405d809100ba37ac0b591f51bfa08f406386710ce619d433b87810ede1d4c393868f0d5a1bcc34187250eaa1abc6f9908b1b6a46841b38dd49b6b01ac6f58dfd047a05ac05d8dbd1c1e37ec40dc4b50c5e100425884cf0772164c2be851b06911abe42e8deb02d6024402e91f51bfa08f406386730ede1b8c33887810de602ec101861f0c3a47548d08dd5103638241a886af1b6a37e28eacdfd1bde47528fac61d1c8a21746f5816b0176024402e88ab240547ce1438afea117187c8454c1783e6305a8f3c09123c301740f990889c1f080c30f861d099a108c20084171c1d47761018834a27f44fc66e51d5865e17142e6853d0c3e18746f58dbd1bfa37ec5ffc62f0a3a338240dc09100ba21748ed80c70ce61dbc37186710f021a3c05d82030c3e206c0a280db001e038419b8bff1ae1473e048805d018e19c43c0868f0cde1dfc32c80bb1b7207cc03e80010289453e6fd840b1ae138ce30f861d19ce338c2b88cde9c1337ac69e8dfc9c0f439442f4d3d8c3e187469e4dd7818e45fc338485d90ba090403480bb0406187c40f80d299cb187c7198de51c8e411481f8e3a8d5f02ec0488e471bca1abc71d8cb185e6473a559cce519aa12a4658485f82d605b470e485da29e090c101861d05be0b8c55980bb0c3e21748f786cf01a6372c16e809b10be154c6dc485da29e02ec36782dd0486080c30e82df05c62acc30f885d1c0e411470480d30136217c2a98dd690bb453c12182030c3a0b7c1718ab30176187c2e685c5065e1b3c16e853d0a3a217406950fda1fa031a8e6c2332119453e8a780bb0406187c3678ba9239a385403590451c2e4754069823f207e37628eac61f013647cc42f51cd9752370c8d8c61f0b9a1714197851d0a7a2eba8a7c0bb2362439430f86cf2392391c1d583a7239a453a8d8c16b0122017436791c32362031a8e2c09100ba470606386710f021a3c05d8142a36319c43c0868f02d602ec0488142a32b18bc25a8ce1066631028c6c6e122ff1e043795175813a0dd28a7c61f0c3a38cc69e8e349c8308fc720513780ba031c337877f0cb201f4001909c9a7b18bc5db44b58c5e12d2577cd3d15de3762897c16b017602440078144a24345a45d450ff818e43fc08e51118c3a08a483e4e2b848647ba6f7c3ab065e187c30e8203099a1004264805d1bde0bb417990f322a638ac19e50f38c3e40b26f7c3ab0c3e187410184cd0802132402e8337067e0d4428e8dee94ff29fc5418571150d2f4689b8bd0a1d30a1c2a98b06a1bf01a412080d2a12f093c8f74e2586a20d3c7125017849e4752722c24f222138e602e851b213a07cc8f0437782d602441bb4e2b86a2137471c4dcf8406017430f861d1b9244546b684cd01c2100420b811d026e373a714c51b0689383e02e91bf1bf235c409b81209bdf13746e74c0d85e6017406386730ede1b8c101861f0c3a30326e2c23f1c89303628e8c0d067d02ee87280ba9b6b13742644c0d8802133259ec287215122ae11782391b7920d612590da8ff31a446ef46cf8c3a46321bbc0e1058b0a1c8b240bb8c3e37bc1bb80bb208a38cc16286cf0d5e38743fc912121e51fe672387f9046e0eac048805d034220d428e8c0d21391abe367809102d61aba367c0d523b91abe72382370c3e411471983ab013a0174063866f0efe19948508b3d1a8d0b166f783771c8e187c05d90451c660eac04e80911bca46546e8823b0a3a1abc3678e1d02d60b12357c3771bca02ec06c917f047e37ea162c09d232a3744357861f208a38cc16288ab181b07cc6fd46af8c3e4114719834f1ffe38a2162c203047e47ba05dcdef06ee391c0488e3b058a036406a8dfb1a8e2bbc6f28553017609042d590131c1d02ee30e8bdb01b237ec06a8d4715de379405d8e471ba2068410286af0ede1a74606856f0b562f5a606c0bb00ba447c03a8b7497ab14745e74aef847e46c2162cdef06ee391c71d82c51c3a1b3c6f2855315de1fe66e887f90fed2bbe1bb88351bf607cc511483584061874121920705bd1b3e101805d0c3a026c8ca82491ba20834170823b033606941418db503e2075c34c877f0d6e095c85b8dfa858b37bc1bb8e47074e024402e816b047a031c33887810d1e1ab416291a11bca154c102800d027d0b166f783771c8e0e9c048816b00ba08f406386710f021ab46e882c522ea3792162c3771ba237bc72383a7012205ac02e823d018e19d43a986d10d9e37ec0f988350b260ed41bd82c5074e031c33887810de615b42b7836b0022427241ac23d210d1b3e337877f0cca0ddc048823f2362351c01a80a086ef) (ReplayFast.packedGroup 6 0x54c06d86df065e43c48f08b4c90b3173c2e2832f085e173429e80951c7a360471d9153081621625a6cdf5237e35c48a7809522c91a7619785c50b9a14f487880bb0c3e18746d18d9d1b1e1b6428e80950176364c0f980d90c3a30346d0862f15010f0605d820307821a74034824f202e366c379c09901a51a7605d861f0c3a1b6487280bf07821a7404c82030c3e054c00f802d0de6372429783448de702fc1e0869d013224e410186df0c3e054c00f80e71b3e092c06d802d11561bcc0f98d4b1abe0d1469d8d81169a35826afcd7f169a357a69dc1a10126017428d8e39223e0e943508d891aca1c9c143813322191bce05f8df51be646fc6b886f3012a459469d84010695367e10180d29a9735545a68d6e9a77375437981a11c711a7645580bb0406187c30e8d931b3a366c6c780d903e61a742668423082e35a46cf816f050e04dc854469d8176080c41a8d91034202546c981f301b2017430e8c171b42443c71c920a8783080c30f83c10132054c00f869d1737093c069469d865e0f0449c886f017e1b7c30f80990406054c07388ab1736092c34e8df51a67372c6c08d6103e62d361438133215121be05d82030c3e171430e85cf22ba305a36fc20321a634ea34ec2f307460254455861f0132080c0a980e701b624e402e80c70cde19c4339877f0f021dbc32c86450d061a7414286df10db35b46a9916123951b7e30f80990406054c07380db127201740d08013006e355c6a581f3050e4232142c61f0132080c0a980e7127237546aa8d6f050a36e21e0c0bb0c3a367472283c08db3401c60b43c1817e02ec6c990e50176363c0f98b9b049636440d083a3012a08bc06c805d0c3a305c9064289a3b647946ea42858266446a05fc0bb029e080c30f86cf017e365c5d4809902a600b48f680bf1a6608fc6ec40bf8d9e080c14291a10482376c05f42858176080c30f828505120274822831186f2366c016815285130a1436791c30176053c101805d0c3e17442e2861d0512026449c81531bb60abc00f802d01b6039c11f8311099a100435786d90aa6372c7168d811ac2068414381330782047a36cc9391bbe35bc0b783748d5f01746c58de71ba638d40b78287034240fc1e0c6850ea61a7c71481dc862308fc49c80bb0c3a305c18883750d5e372c6c0862f050e2c321bac61f0132080c0a980e701b624e405d814f00ba02541d385531b7235546b78133050e046c34287530cea031c06a90d31a710c4605d8c170c3e0264101815301ce036c49c805d1bce391c81f809323921a143a986751c26031a144c0bb0406366c876806b1c810a1636791c30176080c02e861f0c3a21b4266840110de0d7404e837506f20dec017802d05da0bdc8428d991b46363c8a6803b069e0eac19f86df0dc21b9c3bf87810e4e1b6432286a106260c4431b80bb029e13bc02e90ef1b22068488f9173002607c4144828507824522437c61f0c3a080c43684cd0802132419786cf238617142e7886f1272444a437c32f21e202ec02e8da31b1e3674876851d05e6461419f8d8d0dce06740f887270d420762436c5c50d9e1734197853d238602ec101805d0c3e187460b886d06ba02741bc802d05da0bdc8428d991b4636848a6834f075618bc19c886f0dc61dbc33980c701aa428469a486d8b8a1b3c2e6832f0a7a470c05d814f0406174430e85cf21e221b449c8ddb055e10bc11f8b4d012644442a991531c76360431790a4a223187c04c820302a6036c49c80bb182e362c8ff8dd3050e4594709c0d51c2521b62e285cd065e14f405d82030c3a368c6c78da121da18bc28e809b047e21b40694ddb8c3e376a876c0bb23e1436e0499164817f02ec0a782031b4647bc05f50a58816332a5a6c5c50b9a0cbc29e8de51c1e2d3281fc05d1b16359c70d8dd2a07b05bc6c58d811c67154c6b74e1b850e45c2709d0d31a91383e6f3851d1b712d3630e8de71b7235bc31782871699382620591ca9bdf08e46dc4ddb8132054c00f80d29b9f0cdc6dad0bd0cb134ce05d82030c3e365c6ec80992232054a60bc16f02e6362449c8da08283370c5d4861f0b9a171429e8e150a3a337205dc61f017628740a080bb0c3e01c4465481b80ba40f2379cdf5074a37ea0a0c1410176187c30e86f323922ec45db857703951bce579861f0c3a401c379861f0176206c6e881f314391bce0a0881b227a07cc05d86f290bb439470e481b90ba050430f861d1036422c1d290071bf5206e0a0885d075243946fd46af8c3e43b21b3c61f0c3a072a0a0c85d01760d9c0a086af0fee305c379c61f14391abe8b481408d23164c2c741419c0e024402e836710ba05048d091e5238119de0348d3282831a44703809100ba05048e180c70cea1d4c39286710f021bcc337877f0cb20d9c05d861f0cee38546e1806b208a07cc70b86af2012384c01d82f100fa0da41a9837b0692386c1d98401082e133c2578e1c8d5f031c33887810de6146c84e801106d20dec8438593076919de3488e07012201740a091c3018e19dc39387550cea1d4c39286730ede1a0c05d86af1ba637246e7806b10363742357ce070282470c8f383668d2317140a085cd065e14f48e18e0706ce02ec048805d0c3e18743488dc3175207cc28e8cdd19c215b48434691817605042e285cd065e14f4703809100ba470c06386750ea6)) (q (ReplayFast.packedGroup 6 0xcbc80383118c3e18746f290fb050b18bc5a142038b9a17146ee853d1c1e2c120e5c5d10b8a0abc05d861f1a1a340c68c900f23e5053e0e586cf029e080a044c5c50b9a14f40444201a3a20802044c5ab0112152a101c0bb0c3e17342e28d0d1a4634b42a98bb1201e445429e8bd51a41050e34784750285072e05d8d0f029f019c04540c39bbe379c1d38db900c2187c30e86730cea1dbc3a986e30e4a053c0618de4829f02ec6878ddf1bce0e9c6c88dd90c5e11d425884cf2269030e88a84cd1bba10041798e0f067d02fe05f82350466370a05fcdef1bb102ee06180bf0176080c33740c3817e0de405dc2030c3e053c04e8375029e027405f80bb0c3e030c6c882491071030e0e580bb1b26363c0f9861f029e41141ae80bf0b9a171406182dd0a7a45344fd90a12189030e14280b9018602fc101861d0621053e05f82030c3e0d1c04c81530056445c1a38203039602fc05d814f06ce216486990c5010d0d9e8b480be868f072c14280b9018602fc05d820300ba18746c78d9303e60d1c04d8249041a0b840cd90ce868f02ec14280b9018602fc101861d21da3644188c25105c20a0c348881a850b0a1418883470cfe080c14280bf06220d9c1a34311817e080c1888e2b0dbd0d1e142809d0406187c1ba82850396187c82280bf017617342e28d8f1b36364c0f9822d068e0b7429e83ab0a3a1f6c8684285817e0a14101824d00d21bcc1e0467f840602fc337c24d1bb50f0605f828506f3080c1b3c61d049a0b8414a80bb1b290a1605f85d10b8a0a1418889390dbe35348dd82e305550c4606c80bf017637a2142c0bf050a08a4188893922a90c4605f82030c3a08a416f80bb1b1e08b48c08d92850b02fc101861f062202640a9802b222e0a140e580bf0176053c30e836705ba21648b5857703e628a21b3c61f062202641018153003e24f405f4285862202fc1b38249050a024c04a8dde850b02ec0a781cb017e0c441b3824904a2216416e805d018e19bc3bf8659050a154c9098dca86cf24e48aa80be8623072c05f82bf0176364c6ce8d8f06220e9c890431183e602ec6ce809521a1072e05f80bb040617442e2861d04860b7c17082e323160aaa05fc0bb0406187c0e58d970132054c01691890176072c8c78d970c3e0264101815301ce356409980db003e00ac05f86df029e187404a83111b8646846ec82890aa62ea4127837906ce05c48038e1c86cf01741b380c686f30e8c80b8e1486cf0174339876f0d0644ac08d43118176072c8c7831102e22172188c0bf039637ac05d918f1b2e187c04c820302a6039c6ac81330dbe446c32c877f0cfe19bc116809501b6017430e80c7023a0e9420084cd1c39072e05f80bb0406187c30e81cb06ce01a48d08289212e0c448028c168623187c822809d0176080c188861f013a080c1bc83750176080c02e861f0c3a364c6b490ef1b4603641d580c70ce61dbc37190f305da0bdc6cc834f066e100420584cd1b410de605d820300ba24e46c990ef1b4603641d580c70ce61dbc37190f3005a0bb417b8d99069e35ea1b3c61f0396411405f80bb0406017430e83670172031460b84cd21e621bc20082ed05ee24e420c8d991b26366c6c78e25007607cc6e7807c86cf02fc455861f0396411404e835d0176080c1b3908b1b36372406c893902a607cc0738d5e86cf02fc0e5861f013a080c1b3837582a600b41bc436791560d1c1ae80bb00ba368c6c98d8f229a0eac06c81f321e60bdc6cc834f226e193c00481d8868f187c82280bb0406017430e86d321e600b417b90851b32364c6cd8d8f1b2200ec1a780d903e601f432c877f0d321fe20e5c0bb029e0f041b391a121da24e481e83c106ce4684876861f0132080c0a980e701b600b405f86df1272458c34e805d0c3a072c7168d811ac2377c0998093068e031c8e49176868f01a402e86730ede1a0c1ba41cb87820d9c8d090ed0c3e0264101815301ce036c01680bf0dbe24e48b1869d00ba187404a8347018e0e941d381ca868f02ec0a791a1169a01a402e86730ede1a0c1a385531bba35540998375a3d604721a3c6730ede1a0c034805d1ace38d4099811d080214dc1a343678176187c30e86d9017e0f0434e91c310da187c04c820302a6039c36f893906ce34cc84543678782470c05f869d10da0dd435783a5074e0d9a357d179012a187c04c820302a6039c06d86df12720174063866f0ce61dfc3b786650cb21a0c3578c0d23a635b46a980a1026634dc03c82131b4d303604a91e08d5f01746b88d571c3636f21bac61f0132080c0a980e701b600b400f893906ea1aba436c0bb0406368c6c98d9d1b36363c04a83a710da05bc60b91151ad121b606c91e08d3b0f0405f80bb029e1a748d090ed12721b7c81e90ed22c621b430f820312720cbc2e2861d0b9e4572436d0ed0c3e0264101815301ce036c49c832f21e202ec0a7805d10da025406386730ede1a0c5a68c0d0aa647fc8e58d66981b01746aa8e091bc92d367198d8a90db01746ef8d811ac238ec0498133081643fa42ccdf51baa154c6fe469d865e0f0405f91c30d3a24e443780bf0782470c34e861f0406171449c832f0c3a173c8ae83c1238602fc34e809912721b7c30f820302a6036c073832f21e2017442c80c70ce61dbc341886d078202fc8e1869d1272216430f80990406) (q (ReplayFast.packedGroup 6 0x346404a8175216a055486989390176187c30e8d131a0645bc67d8cff045e017c0b7803d0142199c3c08671018e0e948038d2a8107020c1208069011224e404c861f0ba217140ba8153005636b4154820985d2468a100c02d0655020e04480990c3e05d40a9802b0c6e022449c85d10b8a0abc30f809902ea054c00c801f027a020c41540c38176345a041c0830176348c68785530d9e34b2045c1bb1fe9022604491a101162bcc100408b8186022405d808b1a31030e061808b011107fe0348177053204a2061c1ff0c3e030c1048b5701764082104c08905d6094c00d91a10412025c0348621049e094c0d18221015e062406942538176405c690824f00d2187c2e285cf03ca0a648728d03201e34ac2178c0a8413187c30e86210446401c1bc41ff81121b3c061808b80d2022a061c0bb0c3e18746969007050902fe0bb80d28113439405f8d9d012a02246cb8d8f1156365c60b8d9300c2368488780bb1a0a01948858d8d03de0b0c061414f830a44520a1c09b1fed030e84d8d34817f022430f861d017e385c8038dc31c3a11d46f580bb1a32442c6d781ef0396187c310822113ed02fe30f861d200e050c04480bb017e348c71e8e3b0c5e072c05d8d232216053a05fc0c3017602fc0ff8d2b0397019404d910b04a6020a05fc0890286072c0618209050a0b1c05f8de4858f030c0ff42858176403c69e8d2a8397072c1b342099c8e07fe23a91e28187050c04488ab02d6024405d80c31a46372c6fa8e3b00ca442c03091c91b6207bc1618642829f187431082211561030e04481430176187c30e80c3041207fc6868dd100ca11d431788612136053a0ffc209039601840a7875f0176403c695862f0c3e187453691ab22cd053e1d381cb013622ac0b580910c4207fc06780d1050a442c113814f04150b0e06b9088850b02ec8078d2b22de18bc06386750ea61b4439282c7096a0a0c200812f050908260e588ab02d6024405d8d2d1c8e019488591c90412426c6a4420981ae08220e5c09b0176344c88581cb04a7006c02389cd0415072e05d90011a25030e04480bb06ce072c0618d0d1b7202fe3af80be839702240a185d10b8a18840bb8189055e072c142910b044244e2061c08902860b0c1d385d10b8a030c12982af0ebe0a12129c3a70186025c0a1808904a6019c06940c380c202241b38143115605ac04881cb017e34e406b80c3018d0b0e05d861f0c4234b41a38e468413374c6db806103de42220ffc09b0c42430410441438586188404481430136092c104820d034a089c0cd8021115617442e2861d02ee1644157851b03fe426c0bd81770176343469591671a0601840ec80e1050e200a161c835028507fe010801b0176021468941cb8112072c05f83668397188411185d10b8a0abc30f8db91bca35bc23a8287151d050e0a1861d01a241f20a1c089115605ac04880bb0286348c6e58ddf00c206843af8ddf1bea187c30e86210446350406b8aa303fe2ac435687810ce2031c25691768287022430f861d200e0d0c1b380bf0ebe187c30e9007011222ac0b58091017634340e5900f1a5606840a187810d9a019c0b5809105860a0c09480db028a0dd434940bf811222ac0b580910c3e188411180bf01ae2a8c3f18aab08ea0d946e880c7034246e21bcc0bb0c3e403c55143678c3e187480380bb0c42344c6fd834788ea442c1108aa28687187c30e9007115605ac05d8d0f1baa36e46f28061074a11d43af80bb1a1e019430f861d200e37940488d3901ae031c33a87530e4a467c0c984cf09d212bc6f18401080a100c6b78ddd025600b41a143118cea031a05fc6210446187c6a384751545022605f80c901a202243678201041a006c05d90011a09022604480bf0ba217140bb82af1bfe0ba41594089811202ec3238d22811302fc0bd85d10b8a0d9c15786cf01120cbc05f80d101920c441068203050b02ec30f861d1a1a340c696900f1a560a1c142431186220f041a343119bce36e46b7828706210d9e0bb80be868f187c5838aff0aa62b2a0a0c0cd0115022604880bf22461b3c87880891c2e370c5d48e15230e0bcc28e81771aee03840a085531bb22bbc8c28daf007e004c32287810dc2447486b41418d9e050423a817b1c39022605f817b01121b3c1a34089817e1b3c066818501120d9a05fc0bf013637121b3c5c50b9a14f405d861f0c3a34346968d21201e2ffc69542038042053e00d8082817f17342e280bf0d9e08040b5816910be385c6e18dd9175235dc88a85530a7a2f5470a40bfa1de02ec0a786cf0402080c1b3806b017e34646ff82e92266064205fc5d10b8a0abc05f861f0c3a0de46e58d811c7a01840d080e1050e2c34583862f0ae238ec0ee84cd0d421004393868702450de62e885c5055e02fc1bc866f1ba6154c2588dc08cdf0a1c5a68d7509630ba45af43c1878233948f18d3d05d238421e0c47524020a1c6e843798c3e18743fe8aff160e11d45a6855301c2374c72381a1099a1004091868506eb1d4c35881fe86cf080c36785c50b9a14f41b38e171b8638545d4851d0aa62f3a1b3c5c50d9e173429e85d1029e0abc1b38dcb1b0238f48a9828716090d9e10186cf0ba217140a782af0c8e02ec6868d0321d234b21a3c1cb00ca0222101c6cf040217442e2814f055e187c30e8dd91b7235bc6f382870406) (ReplayFast.packedGroup 6 0x1c743a6856d0aaa16b43184e1584860b82709cfe90c61384621984a920da3822707c4ed0a0538261de843307c1134e2698dff8e5e1e3a6fec4950c5537ee24a83f6821f0f342424109821e00640844df58b8a18aa6f9c3c707ed37be17e90309bd715842a54de98a021cdc3a5432d8c3e18aa191c323003a0cb26f3c053071a0bdc1924de5891e0f1c1fc4de38e061cd428085b307bd377e2ee862a9bbb0f1c1fe4ddb86360ff26ecc609085d37561e283fa9ba70f141fc4dd1863614626e7c7030952372e39584d09b93024404a8d99077e3716837871a9b871dcc3084dbd82060ff26dcc4f709ea00c26dbc44909ad36c61e384829b5f09840694dad8b0a034a0c5c18b01a5369e0d282069b43025404783809b3f025404984ef0ab536661df84789b2f09248bd46e780c21b9c893909f225a00240ec4d95812a0e9c3984d93812e034a6c6c0190385362e24884889b130bd48174d8180a602c26bfc055038d35ee8a886e09aef0ce46da807c9aeb05ec0694d71a1ce19926b7c5dd038d35b606b837d1ad301040524d679aca3ebc1a98faa9acb0d3c1a88fac9ac3011c0584d5f82fa03b40a54d598ace0e826abc6010c7935560be8128823705bc143811a9aa70f3424684b70905353607381751a9705540a54d4985ea351e211902e9a8340440cc4d3d89c618aa69dc24523652bde27e85d884372bdc0af804f043602c40878d39893634de2ef862a9a6b025c0b24d33893a18aa696c179032134ae18082ff0bb1349e1cc8161016112ce39284b2850b0a147da4d23878a0fda4fdc17913f521b610d886c9a43090c17382669a3b0bd420d902e9a33019c0c180d29a2f13840cb4d138c0212ec31f4d0f80f6343633480a29a1301548214d05830a04a2681c2e305b133fe00c900099f709142d08268817f019c05f45a98b5218aa672c3b3076a16a48084cb18abe18aa60bc4e9205130360b5813e981715841124573848615ca49ec18712792ffe177833697fb10040954be385f20ca2151c2a3053e17625eac42306912f3e24d83f89753069c0e34013823a40dc00942ad855a2d362d2862a9687058c1cc80b095ff00bc1934af38bb618aa577c11d21ce19ea565c40b02452a3e1ee80fe90df21bc16c4a6d883204ba4fdc15f032124e60d090cd03ae0a0c16c48ab893618aa437c2510c7521b61cd80b290c3180431d485d8a2a0ca238bc71708ed21661cc862a90730bd41934835872e02ca415c2f50651206e0b0862a85f30bec17c85d89007180425d863a8ffb035c01f87e2895b18642a742ad877212b41da42a5854a172c15647f9a24a0ce23f1c08f2211029604780a48fb7018484e478b80c243f2327c0630c9d1e1e17e90348f070254658437784720dda3c0c06322e51dfe1d2911c8eef127c825476d80aa41023b5cbe317f91d9e03580d28c93023c3244761846645123abc0bb201d1d5602a81c280fb017403e407980ba01e203fc05d00fd01ee02e807a81030174040413f812204fa0ebc06103ad051604881448677018c19d433980c60ce2050c08f01410dae04a836a866f018c19b433f80c60cfa19ec0630679077603081dc83b301840ec41db80c2076a091c05f0245047602f811c823f017c08f412180be048208dc05f02350da604a83688147023c0514205812608121b6c09506d91d4e03391028ea31ddc3b547438eee1d0a387c7770e1d1cde3bb87368df71e0c37d47318efe47a2378c77f0ea11b5e3bf86f08d8b1b5c36246a98dae1aa2345c6d70d151cbe398872e8e3f1cc438f47118e621c42384c7310e111bfe39886fe8ddf1cc4377474d8ec21d323a2c7610e891bf63b086fc8ddb1d8437647398ec21ce2325c7870c951d1e3c387468e7f1e1c39f46d58daa1d5a393c7270ea91c963a987248e2b1d4c38a46458f02191236dc7810db51a5e3c086968b731db42dc464b8ece16e2009c64b0025191632280128edf01848e646f981c2017c3c546e380d236b236fc5fb20fd1b6630e90808da3015482440b7812e02da059c0970165079603481e486e702741b941ed80d207b20f4c06903d1079e03481e683d701a40f5420d81360832103c09b040d082e04d820a8c831874320463d8c3a18f231dc61d0c7518fe30e863e87f3177c1fc44858c3e1212243c61f090d122630f84888907187c241412980ce04a2097c067025d04c603381308163025c05840af812e02ba05ac097016904b6033812c8257019c09545198bba14621ffc5df07fd0fee2ef83fa87ef177c1fb43fd8bbe0ff230dc5db0c35053604c814c829702640a5415181320542245c61f09150d2603583488d9b0d741294637813618da358c16b182d1abe05d91568d5b0bf481746a180d23f8a34ec0bb1a591a6605d8d2a8d2702ec69346918176348a347c0bb1a411a3605d8d1c8d0b02ec68946838176343a33fc0bb1a1919d605d8d088ce702ec6814671817633fa337c0bb19f5199e05d8d048c8702ec68c459182ee12d603390ac8963036488d44ad873640421e0c5630c550de6033919686eb159c1104367a20a1ab21a5c4e120490d1600f802d06890d1e2cf834389d20ee2163c06b06950b0e7d381f31d250a167c882871e89094e85b808282a71b5437c40c78186020c044c24305c6468a042c77f0d19020e0418089013202ec30f817502a6007c00c80851a46))))) (q (q (q (ReplayFast.packedGroup 6 0x462c3d985fb08563fec0c947b38bb6033483484c68f3b215c8b1806b00d2019c21388051d061e747aa8f9f22c20ac43e381f31ad63eca3ced16100d2019c74e8f33100a215c158917b0f3a10fc403886503aa1f623cec79b0f661e7274ed163100a3a0c09b87af08761e92741c06b00ce01947548e6d080e3a9a402c06722c601ac21388571d06465c8b082b1100a0b9474e5197a2c6019c03584270f561f4c03b883e9d07019c035842700d201947cf8e831e66462609b87aa90af458c8c4806700d6109c0348fcb1f8a3d247ca84070c3617e42fe8857100a07543e95189819a186c84b85f70995458e8b191972311467e0ee90ab0245465e06684c90bb641a630f83b3231641a28cad18b0c55463e1f8862aa3170ee42af83b2a313019434c85db0c321dde1dc83b30b561ddc5a64e9d80ce019473682871d39461e74b8f4902663c3a8c0c0fd109945ee2a183b889a7134c31a517989a618c28a7d14f20b945de24f81928f6707543d947bb872618aa3cac7bb0f2945ce249862aa2c7458c30e85db22e30ee48a683b28f8f1e6c3e981190f8d458e1dc85f708d6176c88c90650c76104c8b182cf22c145ae03480651cf63e140fa8f60a2c716941d980210c3a033400f82790bb216fc0c95161819a065a7b4c1f303e23da28aec06b00ca3a440f98fa4a2af005401081c6a2a720546e5514f8e1a1ca28a6c55f11551f2e22087caa293400400d81e4a28b08b43ed464f8c9e076289fc2ef069a0cda89ec19d227308ec0ec513582160414899c49d07ed4386301863c8af70dac2bd87270ded04fe870813f000200347a250e18d2a4384359866b0efa000c050512f88ea05127a2c22b1e8944ae0b480e10245448611981dca23f015c193511582de048a876c32100aa146229cc30506e50a7e25d88031a26187423090ff222a164414f83c50bbe10941fb90090a721762778c88301fa27223ddc0fd0f753b7e7788ef3080e3b7a860c0670256009406950b980d2079c01380d2a137160483dc5ff0c753e061e286090bb1141e18683e50e0e1c2c39c86c50a0e16d62da82809eeb0c34767c4ef0a0137a630182cf0c7d20be1858500905320a439c85030b5a16d4307907b050120a63608779050216c43074825878e138427484851a9a379240fc1791c711c7e253871f0b6616bc40cc555213218c22c5c61d05ba09442c5471f894e1c7c3a34815888e20461868de2900313b4280837f0dfe1cea3e4c60908491e462778de90aa91d1e253847686cb13bc39987470aa90d862b5835f89e21552161c567015a088a100c019040102de02980b6850b3f0474c834f1f8d074e73d8f8d069e3e3a0e7cf811f22154c7cb41138e6e1d72046c08d036e1e8440087e7218243b484d80cb013a025c01280170136009c0f287c91ade40040898279038e09cc2b2882f044609540e781d303aa20a427982851cca01dc40642858f421e4404b8025002e046408a88190c0a17641e283cd102a042c40f80fd1d720d8c1b28e5501aa00d405241cf9e5a07dc73d81330d4a1afc14041139f220a1417382c2811b1e843c888010fce430484d80cb013a025c04680170136009c11285670aca07943e49001102220bc41281bb1eea3d847678f251cea0d841af81d3039e045408980d5006a42e288ec0f905011b662ff86d8a237027404c8493090d44662cf83b8a22f119484b5115878a12ec3008428a2271c241ef5111812e009400b809902160592887c55d0c5543be24690eea183430415c510d812e005c04d8027038e0892884c0970136088c10f85652139441639c86c0a14b025c04d82652149440e3148222a1ff12542308dd2a1fb15f43939190a1f712340c950f189de140a877c09d013212e424350ed8196032404e861d05c2020a860c7b9013a0b9404182e90bb643b424e862b0fce005c01390c10aca071a876c097004a005c04d80990216059431482230fcd43a61b18476a1cb112c83550cf88c6176c1e28dd30bf610ac31190348f7f027404c848f219d1e663cc80fd0f7d419e2fa9066a1af0ef421c83e0a1a70d8c2ad50d18d8a1c2a867c3c70911430604b809b05d2087a85ac017004e070a856c111051942a601a80788a4f149c2ec50a58ac2088a84ec017004e071a84dc025019204a284bc5fb0c3542360658268a117091c0d581e694a7090483f4a4380a602ca51cca5314860c2c51c41b3836206cc2ec5081812608ac8c8507f8346079a1b6c3a305e60cfc8c6836ca0fb137c265506f874e0bcc28e833ea0970dcc8168491021d412604a83a50e6141062d582e904dd40fe2d583b49b4f083c6d3503d82f2090c17382d88f0b1e143b850219fe6183a7d6c0671f593f8e7f182baa02f165c807c6530ef13f8e2fd81791fc5401676181371d593f8e7f181969fef04cc09c8f3c9fc711947dac2b30c353eb603584269f5711d41b44fa780aa042a7a2c0a123521df20f6c53b03d9391e2a9836a9c8b05a4070813e9c7b090c1334e3b8cd20282547c043151d38e604d824901a538d612681e48cfb0d4c1ee867d00f538ce06e80e11d5d19f633e80fe9c5b017c87f4e2b80b214540e34e2989f2181c2ec4e258456095c1b3c3670ef9387628c85630aca02da70dc22b033e0812098c17d01da04c270bc41706911e3e268872b0e5a1c0c3ba83e10b5e183238fc71f0f1e) (ReplayFast.packedGroup 6 0x3eb4773c62b0fdf159c3f74ce5804246cc8f28397044e1fba435d00f23311f1e03580650ce23392135c06b00ca1f1c135886b19cb396467e8e5b069a215c72b486b84d61f1c435834f06a23ba442b8f1690d710342518fad00d6019c773886b1e3521a620287aa84d71f1c206806b00ca09ac4348e911d2a34541a685a91d1e21941dc48698f8e128c7d6806b00ce16ac1dc88691f863d0c435c405231121a61a78351239a3ef4432d1b3202109ae3ec826a8a3f38bc1a98e2084d71f1c31580cf05d233942d4856704d51036435840d0a3e2194434834f06a23c548e451e7a39a033c2d58fd707693c5678a84d91fb147264328869081a147c8e451e183421f6a8e4c34f06a247248e6cd291c4547261a8834f017618ac8d984e11fb145061199140a38b0e2c1b851b3872a47141da486990ca1034435851f09c221a27ebd01d04d13d8e1ca862a9dab3c7406c806b00d23d8c76a80390c9219a403c4f1d84aa07cc7994869817601ac7ef8e3106a63f5c43488568f0b1e148cc4f15804600541fa849706492196435840d0a3e13844324f078ac218aa751c06b00ca349468f834d1a35384e0f791449a53008c00a85df0bba0ca2432c06b00ca3aa4753834d1d462194434c023002a0e4c1fa832490cb01940358ea71d520d3475186991a52215e5a6862b072a0ed242ac5610aa11f6600f80150fb1211e00f80151a6e042a3ecc5df02151f1e032802321e6031a3c7c5a507120ed228fc4e9081b10348f3886a881b211c3c7886b081a0d4477d806900421f641dc440d90ae211c3c7879d10ce01a403380651e2a39ac7408f070a3e21943e38855081a183418391ee8a3f1e7443383330a3e147442a860d23761dc470988689e0f47ac431c49b0765215e3c7879d10ce01a4032884f089a3c1c7408f1d1d420c3442b88629e3b1e3c3ce8867109e11347838023002a0ca403480651d02215e1dc91190a7e215c4324f078f1e1e74433884f089a211c8d98023002a3bec19483250bba158c3dd4efb869e01a47cd83b90b5647d46b248478f1e1e74433806b00d20194423884f089a47247528f9d077216ac8fa8fae908f3c1c4358f1d07e2177c77d878f0f3a46cc03580651d3e4734431830b108e32c42a851cd87720fc42ef910e9e3b3bec066806b1e2a3f7c1d9849b07ee0f148e64efb8f1e1e74433886b1df6213c2268471077201ac0328ea500d200843ecd1e523b61f6277dc3b307263bea78ac78f0f3a3c52783c78f23e521ae035886b1e3a13843c7886b00ca01ac72c80691dfa0ee42d591f51e0d21ae435834f23c23b9677480650ce23b928fac1f30fb147ce3d780770fb14786435835109c213a478f486b80ca397443584e10f3921ae0328e5d0f1e21ac2708f158f5e1164433486b80ca396c26e80651cb619c478a485b8c961dc23c7c065099e21ac3ce91b310b61e3c78a8e5aa39f1b948939037225a001c08e4f158766462c0328cfd1e291e3e267878e90b7133c3ce80cd00d6019c2188453088e10ec428885b084e46ec2648de50f1f1e748e7878e91571b0435381f88f1f1e3c43591b30f3a4784032801f1a4a39e41d9918b11563e9a8f8c01f002a126c24f810ca3d3174c2e3842a8f1f0ee48d9879d0f1e11c42ef8e8d87e22d323c7c86b077216ac3ce91e90f1e114c22388508f1f01a40328e811d1a07bc3c751ef86b647b6377877aa3d7033403283f7078a0f1c2638ea9069a3a8a8f4c3b309363bea782c5510a9e13cc28c486b9e0a21ac8f3c79d23c311c41f88efb8bbe46cc8ca486b9df60d448e0886aa3bb45fc34d508784722cf2435c3b91df60d441a78f050f3a01a401091e110d6421c8f191dd23cb14546bf51e3a2323f6a8f0c069004214fc6bf91dd8fc2476e8ed81f103ea16ac7c451db9eca07cc2d58f6ca10f0d441a791b300d214746e690691f353bee3ce91cf0f3a01ac0348f9d077216ac77d8fae8f8f18143e350698766462c3dd4f15915611c2782c79d1e0a0ee41d98f150862114c223843b10a2216c78cc49b1ba53c56034806b1dfa16ac7838efb83e63bea782d1b3069e3ba47724efba3821f82774c023002a177c2ee83291ab53b961d983b90b56446403491d31df63c6478280d903e63b948ea8f149dcb01a477d823b0756019c77283b30772164c8c580cd00b6007c04a90870c5641a40b4849f029a3ba28eac3871699474e1c98b4ca2d73e340f98fa290bb008c00a885c8fa33da48b5478f8fc21e3c3e851d180d601a47c785ab22b9455e28a9156a37b12448de4ddb878a126c6ed51cf88a611543da51cd878e131a8e5c2e5032d47263ce8470a38b008c00a855f0aba0c9a8e0d0570c250f9e1f38468a37f0bcc1b451bd819a007c7fc814ca37718043e351b9891e18aa8d9c0cd00ca187430f84c90d3146c62af8372a35308ec1168e990b423a228cbc011000635da8b1c4ed0a013c2e1998f0a9af735ec05151618046005428883289f67159481d4f5581fa0f92402c27310093c862038f209e6701ac03480651cfe3a767b181f51f0d3a0e0f781f11d19215e03580651d5614747524841857e0aba41fc1f302723bb2403ce63026a394a402c4ed1c1e17cc85147a58f4a201442a8455107d201621f844310811e963d787a508761eaa3e3c06b00ce0f1421547b38a8a0ee23cec79d22c6033403580670766)) (q (ReplayFast.packedGroup 6 0xa160b8840b0239096601e834f06a23ef4274803d069e01a47c686610d7a01ac03283b92232164c2d582851f4608c40f98258807b0304035806900ce00f428f8f8f1e8604cc3e384e9077244642c991d10b563f1c7d2823101b212c43e5c6610d7a09723e3c03d0182019c035851f1e8604cc70280650d1e3f0c3bb84e11f5a21a47e2451f807a030407c806b00ce008c00a8aef0a3e1fb43e58ff71f5e3cec3f083b3064a0c9c27090ff0a2a3ec442787c68fc301ac032868f107a3b5c06a80691f0e0dec3f0865b23be455c7b547e181aa00dc3eed15101451f2e3f6851f018200f403580650d1e20f43e547d5870a3ffc3e6cde506491f2e5a18aef01f201ac01180151aba0ecc1da8325064e43fc2a28de50a2a3ffc42787d30f9a1f843ea87dd0f960d8c7ee4d5d9aba455c4274d5d87260e141bd813301b234a401b806b00ca1a3c03c86590cb645448ab8ed5045a028c6ae8b4d20313576035805b1dba3b640b890489687036401b806b00ca1a3c03480671e5e3d4c0f9813900f2196c33091510d7a20f47658b431a4f0dec0514b4380ce01ac0348f2f045a0ed42c98258907b34a400a87f19a4e0ab23f6c51f1a5201ac032868f1a3d147e01e80c100d6019434780f90a3e347c5a184e709c20ffc7d68d5d0b4a0ed42b185670f2a20f43f887ed061a10d47ea4795831e1e526aecb4309ce01ac032868f0a3e18aa5a1c06b0a3e462c5a14d1f819a305e6e384e903263fe41d9451f8bbe305c28f4b4380d6019434780cd0c5640448bb83b295df033c104485989320eca429d1bd169921461cc8b4c909f3c740358f33081b07c47b5403d8182103401e484d81260684322403d80d6019401e8ea51a3e1a3c426884f0766462c7fc484f80d6019401e84e91d492136066884789d2064a3d4c609055d00f6032806b019a008c00a803d07b20f7474f8325108e1ea424b8192908f00f41ec8023002a01ac03283dd1d3e0c9424f87a9a2c201ac0328d1f1dcd00f6032806b00ce39a409a80f9108e00f47268d1f0d1e00543d480b1015e159c42c47a980ca01ac0338e69026a10c407c87a90f5612746e9403d80ca01ac0338e6901ba2134738816915de00f2426c0cd003e420a423c43100d6019c6f2884d084e128c25b879d01ff213c2298850807b00f407f47d9892e32c2206c40d00ca01ac0338e6909c213a475384051d4918ce2e983fc881b100403580650f4a3a942358d1f0d1e45c2060c06b00ca10340608633108e35b48c58b431aba1f6472c806500d61a3c76d47d990a60ecc30c87d91caf11c4237849b078a0ff25a1cd6d0772211c319840d00d601a4033806500b600540618d151caa3a4473d8e651d1e0ea40b8840b05de44642d582851d12147419f86e91cae392c5a18b4c9caf023c11680d70cf1214e25180cd00d6019c0328023003e173c2e2861f0ce643cc842842f08161d5c4294d5d80ca007c00a85df021633f2672d00f0b29211e67280c11cae3b9427180bb00d6211c6ae862a908f02ec4234ee59cae02ec31980c11dca0ecc066819320521f647fd849f07f93b9667280bb00d638143bb4edb803e00548c7810a9d1b18142174e578182371e274918a9afb1de43094ce599ca35b627480c099cb0d3c05d86330182339477287d98fb20ee2672c0bb1c021dda3ecc7d90c323a3423847ef969a0ed23c9c4e9076518ce0608015004618cc193851100ca0c941f9867107de1e4a319c0c1003e005431980650ce20e4c3f74865818618aa3f7d1b30f2734a4315478f84d63a441a98fb884d70d441a68e8e81830304011801f002a09ac24b8499092a0c943c9810d0f1d1e8e2f386108f27007c00a810d00d601943c98e5906a63c4a3c9c351069a395a135c0c1081a128c7d683b3072609ac3d2878f80d6019472d8f1b069e3c5a135c0c123e20eca060c40d00ce030405d87930f1e0d3c1a891cd04d621947a8426b881a1e3c205826b018202ec1a783510f46128c7d687ef1dd23c223f7c40b06a20d3c8e680bb09463eb45a683b519ca3ba46b247a3a39a128c7d6806900ce3bfc7988f9b08161e8a3c7c40d04d6030405d84a31f5a01ac03480670f1e3e7477e8f2f1b8e0d4c2028f990f472d343d1478f881a03043c980bb00d6019c3c78d7d1ea60d4c4328f4e8f1f09ac06080bb00d61e3c6b38df110ad1e8e67283b48f1f10340b880c10f2602ec035805b045a1e8c09b8e2f202246cc7ea82ad0f1e3b6c7ee83a51ad91e8e11680c103e6036420681710fde128c7d68b3d0f8e01ac7e982e50f451e4e05d84a31f5a01ac1dc87a50f2638bc5a6479389463eb43d283b901760d3c8e68b4c80030ea402d817108161e4c06c81f3045a1cc47168659000201e23f7c0c100d609ac20684a31f5a01a403387ef1f863d1c7c98fa908163ba60f987d28fdf01ac20684a31f5a01a403383511e863e3c8ae87c7880a1f4a060c06b00ca03040618e911d2a34541a68e8f236640448ca40c1881a128c7d6806b00ce019406086931a4a3a94735840b169a0ed43f780651a4a1a4c31540c1881a1f1c13580c09dcf1a3c3154ea3819e008c87990b10105030625180cd00ce0194011801f1d46167c3ec8b4d21e6421487a808301821a12751c4a31f5a01ac0338065076a3a8c3478d1f1cd210147734ea3876a128c7d68403069a339475180650d1a) (q (ReplayFast.packedGroup 6 0x184a709c7491c0b1d6c2ca4dd98bd615bc3184dc789de313a628c56d0ae231426c7c11920c534a62258d288e8f0efc3a385e31b1d368e1e885d8997312ac65c4d9d87a204946ec4d9b89de022a6c8c01d038d363e830860e8cab19541f24d7981a2065a290c3330a41315618690528f8f1f1c62a4d73888e10cc619431f863e35b60e085189acb08fc1364d5d8876321a6aac5f70c7d34f62238449086630da694c4470866239a0cac1750329347e15a8e0a8af70e9c2bd413f845e04fa3f1c0d70fc5008e0118d1e9a4f035c7a2480186162002164c235059105360ba814c807f00fc051471f8ada1c7a680c16d225d209624a882490cf177c7c0484b848643aa424c17b20f91df611a877c8f070e8c3c14781846e1e023bfc0630efd06b60d688668f2b06043ca40ff830203fa3fac17702550a7e300829e83db093c0f647f381da3552324c0d50c911d3e048861f012a36748228d9b012636448d08d8f0da6368c2e685c50e9d1fae30f8151005a42cc816817f0105008e06780670046187c816806922aa020a3e1c51d0c9d1d3e28e853d104d0e0641683810aca1f9237fc7750c1d0e063e18095011e024c3f5855b0e9e1bfc1c047eb89de208a3e7c1a303c91f0e3e185650ac61faa3e1c7c31092159c3f947c38f86159c4258d9f09de1d2c39b8c4f0f9d1f0e3fa8d9f09de1d2c39b8c4f0f85314e07e90d6989f06ec2814b438f921642577c2cf21c128de12081ea92d700ac00c81c690d30ca478c832690cf0a440f44863834607a242ecd2b2061216e2cc900f0c25215e2eb82aa90a70b947f1426785d2099a19dc2ef0675213e125858c8c9f465c327484d830e18e4264483d834244823f6c4bf021d1f8602a810c8fa712541fc47d18f8e314c2b58c588f8f15bc2b68c4e8f770c3c1868a368f3700d43cd47b5833a08e40eb47af8092407a3d5c3c709091e9627d8030855b178c156479d8a5e40c23cdc0d51c7601e2206ce9d03e610323cac4810991056649f81bb12d505360ac90fb0299099e0c8819704ce09b43c2c4991e0d1a5e07282930251198612081e681831a5c34d4065887210fc2228c9c807b216c30740158a3a44e2000c06900ce0194060803d000219cc3c2801506a200dc1a78f311ea220f43308ecd1e7a03540f98795076644641bd8f570a3a455c79380a3234e44f23cac785000200f4060801506a2019c1a78f512366360c03286732021005603380650ce603e40348e6b1cc20d3473391b30cc2398c00a87951f5a39b420191571cbe07bc3e9479580ce0194680867320151e160338065000219cc01e87851a02347a3c2c34f0f0a019c03286731a3d1e160338d291af11dde27486bd8bbe13562ed84708043126c1fe400189aa0004060802109d21af2378c5c10b7610ba35ec61908de03e430c8471078a218c1fe45bd8ac6177428fc497207513560108ea3000234a468f44b18e56135a156d0790c6109ae0ce8e128237137423984c681ff12040a6405b83861462000c11b01fe13847d684e70182016c099803d069e0d4405d80691f363f648f380011ac9046e07f84e7007a016c1a8834f239a02ec42b40ff8182016c099803d01fe128c2058fad0f5503fe07f805b018204cc3ce87b481ff00f402d8351069e473405d83b3077203fc8e98efa81ff0ee42c980c100b604cc01e834f06a2037403485ab01fe35947cd91e3096208b41d5851d0cb2439c378828502361e142be40ff807a016c1a886130ef61cbc1d983b9018204cc07c839304d6374c07f840b09a909ae034885d23b61e6a07fc0c100b604cc3d540158f4a033403580670046005421380ff064a37948dd84c880b7030402d8135007a101c13540ff80d6019c2138f1909461e7407f8447089a219a135c06b00ce1eac21384a309c21ebc3ce84530f69016e02d80651a4a1a4c01e826b00ca13847d6851f1d51016e0328d250d2600f406080f9019a016c156819709ce13841ff8fad1d52102c8c042ad81f209ac27383ff0f2909ae06683b323163fe40c942598b92175c157405b80ca349434991b3202246cc02d402181820194010825904d604cc09a8e9484d7096401e806700ca39941a88f4684b30194061803d00ce09647328d73069e1af47a042598182008409980651a2a030c274877680b71eec1d9402180ca096401e85bd04d63a5427483b3007a01942de825904d63a5427483b91a2a030c02d8e4b23aa008202dc3990559008601e806504b23a4c1d1809506f603042de8e8f00860bbc1358e9500ce399406e80691cf63454061805b0042371c27483b9235216ac4298e891cde035c0b491a48b7b019412c8d1501861f1c1c985bd23290086047806900ca39ec067805b00424544322884d033a3a1473a8207041e028c06b8e888b7b096401e806509d2138474a8fad0b791f1e12c803d018203e40328023002a0ecc19290ff09d2138474a85bd9d2e100c3d5425984b201d43cd42598182096401e834f06a2019406180cf00d21f1c7de8e011f1a477c2588f711f4616f42d582191a7a0ee23e3c0c1006e096403c8065018619848ab87d08cc346cc69485ab0f760ed212cc2590cb645440608037007a0d4403280c300ce20f43308f471d9213a469383b28cc334a401e835100ca030c33086bd89d241a2330c065018600f43bb84e11f5a3f2c28fc40b0f55) (ReplayFast.packedGroup 6 0x327264fcc9f1d11496e13b8030865b145419651ff849e079a474c8e911ca115c61048e988a21124474432d815a15742ee91ff1bce0bdc24e832d06e149665639257857a030a8ffd1ff0ebe12742ae85dd057a21928ffc053015a1d7c2ae85dd064a00bc8ff92570442483c1068ac70492020a92bc0c70c55483e05683b2996712a465951ff815a21628e8cf931eee07c474a4c9da3a234f49078c9c9d4f0ab45af857116b932ae24e8b4c993f07d40f78e7a98bb16841104c07893a3f94018810107f12fce62e8ea7193d1ea642684c9098a06143d447c98f9218242eb82a6968f2d1c5964beb97c22fac5f98447180d2f865f0844d08922f9a62ecc5d1956111c67a4911889a2daa487c90f123e12ac4884d299a5247fa492c925094a247292ac4a9094e2972744cf851ed23a22085c0570215300e60184a7180d494e24c8af2a4a303a407585d8a49f09dc153524d82f6132a925c49f1ab1492615e82a6a48f124c241524584e62c028fdc49f0761323625391fa8e8f2d645ab8b530e8e2d92066c067019a0b7c1524ac7893218aa485cac71216113c21a891c958f323448684431855242e61c843911e9241e4859245089e10e461b489f913e1134228889c913f2b1c22c889e91df241c226845111dd241e6128459120d23f6226845911f9321e643844d086e30ca643cc250882321a645c3890c55242e645890b088630a2922c8f3086a246a682c42b1a0a1092921c4ef105d1fa600087e88ab707f41ae855a8b37166c31d524185ea0b1a91fc4ef0aa91c362f6870ca02f15b480b9072983b0c3c60e523d802e042c69a45218ad61482283c0fd0a0d381639a8e04a477214c88b4c1d861a30727a0c6191e8148e61df83c3191548de24e83f8996f249c2228cb6a35b10f422b8912990710f4641484181be46b23d2c6050bb213e627c87a48e1b1c347f483c30956103c31a81111081462e183918aa46b11144975233862a0ff2918c457087a22826becd7d0a0548be36b86649afb1ce46be4ed99db2487a38bc7170e651c961888725095d3ebe07e8fae93ef06ec4fb5153888e454a916c6ef0e7548ae2318dd2a45310cc77d5227893e44e2912c49d2301488e0998f3c921f129c254890ea44315c455f521f89de155a40ac8151c09487627885f30ad6486e0ea8522a4330f8c7348ecea42f0d8c1bf52158bee3ed2909ce690a1141a618790689a4f06846935211809e042a8ffd1ff183e10fc4725201a40230bc21c88e8a41f1154614520d8ad2128c79d46ff8bca1bfc1b0520b8e361c743ba874d0c1e16b42ab52098496481e6ab84c70c814556078812ca29f453c2684fe1a2aa3f82902c3071e09480e1e785d8a31315b48c450a7a14e1b82900c435089e24428ffc43b08aa23f26e7c4471b9e414a8fec01b0056042a8fdc309088e41b45fd51f98786129482e51f78e7e1d62318c56d0bde18c28fac30920a547ce25184d0a3e315a431d50e581fa43928f7c3bf06c6111c18491eb87be0dfc37e8706a3cf15b42ca51e3803600bc19251df86c61d1a8edc4a7157147468e88d3ca3ab1124226845111d14746225844f1891327e64f845712192d1e5a3844716392fc613985e905152f865f8845317c14736592844d163134f649688f3088e242a032d1cd1a7a46ec4858065191547368ea91d1239947566408c9d088230828e8c437089a30ba8e6cc49086a32fa8e4c46f07ed46f6454843f15b946ee22b843d08a6239a8d9c0c9032d46a68d4844508b230ba8d4c8e90882244269ac0991a69469e81683a0840f08fc103510f8bba443a8cbc2f706e51c7e1b1871e9dab129476a8fe0a3170eec1fb5189a02e46628c0c3c508c60fda8bbc56f0b2945c62558630a2c3069c0e14479827a11e28aec5631ff1455e17b8370a2ab1c3c38d513d809e02ba89cc55f15e532b62538caca25f06ec4fc51218c0e13ec2ec51198956129c65f51138ba617240f0853ca1f712ac65b4ff39fe6183287ac48f078e0fdc6f290d785ee447a859c6050bb142c624783c72133016402a83fc80b7157402d4dab837636aa83cd05720e540868108ece860b0c1484c8fdca0d33b3c831d1130e7541861de8cb2a09306ec4f8501f81fa0f827fbc447061a0f7a7f1c05906513f762b885eb0c613f561878de29fa70ebc8ba4fb1803a40027d7c44f0a0d0f9607e83e50e7528060dd8a009f5b12a43184fa38e7e1dc27c3c4ed0bca3fd27c0c2730be6192a7abc72f1e9f12a42684f4581a2064243cc0fd10f13cee2fb863a9e6717943074f2f886e112465b405b805e007402d430589e215c42aa405b860a0bdc02d4f1d864a146278ac05101613c4e12a822087cb1c241f24efd8376383a4a2c1bb12893bee18790509dd30bf41b9403d877e00f2773c59f0c753b9624d838507ee0f241e3902c9dbb0ba476dd00101852d0e5a1842698873b6c6218459124d3b6e229845711d532b62548cac9b7b126c18e8dbc9db31d2c39b8ece9077000441d4ed7805a40b270fc0d11c3d3b5638c8dca9b6f11246db86129d973e9c84181649d4f11242268c4a9d4709cc1404e9f879e00c274ec49f15e53a162f4860e9ce300b400e810a9b6f1dec3978db69cdb125c579403d89e2179401e4e698e121cea72cc449089a3112623c449089a311a726c5b707c1392e3b9860e8dff1bfc3a54e3b8ee6)))) (q (q (ReplayFast.packedGroup 6 0x384e1e8842a8e9b13bc39c874d243e140a2aace130aa949f639a87030a1209fc1f146f382ea1bca93dc1750295193602e864ca4f306bc0f447c58136025c10f87c4a4ef14dc804513f875244fa93ac09b048e034a930c3a305e60cda687c35306fa343a33ec0370cf92b2e0b88aca8f57123c3d5525f8e061baa7dbcf93050e3eda92cc0d900f9202e000880aa01f403c30752578e6a1d24707921fa43e06dc0fe8220a49715943198518a40706cc106453b8a7647fa164c16b0591473e056924aa37b1874887431f8ace0c7a6e8c5631ba100fe06b803e93f70b944fd476b891a1daa6f9c48f1be546ae07287f4853f125414f4c1980be306249cc2331271467602f91ce907f07c441f51258a3a41bc89281da8ff314743fc80148d3f1a7c32f80790006076288cc25f01a5041e02b904f020d43e62fb863b04a2355285bd04f021540ce39a85089fb717fc2c3863c9e3b382c3154ea78c3a3c1a72ccc871c3f18f431f82eb19b309146ba4c8785a60b440694b47990e12dc58ece59184a114c64c4abb9e1a3a540998f46939b089c112825f04192196068858e9087025c04e83a0907704948d547b18b92172c07b413f81ae04fa3d3c7b108a6115c3d347b18f62116442146b1877e0f8a196c18705bd033658e8b4681330264358832d139a033418d82bd1576442c70f40cd81321ac4196855d0bba336455d81c1057a033476d8ac6819b0cb43588099139a336415e8abb037e070424e855d0bba46cc41d80cd10c920ee358883b01320cb466c8abb037e1ac415a89cd2366070424e855d0bba21967f283fd22b2219271ec3710105336604c89cd065a127418c8cd89c3f030c24e910e99b315742ee8515044e18ac572861f06e2031a659d0c90105273635882bd139a127c2ae85dd0c8e21924e6c6b1057a0264196855d0bba21644e681c120022192607c17521052fae88c8cb319b12d0e8ba8082939b2aec2ae8225013617742858f1d139a18aa575c4f71e392aee2ae8225044e146413084f704191fa63049202855b089411382610419026629f86b11586026415684310d6215742ee87e9158e1d1c2e78dfa8fd30ab43588b4f089a2ad23b5c4b7021d026685b809882fb46f457540998d620ab42188e1f01322fac1fb83c50ed5026635882ad1c3e0cb45f58ac306320264218816507da46a48188b4309920614819409986420c6404c84310fd2301c015908302fa0604804842723511d1e5729256855b0ab41d785dd0aba0ab47538746810f021c3424747a2ea17742ae82ad1c3e1ac43a3910b24b11d1e2ae85dd158e173428c8e3d21f22b1a156c2ad181d0d7e18c83c907f90ab629f86b115861d1c35882ad078e0d7a156cabb055938f671e925e9edf18bc7b74da38c0a368a78ec55d1e393f467ed8fd0a1f32b948b74ecb813a49d23a3c747181f1ac456247479c3e0cb43588ecb21f2303c29f855d0bba1d1c1ae83a115ca2d348b7c685010e020a87cc5dd0d62387c930861f16993f6e7ec862f1fb53b2e76590b79c3e303a765c6b11c7a387c2ee8ecb010616a202dc05b06e5387e3588493093a126424f9260958305f409546b1831e0cb42ae85930bba2b0424e862b0c3e42dc1328de7218a088c0e081bf0106468410686d31dae40041ae90451c3e448c114869d21061a1432186af09920eac3a7916f0d6243e285bc5dd0aba1274315861f0312191c85b8685010e020c765c05b20592b06196855d0bba49e4560862b0c3e467413290c50446020c70f8ed71d954676238910b24ed42de30f8263216e46740414d8d8056363293cc32d0aba17746f38ac10c5611c432392779d121a4a93ac2f70061496e92d8b6f089a2e3a92dc44924b549ce1b884f505ee146278ec01b005e3c72938c0dd0239379e132822690831d7c17280c2865b0cb42ee855d10821274315875f01860b942ee855d093a18ac850808290830cb44208de709322b02937c2490419379e2ae875f0bba18ac2e680c30a32379c8574841865a063c420526d8aa60812420c75f0aba177429f884102c618ac2e785c508e23e9c349802d01ca01948d5d03108552106196875f02c246ac028855d0bba18ac30f80c30d0621040e180ad24d745d4857c2e50105210633881a30cfe08cc857866705ca0ae43218283108142be017802b215e49a68798082a4cf0c0c1b8526585560a9c0c1812aa41f030c5a651db878a11ba8e6c5cf0c552c768e6845316393ea674a8fa903e63e4a196c32d0ebe15742ee92589d4f187c5634c0f8c3e443a601c5dd22e50cb619685dd181d1d1e3a38c02981f127c1c58c0f182b05e40cb4c0f81062d32196c32d00a2483c0594abba3b62aea196c55d065a146456085cd1bbd2b0624f83b286bf3a9c251924706ba2b048cc87730e922d741af8b5e9807300c60a8305181d48e62499238a4c73edc7e5862f1f9945ce30f9172a4730f540a4906186e6122264ad23920c23252907c75f0aba177492c920e828f051c242526196a62d3c5ac8b5716be47bc5a84b1d962a2c642248b1ca377181c06785d89ed300dc03d4c9f993e39d47b48f60a35346ec8d4525b88a62da241ac2ab01e21762196c32d10690ab656082ac819f09d492d40cd80d2033c066483580a620d2910c2930bb12b265648aeb088e2b52560d2211581497e041862aa4bb0f349234e89913e) (ReplayFast.packedGroup 6 0x1cc8a28ec6824303440f2801b2002002e0688e49001641fc75881f51d6e04848d1400b80160ad60bb8eac801714c476385371d7e0eac72482b5001605ec76242b59c9203440f281a31d6207d475b8eb9024209b42a182b48243392475c81f505d23ada005cebf08163b1c28d81670506048434486e9238e0cfc03a800b001e306411e8237194e3aea995c0d1233f14c40f3433b86763af28a2ceb103ea451475b4a4182823922039c07306ef05dc802407394820174068817702ea05ec0bc8ead1d5e3b1475d80731d723acc8cf837701b2082475b4377847a18bc04881670cf20ddc36a8401081615f475f851b069129061d682c91d8a061480242c987560eb41d38ebf1d8a4b8c760407382f23aec0bd8ec50c5e0444802856900be0b24039864100e229028e3c40b06790b260bc8ebb047a05ec762862f075a05d4757809102ce03441888679238e1b548cf857d0a3607ac845828305923ad28cfc5930685451606885a1210314c42c64cf385060792653d3391d6915fe81882f51d79002628d82471d6a090475b824f1d8e017c1149081046a1c9c89380090afa15fc2c985531d8214dc75f833f05de003699583b480130344316862f1d8a1384265400782de017c1438007225a45948ad800d03b9001e0038009233d315e04981a117e709ac9999144968f08a412082431d663aec0d082870aef0774855912a896f3b1c1d583ad074e3afc7628ec1082e3b0c20b8ee9208a3c6425b84bf0772150c5f98577168e315c6798447194d4d2e10f81f513e54d260948eaca0073ec4801534786a24d1626e8ec2846b024c11a912ca0fb08b41198eb71c823ad231cc63920f94d0e695902ea68305bc99fceb905323ab299ec18502554cee14c8eb88d73154c1158e1b22861ae412d5339a52e4cde14a8eb8a3c3024c8f0533583de4cce0f99331a64e3ac2997c51d0756449c8ad833900220052996c385232d4cae1c28ebca65312048225327a216392259ecead200a2cf2992cd311a5e18aa991d31f1d714c868008e48a63f059c1bc80ed025e3abc0b588531d7514b628e82ef07560cfa293c52d0a4d327692d8c9ca3ab475422c845312014b9e1e292e6a63b114422b8c96a6371824214531990e603f44b141478926051a98bc04f02194c5602b810c9a3f176c68f531389d211c2988c05325d54676716919d261f003c19b530d89ce0eca4e5c88501fa272a6e2c3bf1b8a11da886c56122194c2e1de843707c14c262b1849b0636210a605c0970136302a91ec493004a1efc91e5109894637a20e1d10903854c1e2b38ff88fc700d43f1530587e60ca2981c3cd091522ae4558280a60300bc0168278a5ff158457952f9893a46f2319c49b063618cc6e84ddf8aca377a6b6c565064235b2897c0b10449436627b81bf1ba1218625f88608cd319a43244dab86ba48fa69ec5dd0bb6154269ad0a50fcd2b9e06e8171023927962409024924b27940dd8958922344bc57348e9a1b2297a46fd0bd0e250f6e2d5855080cf191c03383db08a2116422b81390bb6177c68a82bd11be063c61048df80ce0f6c22884590bbe26aa1edc1390bb6177c46f8c9d0bba176c2ef818f07b60af41ee8d1514b2328c8858daa91bf03f469a43db8bb6063c15e8e0115ca3452033c0670bb6177c4458d3d0bb6063c46f40678bbe231c488844d07b60f74474892525fe019a474c5dd0bbe240c22688ea80cf10c403385df11d24be447a52ff8bc649f472552fd9b6a498297dc38b07694be6689880304a24ba406950a3a146140297bcc871a254bd611681d8a5e7196403c52f1899e0eda977c3971b014bb6974806701a52b262ed85df15914bae2ee85df10554ba62dd85c102f605dc2144d358bb6177c4e8492f81fa2742492c0f90c4e177c49240678b761704033806b0855249669a8798921f243c492892ea5cf40c4217521b8be6486a972c56b0b293c4e0fe8f128e9b09543a64d338bbe34ca971c4170d594b862ef82a70556060c41a886702554b7e6f18dc295ff006c57f52dd8aca089a96dc49b06360fda96cc601098618fa96bc3cd24cd4b56310822122dd4b4e0d18d7ea373177c30f91b8a5a3179c2529058a43f127490f52cf837627ba966d26905ee020a821c3c51ba60fdc02b9042a597178c8104717877e13bc187850106c61c5a7f9cf75089a3fca964d0ff092a1184874c05707ed1aee1e190e88aaf15b42ab4257a2b61aec12b52c7893a0ff2962c56f0bd6416a3e1c3ab0f854b0e1748d3aa583092c10652bf990e18fa95ec185253e133416590e08ff30d3417781a107561fe2807d00f0b312a4e0dd8a92a55300e495452bb9b1a041295cc1f30d3d4ade0158104a56b00d405052b381c20472958d25102094abe0d38d7e9a6f125469b52ad81c20512955c52b0bb14aa60fa8078a54f1fac33352a58b520ed2951c40708b54a8601a807aa53b006494e529f830a04ba712c19f1c494a760168326a5370614264529992f625440ea89e0a52f06ac12381e4958303b4560529585fa0b1a949c00b00221f6a948c56104414a3e24684b909094a36072812ca517093c0f55289830604ba943c70318a54a1612a85988a73174c29c8488a507187c2498af28e43175c2e58428895f12bc0a290c70e414a062b68e0521e149fe18581138b2a044c280521f9fca0fda3c6c7450f19)) (q (ReplayFast.packedGroup 6 0x3b1c09e8eb3002a3ab40b480891d7e036c016825104963aec75a80710432047a08dc13d1d66005475681690122022475f81210a3a0eac8e3811b1d6e14ec3fc81dd1c920a1c2938eba8237471c0448ebf027a3acc28e80151d5a05a406d800b047e090c75a8ebb03422d1c143823b0802101c3c08ec51d861a6c863811b028907760448ebf0756005475681690242024402f86790dd2464484f813d1d66147406d8c1900231e2c0ee8011033a0ce47588077264d04f6015813d03da14ec3308eb683db07b41a2824d023e3aea1a2c13d20f907b60448ebf003e009400583ab17363b1a09ec02b027a093499b81e4827b005409e87b1005607b429d8eb70dc609048d1827721b907b675d85311d8e022475f83ab023f0054756809102d2036c090805f234a431c6064089802a3ab40168d311a5e02240b48eaf01e603d481a4089802a3ab408f81ed1d663ae41438ebb19fe392404483450a360a0c090800b0a4e1a5434fcd031d6d1a56090853b01120d1428d8cff1c9207cc8f08eb5002a3ab408f82871d7649b4293c24304923adc75a853b03e647820f6c5370689022600c9321023e0a0c00a8ead0056002c0448527200a0b2475c8ec703da3acc1438ebb04a20b9416c4089868a047c00a8ead0a6e3acc14381f31d76022475b4527817a03141a2851b002a3ab409080db005a40bc200811d206e1a7c29345739d7638e475a4331802a3ab400f8025001615cc75d90df050e3aca08fc0192642002c6988d2f182e0cc475b853b005a40c428d902f07a240e400a81210852401408f90372572149e29b8eb283af01f400181d6823f005475680db0802105c802811e8663005475680db005a0cc41208243047e3acc75d8eb5205e40c4200851b222a0dde855883c86630094005876683b309040158cf281db459414181e880e31a5435981a10ef9005609080db005a03b47578091238e4a5400a8ec7048a093c75b8eb30a76018403881d91d7e4964762904b1d8234041d290ba83b3471c00a8ec7049e3acc1258eb5034203b475782511d764a5406d81d9028a1a54359877c83b300648e380151d8e093c75982451d6e29b41258eb50a4e068409081d920023924030853b252a03b4757809108e6351c32d91a507460cc476090411ffe0dda6a3d1c7002a3b1c128824b1d763ad41278eb30342450c3be4a6d83e64c82293d1c7002a3b1c1278eb300c203b475782451d6e14ec94a80910242036c016869b22b6431c8968219828a0e8c6a34071802a3b1c07880ef1a6234bc2934015a38e03c40778d311a5e29b475b8241002a3ae403885331d7d01c600582e90432457c7614015a26e1a6c8e38a6d1d6e0904759806101da3abc11f8eb503424a540488121209a46941a28ebf0a3a00543238e4900e2234289bc0ed1d5e471c5368eb7047e3ad41208eb303424a5409080db005a450c8638205028a154c6a3c473205a3b02536ca6d1d663ae407780f100560a648a481e894db4cd429d8a6d1d8a0eb46a347f98a76147413587f89a8f4a5403080ed1d5e0244090912d224e464484f800b1a8e3afc28e80150f160044141833f080204ba6a3c0f101de00b46988d2f206915fe89b864d0a3600ec2bf4a6d805a29b41d58d471d7d29b629d801926424a5403080ed1d5e0244090912d005a002c6a38ebf0a3a4cbc3c58351050629b47615295a38e03b475780f101de0484016801f004a002c05c816d02d63b1475d893d0c8e212c1268ec71c923adc75981f3252a3afc3e18351069e4d1c7618ebd076610648af83851b164af294acd311a5e108c29982c68113022475c526d80560832825d04b058d496621182c6a38f007c012800b01a5467e1068eb4a09b03bc07683ad07560e9c7628ebf1d82413494a51499a5e34c4005812f228b1814955507d8056079a090d07d045200ac0f2907d228a3b1c11e8120a28b41f4114802b233d41f600f8eb3001641f2889c12b1d59421e13a9113224108ee11d840b0a3a15da820c1f324b11fe68858eb08ec31d847598219266a3ada3b0c03b05de0eac1a6851b06721ba4331912700c610c43b08eb701b207d403d8eb1200a438c14c8ebb252e4c7c11a8eb48ec3002c6988d2f0482099a10cc6471c92002c6988d2f1d661d840f88eb91d62410417482192022065a3b0c5ab1d66146c75c9013047e3ad43b087f90aa63af47f7d32d1d8138ce11b926c9b4f422c7594a41a13e20f21bbc03b1d790ad606885ab041309a40a0c3b91fde0ed2039c3a900e63afa005ca41001605e475d4073875a0e9476380731d81002e00582b480e70bf43ce400b801601cc1bb83471d8d002e0058eb3050e05040058eb301a21a1c84f8da703e63adc1048eb89b4f002c759828702ce034484387b50ede03647588eb51b4e3ada653c5a307711be66f78ec08a7703643238e48867b036495441ab9d7a402475f414182ee05d475686f91d5d002e0a0800a82434cdc75d400b80163b1c72480730241002e99581a30356002c75c92c3043e27ba090c88f0017034419e800b2292048499f433d82423ab4068833d1c92400400d933b03c90cf60908ead01a201cc7638eb9228a0a643e7412181a2048414181411c92002c03980771d8e45140ba817b034641fc7198ec50a76146c75f8acb08160ea434486e90679048606881e50036068c09090011c92) (q (ReplayFast.packedGroup 6 0x3aec75685d902de44b48938339067e1dfc1a8834f08023b147618ebd268e18641f3411f80d2002c06980290a6e40c207ac069001649d40698eb5003e3b1c2a987de811308c4274825d0b2615ac1d8837b06d500561439348801b3adc005800d011200547594089848214dc85c40158b56003400f8ec7001601ac7208eb5046e005481f837b03424c941c483951d823af41d3855305e20dac37b86b3040900360448d311a5e3afc00f85ab1d8e0ed400a800d1fae0dec1d586471c9208fc75a932507120e547608ebd0aa60d3c1b5918d0671003617982ef001a3b02079c385076903b63238e4906a20ee42748ec281b70a0c9918eac813b1c9c2be408981123acc28d809d1a763b1c28e8ebf1bde16ac81f900904de00546ac409d8b560224759851b013a33ec763851d1d7e40242a58def207e00542b183a0813b0224759825f0a36002c00f8ec70a3a3afc3b380292061022628d824114a6422c2d58269044a15942a54081835e079a037cead02de2cf2019c3ab1d8608c429d835100663ad4049806f1d664cd43e1406f9d860d4487188631d760a647569005080e05bc8ce4033846214ec037908b006501f61a88353035501c601c82310a761f0c03e8eb30cb201a4355800b0462386c3e18eb524ea3aca037c3510f86369a011c12b0252105420e9220803f007c75b80231d7100ce99a8eb28047002c3238e49004607cc759824f0a6242e2011c3471d8614ec2cf802300663ad432c80711d66093c84040338c8e39242cf8009001634c4697843100de020403e9005006600ec01c837902563af4758829d052614545f190ff077101be1a983511d7a01bc75f40718012002c866876f05060de475682871d76094417289388047191c724859f001634bc04d824b0e4602fc03580011d5a3afc0118ec3200a101c0408db524c23b04427851b265a0cea037c2f50f39007e2cf8d311a5e09141044015876a125c1dc40118052027476083a30f3a3afa004c02d01123afc0388eaf00120ea41d180f31d89002600f80250016034c00880091d66022475f80151d5a048403780db01da3b1c28e80071d76090c1248eb71d6a4cd48a086a30dd241bc2968ec11ffe3af206dc01100123acc08f8ec501123afc00a8ead01b602e429d8eb70662091411f81231d8e3ad4343851d148103b600880091d660054756812101b609441258ebb1d6a05bc14390da80df00440048eb3023e3b140388eaf002a3ab409080db09023b0404a806f01da3b1c1288ebb02de0b12076c06f00e23abc08f8ec509023b04239801100123acc0448ebf002a3ab4090851d000e0db475d855304923ad2037c011023e3b1400a8ead01b602e429d8eb70662091411f81231d8e3ad4340917f03b100460048eb3023e3b140448ebf002a3ab40058401080e3b0c008853b238e3adc26e8331048a08fc2638ec71d6a147441e91dd03b100460448ebf002a3ab42038ec30802047c76280711d5e007c012801102de3aec6ba84df109240941688149032900460048eb301123afc0088ebb00de090c12482511d6e3ad47638093034214745f9406f81ea005475680091d6604f475c828300223aec0448ebf080e3b0c08f8ec5001601bc076869f04d64cca076c0091d660054756805f024247843ed8eb5033a3ac48c290891d6d01be200800b0a3a18e4763401181123afc00a8ead00123acc02f812101b60a1c07681dd225a469460c865d22b60044199833500de1ed40eb933080df002475980151d5a017c06d801903a21914037932080230054756812101b6306402f912d22b6449c0048eb30112004475f413d81da04f207ac11f1d8a01c4757802d01e903b608f8ec500e23abc01680ed01eb0254079cec1090240b2076c0ed1d6e002475980151d5a017c0908019225a456c0798ec704963ad4536876e81e7022475f81210a3a4cd40ed40ed80123acc0448ebf002a3ab402f8121048a08fc7638eb50a3a024c84a883c8013047c76280891d7e0054756805f0242002c09e8247049a09041278eb51d763adc763809302de14ec33c815303b200242008407268a131a004c0ed002a3ab409e82411d6e14ec1268ebb02de01c475780f501e634c46979145001107660388eaf01123afc23984810f063b02076c13d048e3ad4049812104823adc29d80151d5a017c1268ebb02de19e40a9824f1d8e047c76280711d5e022475f80ed0802101c76184df13ca409476084730f0503b609e82411d6e14ec00a8ead049a3aec0b782471d6a024c09080db005603b209ec11f1d8a007c0128d74823f047c759813d049a471a09ec11f1d6604f429d8eb70482471a09ecebb01123afc06d80151d5a04f45658c13023e3acc0b8840b00be04848b282351d6a091c0ee413d823e3acc0ec8eb70a760a0c00a8ead02e2022475f840b094601c475780f5005607a40f28e8d0011047e09e8eb701123afc08f8ec70a3a471c0448ebf002a3ab406d823f04863ad475d828706ee2b2a08fc13d023e3ada0eec02b0126467a09ec019027a4c8208dc51d266a046a09ec53b002a3ab40b880891d7e102c090802b03e6046c28e8ec7027a024c9608eb4827b0054756812102e23ae40448ebf0816036c7169165200a0a0c1438ebb05ca476208dc6e725260cfa038c07102363b1c08fc01f004a002c12280d280e33adc8e3853b0236) (ReplayFast.packedGroup 6 0x7840da4419a2b22b941ff441588ce0fe21f3c5671a650e2607a832686ef13b490d436f99ca18321a2c59f1e750d0e734850086770b5487041a9835214346bf43398922158c1b783170741095e0f780d704ad0cd627885710a450cc62b68e051d9d01be2b7806e863b0c0422088fc86030c042228451183d0c06472843711cd0bee6949201184224042218c8085df126c1fb42c980ae4c12162c4f321650a769808d2a853710ac0728d0485330aa4155824d01010a4e288854a84d71254579425d89da046a125c3c51ba60fdc02b8327005a0bec17b82f5084a10ac0c2909102521a5c0418866848f1d743a1921a84770c1c963423781fa2b4211ac43d0f4508660e281c70ac246d2104c59d0c5507b620c929e83bf321c96c8dac83bb14c49454151829605440c0848280130e9c00441db83b6291451c81db061228ea0edc7bb14710766318914b1d9d075e437863e817b1b8432d8337017a01ea0e8c0df0cf906be1d28faa83570154028816483470c3c90c419581d63a7a0b7c5612371052602780b0827b2fac67a412b8b76171480e4123898a061c36c41218e6a1afc2da8502823f126c89c411b861e140208bc31d004104562b3822682270b3c68940f5805a007408240ed81fa273a06dc38b22e9031665784a919a502a60c0908281132aec0448ee302723992044c137026a395203ec5c90bae0aa203cc0990a9d01ce13282ea80e315842b383b480df13b4089406b8aca1462034c30706ba473a019c4371df5008e24e91c8803f16ec6fa4015893a02a418e83a0802317542e382a6801b0944875400b803a0dca004c2f11c8d000e26f89e48003007c0008ebf00d6191c724800d00463acc0f9853b001600240198e391d6a005428d90091d7a00ec00186f50cba456c03c80710edd000e0008ebf002a146c81882ed00223b04763800b00d600240198e391d6a154c0018d311a5e0dac1bd83b507661694808401580223b0476380011d7e002c0358009006638e475a855300463acc0d0800d045a191c72481f322821a6c8a1820480130044760809500023afc001806b001a008c759822d0c8e39240f9853b001600548f080090ae5005600680231d6608b429d80111d8202543238e4900ba000c33c81531d8e365435b80011d7e07cc2bf851b206201f417680891d850026001800d00463acc11686471c9207cc29d800900161e2c141801480673aec005816f02e63ab47628bd50846406427086d9099500460008ebf1bde146c0088ebb00023afc3568003001a14ec0118eb3045a10040038ead08420bf46988d2f206a0024005812905263ae2008c0011d7e0bf4001806b0c8e392400680231d6607cc29d800b1c723ad48178def0a364cb48a08c571d7a433401d865920820d4c761841b25c63ab40b88ec48007000475f800300223b1c1d386f88023000475f80031d8e0e9c76084b70d59000e0398ec5001a008c759822d0a76191c72481f3000600cc0378ebb00023afc0358011127900ce0008ebf00d6002c1648ec700663b141d28ec1220237bc2c1834280670b2476380011d7e105c002c52f0691000e0008ebf0012002c095842300e63b12000c0090016000c062800080070024005800505064d24034800500663aec3238e49001a008c75981f3045a000c29d864f001605c47628eb9268e472a038c2830012002c08a9348800b01a43238e49001a14ec0118eb3045a07cc001801f1d8e193c1a78ebd000a01c48928fee80e300240058401022e444a002c0231d66000c3238e49001a07cc11681db219a196435186d50dd201a429d801f1d8e193c1a88ec30012002c03c8005067e10040958ead02e23b1480c88490b2618b42be40698012002c000c00117fa01a2001c51d000501a603883a307523b040348ec480e300340118eb3045a14ec08d800280d3191c7248071069e4d1c0344071801a008c759822d0c8e39240f9853b0f86000a000c0010007007c76340018006146c3238e49001a008c7598ead045a07cc29d800b0f860eac08d835100024784200840b1d863ad476284dd0772132c71c86d880073ab400680231d6608b43238e4903e614ec02e801f1d8e14741d5811b104e1f6c3c587310006046497940699d7a0e141d9403382de036a011c069048e3ad41278ec7001a34c469780231d7e14dc33b90311bde0c0476085530066218c3f481ad1d7100ce12a86471c923ac410f81f513f9008e0118fef00d2091c75a824f1d8e154c011800d0a76191c72480f500663ac435c80710b2603b207ac6471c9207d47588033834638aa011c6471c923af41a7802300d2091c00682550066218c9a58eb08067191c7248ebd069e00ec0118069049e3b1c1d582471d6a024c1268ebb0452003407a81f51d623ae4019861909d2395c1d940f58a76191c72493410c99008e034824f1d8e0eac1238eb50126093475d8229001a14ec3238e490a3614ac0ef80f51d824cb475e803b05de0d3c0118d7681eb3b1c75a809304aa191c724855305e6008c51f834f1d7a38ac10f89fc8047146c1d5853b0c8e392402e8009001634c469781f51d623ae47158ebd069e1d8419c8ec3224e008c896816f1d5901a6034800d0a76191c724805d001634c469791011d82025408f8ebf01ea0e8c17981f5003e3ac475c8ec720fe438c3e7829905220a6c118851b0a56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16044304e419a52087a71dc58d0c793136626898a9c730f143d24a3f947e18ea70fcd4d251d386e0c384c69c0b05dc0974de7893a37941fc83cb1b8931366f3861d169e0c0424e8c4d0b3a40646f18d54920f0b9c4834df5831e0ec26f3c301169e31340c4849d0bbe10846f187e701a63f6c2a34de38fce321a25ec4bd0c7d37760698c871fb537166078164989b31341d84dc3a04a18fa6dcc3fd23b62d1a626c18f169d30c662688eb088a30c26dacf3b21f216326d8c5f7147e3cea6d7d0f50da936b61398970935b26e421b89ac957704647a8480b90162aea51fc80b147d19f6405867c920f202c4834631901618c2327c80b0c9d369e4058e1e8393202c0e441959016065227cc80b09f11e9640587a483bf202c0ef4d9590164402006c80b0019364e40591ba9aef202c6dc4d7590164afa6abc80b2231321e4058c868de7202c3794d4790163b2a603c80b180d033e40580ce9a63202c6d6481f9016207a425c80b109534be4058dae9a53202c6c9418b9016062a679c80b1ae93366405905e81a7202c0694031901600c25b4c80b1fc92d9e3a0921a91c70c3c471480d861e26a239fc6ad0a79112e14b92888843159c81d430199e61874180844b0842112c1808b4f142a33cc5b48b7116ce06ec66c8b6f061e285428487330e761cfc384922916d612fc6f4880d15f533a60dd8a14823716cc08d480d9e76426c2b4837716e5112e1808b6916e233cc30e8b7708962d9c24885ad953616762b38af2889733645b783430896230a1a1c30f1bc61cac3ad84d1241a1652180c30106862a6c685898a868733cc5b88301169e2de45b48b670b3a202c5b4830f16f2203425c909b16e60d0c97b8b6a8b3b2dbc92d830f0b3a16b42d790630a010c065bc8cf3169e0c042488b69101a187454d85670c5633a46db8b6e99d3202c2dd84b9257d0c065a78b6919e62d9c1808de909720ec2180cb7916e233a457d85e91a52063c1804d299faa370a68bc45119e9168615882cf15de1684175480583762012685c61d260e16ec2d58bf905860694681c20d2582092431e4479815a473c0b2835d08f133ce54d8d0319e618742ed93071315340e5b48b4f16f2262c6db818f16dd34062b380ad04491d36329874d0b2d1e461b1879099e733cc5b34cff90163962679ccf316ea2dc45b48b6d0e2f0c3c1b18717241a1e42679cb6716d22dd45b88b6d16f20d8c18783bf0f2241a42b48cf299eb3f5471d4cf396d2496c21b880316d533a65b88b7915f62dbc2f4859c98530c8487683fc983b30a460e8c4c99b317dc480c80b097243bc51f88f3897218ea412c8f312011e2e0458a1486031234218878b104a0c02657c31505dd098640580ad17f2098424f86f302c932068688ea28a4313c42904c7b9f863e4c28e8fcc98af13442ca8c49894647c2620c43d25a130ee7bf8ea903e23e7a61bc1ef1a1530b677b8e5303e23bb2610c5df092a40ea60fc255201d306e2478ddc9833488c7844c179cc207bc72f4c1383e23caa606c5651a652ff62ee85652021148e21e852297f302b408a40b9817201ea5f9cfb71e8d2f8e2fc861a97ab07d47404b9b84921e0a51dc4ed14752d1e24e83fe967b1d1490d41df83be321c6ab43d7891a12541eb4b398fee020a23fc47f24cd00261bd800895a30d8c6e24acb892a0ffa55dcfe507f92a162b58a8494db018c1d59128948b18848d08222948310dc2248a5e947f003431f4a3b8e721bb43a2850506ae07c42924a39873a36024f2c051038d246622c8441123108ce1f98108840b0684119820493a7101433c49bb9836318c1868c7a927b13b40dd8504927343ec677492f894e129461c4889879a10a2076c0ed111122f64978939117a10dc45949398872114459c492f91622c8c2228b2c920f18f466c863e91e710048d48c49087e23ca480d1a9123630dc22a8cbe91fb02b42b391a691cf10d4829925f06a9222e276882e90df0b547ed4857a5b6174c6e8403f807e441c89d484f83e6076a424c097043d20f64e9844d137520d60128104904f00b400e810c8ff340c48f4464d80fa093432647ed80b2145441547e981b23892392c09108ea0e9439247df833e06747c147db81aa42a23e7c3c51bf51f0e381906a8f7724bc44547b584da087a3d8c5d50531029606b80a48f170f3425f87ed0c02357c21447838b96170c2e885d7240505460a884888f03177c8a6477f97d633a219ac5eb06691df621a8f568ecf17b47d6476182f6345a351c0d10d4504fe0b5813e8e630e8c8df4415892a1052095c49702551c9e24d9232810f4314043472381aa4a8237cc26525211b9e201913e8dc315846f346d5891e36c235cc15f02911ade1e292c88d5709dc41a42ad8ac20ab2351c2d124111a7e18e89068d3709d4890469785ea0bfc1fe4695985a31042548c3a8d0f07140e381a5220519f602a90708cf305a495941c980aa00c40828fa703920c6490f466180a60bdc1c683268c9f05fc71c464d8b92215a31cc1730c5e43f2318c103020213e22dac24d03d50d0e276843706851676187844925bd15fe9168bf88afb118c12586de8ae71584699453b8bea0ccc27681d50a4914b6306877b0e5e135a293c58115dd148e82b87a28a07069496044b78c3a34ca240c56104ca08646f3434386864142210c491227110762af91b8836b) (ReplayFast.packedGroup 6 0x37ec7598838901b26ac40689b091c7239447188ea99c310c4691882498fb0ccc3bfc4431f850316062877e98cf319c6518309061a31f2633c30b061a319a66dc61f1d85333e21d88b49997354466d4beba3063bec21744a589961212062c0c519c21294665477f818a33c209ecbeb027a1dfc2528cce9a5734ac2154c97992e0c2463c4f8986160c346304a5194a2129c52744f98c0a13e429e4f65a08a3b5c68247a59b461e940184f31a4de4b52741ce4f03de394244fc89f15aa113c4544e7d805a0ca26b3c3f70c52146265fc49d093e0c8a628c20d0445294e3c083269237459c33f46578cae294a412c91b10491f46177930916d11f1e3e887c6923746a448d4bd5898a2f52624cf93026e3cb23c7c78f1891306673f834d1cf92f5634a8fca95032a047418e7903e63db2540cf8917aa3d92538c0570651298e53181f31831298e77f81331e6129565388a5514c62a02625c2d101a524be4978e80985f359c0f9892f9f360d3c7ce492d81a2064a432c25110c91a566178695125e312a1b2c36521e11f463e88c50923724b422a843b123524b64968443197d35ce18d83b09a73158c69c4c5b88163f1a535d289253e18fa525ca4b06c629aa624cc491f7928165028119149931466288c5a9abb07849704c99848a1632619cc99186630942198c44993332646b98435197532666ae8c9898933a541a78fc291cf0c349098c54902b205462491528f8f1f1c62c45958612239a123c2470b29422e184833311cd202e30189008c6735dc067886686bf18cc984831b0936158c1af91a700a2202c86c80aea113116422089129f530f1c7d482f70911364e71484f91b25415622984d720aa3f9a0e0c1c12495420e2348f92a10314642e983fa8237046c93e41c18382202a83fd06b17f611e607c8478a0fb026c04b8224a0af1d7c73d4f3389de408482b90f0981713c42b8921a967b3ccc2788571167a1de2601c56518052e6e60580d28b97172c9608b9b0c7941c61e18f80a0df13bc280918b0c9541a618d8c1aa0c709fc87850618ac63c127d4c3c720c12be648488f0886f21ec21b887c9103220421e887c811723040458459169d022e0458b5e945f127c7d6408b81162be232ac4931f59022e4c488c11532022c51785651f5217a430687730d7e2d4c2f4860b01fa19547518307036e3c126b2cbf91aca3402824c0771d293ea654c808b145e2d842f4860d0ef2194c24e85dd0aca40ec8f38b64945f022c516c60b0aa1022e04589888407080c0f442bba5de01aa045c08b0c160aec515c4991f59224608181011aed0aee54c860b01163f542f4860d0ee61afc15d8a2d036e3a8c238910b0a7e218c5158a2f01fa2242516c55d0bba026430e8d0b15d6206c1564a2b8b563ea24a2c3410a99022e04585e90c1a1dcc39a89a3128a43c2045cb5b0bd218343b9873520921d2427790f11d9e06dc183855b0bd213bc0458a2d248628aa824cabd209243c282fd28517f1130e26180d2a0af06dc183855aa0a718742b9504d85fe0fda257c0d5095d3b1e2798ec68543172c1504a3f8c0228fa825c0d52569343e01692388e4f0f243934049809244c231bc6210be3089c31b8224809300643f586230c3e011c0248dc484af08b412b457d8bf615f2257c0411a1d08e60b684ae83a304e40e840078472001a290c5f10a41156e680855b239d410622c8441122d40fe2b08d3682a30dcc0a8432b80ae0caa47bc30d061623da486c44d08b2243281cc30d06162df2484c44d08b224227ebc02d06823f5a812c453203b11644664479860e11e265bd1ad196d403e2b68766a00b027c1c14217842e02ca7f7c12d251a0f2c3e94f2f8bfe2402592cfef1e5e2c927f7c449087a2c8a656c5e70bd22cd249cccad12712e7e5d684a5173d3cbe21b8b329ddb158477686f899073cbc6414cb981fa22fa062c0c5094e32e2762d31d1d893f960168fd7879e341231cc3ad0c713f5697c80989f6f3bb41104fada37a02627d5c2b92216030a7cfc1511bc93e0e2b38d389c73177c71c486590ca0b82568c0fd15a13ae68458eb885af0b5c0694f7f87a220ea16ac2d50b0a438275dc3191d75311e6238c9b08ae2422726c6110ee61c0c35f8e4d05013bde06882689d733bdc0f34a4194823ae275dc4f306423aea7abc83b02093cae75e80829df7061c2644ef78482088241dc60910753bb678a82229d970c846bb4a639b9e298a529ca5305d53b1e27a87f8897b180c16b84bc9d8b249c22489029d8712343154ec1878a10ba49cc93919a105461e3848f02a2039c2444d5fa4ba357c9814ebf8bbe187c1e385d89d7b031c0434ebb8bbe2da46c94c839906325a75cca4d087a2942150c5d7054210ba0c0c4cb030212224f2c22113ca088a75bd15901853ad609281049d6743a41fc4e538bc6394a3e7c6b708c20c9c3e74c3988b230e2660ceb31982115c48e4eb3887a48d2758c18701a528fe25d8a3e8d571aac9324eaf859a034a3d2c3cf0f493ab605383269d3f03e49634e8d9c922de2734c1790325396623087ce9caf4a7c7a34e499c922dc43c5cb7509de178c3c54e53894e4162724c30116f530be34a84a7095630ba087c493021d1d362b6874c88f3127c23c49ad935a26aa626c5df092a18745a6430193163134180861d0ae62a6a36cc6d90a99391e2378de490c3)) (q (ReplayFast.packedGroup 6 0x2e12261c4c314490f7e1ef844d0116057437f80f70aca17a4305852d0b263c1430787730e060c1c7d144c38bd2183c3bc8653098514b62b285dd0a5a40ec51281610dc114b630580990a59155e6238383130114b652b8a83150e292453491df14e5130e51191e71451112655492e515550f7e4af815d93de03de2f4844d01ee1bfc0ae83df09861594939860f0ee21b1c22444c3954a115c229889c87bf057437f844d01ee1a8c2f4860d0ee21b1c1ef856524e611264b98c0c87bf17a4306877b0e5e1de43298aad15562a9453289511231057622680f7093a05742188df31bca05547d4415d81ee113430f86ff0d4630342f4860d0ef61cbc3bc8653155a2aac5528a4116ce13448f38569094641ec55840f78bd211342ee84490aca258493980f70c1e1dc43638973158e496a07bc4490d46057403584f315fa17a4306877304e611240ae806b09d61da427985dd0aca2584939844d0ee21b1c4b980f7158e0efc1ef85e90a590f7e66a8a6519a5057607b84490aca17a430687730df61a8c0ae8c1f16f90576045815d060e03dc4b085e90c1a1dcc381905117f60f7c6358c73108a18045328c7114ea130a1efc5e90c1a1dcc07b84490aca1bec3518c1e82bb03dc4b0844d089215942ee92730bd218343b886c712e62b1c351860d0ee61bec2b2815d183e317c63441638c16153a0aec3070c1a1dcc3a487030aca0f7c5fd85b302ba31cc63b90171e26155a0aed0930c1903de226808b089215942ee896124e617a430687710d8e25cc56387730e061a8c1398745207625a4183806b0ba617542e384f709e6340c4e6808d044205740b1896304be03dc8348e3a8e8b17a4306877304e625b4183806b09d613cc3b485e90c1a1de43a289a9077e25e465449a999ce338c6058cde9303319463a496d8bd218343b9870312da25e45fd8cd720aa30fa4bccc9b1ca6324a4b9c5cd010601ac15f8ae517e2030c8b3919b0d0925b66738bfb195125a65d98bfb1729258e2b284f71aee029c4e649618892257e601844c88931bfc4b08aa5153e11244af49618d462ab24afc5e91556299430687790ef6194c3978919154a254655485ff18ad24662f4860d12321de2351c44d0c163f54226860b15d62544515808b0df2300c04c86a3041925462ee844d0aba45cc29f803d955609cc5548aa3007a2a7a4a4c60b14552466558865323cd1bfe045818f089b1bfc48c844d15d626244a886e11ac214fc4c4894b04ca25224a8c91912c6113648c844d0dfe14fc57581e91312182c4a882650dc2358461a894092a311344ad494983d2182c61a49479bc618f241ed2ef0dc1113648c883d0bd21bfc29f8aeb03d22624226860d0ef61cbc4a384d712a1251e4a3909b12d1251e13286e10ebe327c8148a80889b113422489ae907b1bfc48c8aeb107a262448c86ff0bd218343b987030a7e2bac0f4855d0bba182c66d895f04ca1b843af8c351292251c1848c2a92bf257c4b3830912c120f629f89890c1611344d98947136a26b44b68b3d107925b6401858512da083437c496d9bc6344a37fc6ff1306246437f89cf0dfe25cc13985e90bba183c3b9896d0e06159466d89df077e1da4275806b136e0c1c22683de92e71bfc4f19055136d1bfe48c89a9137e25d44c0897312b617742b28cdb12f20efc1b189c10dfe25fa4e0c4f300d625c4183844d23d526fe4d4891912ea26a4305897312f61124309895b10b61dcc2b282550df642224d4c919135217a430787730df626f48408962935317a4307877307621de43a287030bba42544a489c3243a25844e0856509e6336c03589a9137e0c1c7ce50958bd242544ae509ba0aa257a84ac60f21271dcc37d90818aca307a4b3c96319b62fec4b35069857e42b2614cd810d72420260fcc1f0c16422248cc943131230a4305906912314226113809f240a0e0a834c6e10df209943af9297186b0ae464f4c2992be4154614491992320ec2614c91912d123c6478895e923312542ee895d0aca37f466d92730b9e1734614806b2002360434886cd044d21ce439845112c523c622c88728fb7246461a844511e119a633487daa0c32d545a7833316b930ae4a78bfb1295309e30485d908560a5c0414af99b022732484caf912121144613490d921a30ac22888f49fb715742a74fa39432285450e8f9d889a2fea745c48d09091f1654087c49d0b14a48f44e7f892232c23dacb8706c62ed204bc09b012e032c3da417d914a05f26bacf15220533c62068e7f03de3a2a658c61d1961339618b906095ef069c57b4a4194822aac5328aa897232e445dd44c3898635d265dc72b0eb6315a5c8ca651779085e028821696cf33947424afd97222e4c5ca8a6515f92b5e30e81b31a0529d61688fda94832c1c9728b04938f29044e283c3138d29967428fa32439275e277925716cd2206440845713ad29061df83bd13a9275e22289d686bf41a41af490199e22402452d231114a111456b42d3948229d4532843314b1052e169814a925732ec222892a9f370b946e148fd893e23f2761c30911f130766338c1c9c373cec70d90648553180c154933d0c7d387e233901a9aa307b40eb41438286424c31e419580620654072842898cb2fec6324d2380520ca44214c318c1642246184cf18b92387a630cfdd0ae2495c3c44c5f98c2394c62f49b1892a) (q (ReplayFast.packedGroup 6 0x46643bc865323ce2ab2392c2b900e51b6627f86d88dff12a44ea46ed861a3e7236cc98d0c7206dc4b785e90c1e1dcc39a850906163922351c1490be118e611589888b970c2c61145c791f2240c18488ea88af23dc471444d903e39021c4c3f91d660e241fb432d86361f420d8c1b10b950b860168f7e836b13ec0da42ab879232ba129c61f0c3a401c0418253010e45b43ab414f8c3e4114041861d1df6061c2668243065a0b8c2e8814f0b8a0b8415591170b5614dc2a7444982da1c9211ec23d0c7111061328eec85770d3c711422b84560aea1b6c60b0a9108ae115836d08820b54224818917351126115836d08822bbc3f381891a611106115860b088209948528c87019d1106115836d1bc61f9c30580cf031233621b6c2bb12ba182c000822b214a321c36c422b800208ac1b68bcd145206ec5ed8bc309de35f422b88d886db063c11589a086cf287c6e38bbc845708ac150c18f076508ae1508001132e46643bd872f0ef21bb43b986fb0e6a26544c6822b13150a868cc87730e6a0004150899706ce0db40dd843da1e22e121b6d1990ef2194c52491e7148d0d9e8cc87790ca61dcc1b3836d23ce254a1b6c7350376371c284830b13690d9e2f189551b36279a08dc73502350d560dd903285430a841b3836d087a0d5450b443d8bc623145be845101fa39340dd8a1686db0d9c15086e11ac215841b68d3702de0d548ba8a230d220d8c4a7436d931e345c43b43678002265a1aac56104ca1be43708d372342358448d8684864324ac21e8457122d0aee0008a2c85432ac41508a9d23321dcc39a82bb13e6490c4fe42bba3321dcc39a81bb0a120c2c54d422b911608aa150c001154d08ae22984d10616490c25384a906fe0db41aa411b861e046a0dec45309a1058e3058e88819f0ae417540cd9f12325a060c60b0a9900460f5824d05d5000630580cd0002004422084f300d614fc04b80c11ada0c64067860709e60af457280c31aba3aea060c01109e6110403585650a7e000406691e30c0e17c40298367064a088417a826d1a76078c29e409f8a6e0a8203cc61d18190046008816280730c6419087bf019e343c6bb8ebe8023033403c86030c3a0aec11580010bba182c2ae82d5088215cc5758eb90072146415e809f0022060c5cd40398c3a15cc64e861d0ae62bac2ae8603050613fc75c847115ca0af474a91d11eee3e4c01c8d030fbe3e840de80c10edd11060008a988577058c4a4822a80f308ac3058078813f0af404f425f84be111422088f484bf30e448e422b80022622106c5d311224b1a04fc5d30b9a1ec2000c0cd0c16000421882bb0c3a027c0c78c9d0f4e46a424e8ce11ba60404296409f819a0aec57780010862182c224820d193a027c64c84f3045601ac6c08ae504bd08ae5778c9909e637a4301861d211a3bdc0a18151036a131c75d83c51acd083622480010862182c106853f0aba1be43708c290455112606682bb0c3a00042ee860b022608342b28dfd0d3d0aee224860b05751126226820d0c1609942b28f051b0203342248001089a08341328255121223bc8c4890c8aaf0f1418c883b0a5b0c8418c863282a33e7c6f28df305ee0542226c60b013e0aee04c83b4813f027c15d820d91e2000204fc0010c16083404f8565044e0884000860b193a11346c08f04889b15942ee8cdb24e62bac937808317f9027e000860b013e08360c78c9c813f21cc000c0cd041a027c0008aef0bba329c30e8499254911262b28f0515ca097c2a743eb893a00640818dc4813f0004106809f093a177432383eb0aca18ac60192730707020c17180c2813f182c1068099000209542ee83eb0aca3c1418391e3031e273404f917307062f6c5cc8bb717862e248f78b7a870741cc3b986fb0e06155c80b838287d7182c1068099000209545568ab1202e2aaa106c001019a1124279895d00d63604572820d04bf1594112809b09e601ac30385dd1ada0c6406789cd1d7e49cc06383eb036508364ae8565089213cc03580011b02089412f91e304191126000860b12ba09942a743678c0e478c19282f523424b0429e400186ce000429f8df486cf0004279895d0aca089c6c0806a836b09d40da405b8f4a00c42eb8341085d0006305800100b63f542a7405b8002016c15dc3b30aca089c2ee8dfd0b9a0aea02dc60b00b6153a152c3c51ba63acc152405b876600042ae805b0c8e45bc69b42a581ea3d5a12dc7790ca611245564001889a0004066860b08e20ec4575809905aa37a40f3817b01a6191c3e2420ba49e4cf41524001889a182c000854f0aca082c110422b8a9e082e57580b5925a0832000c60b0a9e182c226847115d6082c2c980b50001035e25f8de88003042498c80011de63c0c784819f0456035c1b3825a889b182c7ed844d0bba14642e69010889b058c3058a2b0aba478c57c81070a5a478c572820b0c1611b4226452d819a182c08980991b021b8430580cd022602642ae85dd060e2ac483987730e06259a226d3191e12396c7798f0301b207d471243eb87d618aa0aec1850f5503de16786031b4d033622685dd0c1603dc066849d1faa05742b2903b160e2c2458684c390d6479a1efc2b90185033607b86ff0c16033407b86ff0c261dec39784d71601057654480f7889a177430580f702ba15941ef849d1faa40ec26143838706) (ReplayFast.packedGroup 6 0x1dcc3818719261611e482841a185e20df40d78153a45e028a043c28302320d2470286191ea5018600d92b6801b11cc2624009803a00a4017861d20020a24127867f00c2020c34880c705b649bc34192d503421d34328800d0d06188c34e8e330a2a151435a868d1f5a054c004844080c319fc03085930c3e18741ae86af01b619bc2d5859f011e1a14043869d1a7e190c28e823d200e1a62127c5930c3e18748d081e91c6a1b8c0f286830a36190c041868501a2093c049835d22ea34fc34e86af075e018c264823d0d310a2600e9001018611f400e90010c3a00b401782890b12219429780830d1e351c346834d068e1a4a144c01d20020a2423e861d097a187c2e685c5003a00b4017835d208a351c357853d0d1a0d34256869285130074800861f005a00bc8d086e31c6a079434282890c86020c068824f1a7e0d746a3908522ea1a74357868d0cce0dec03183ab25f605ac6b4866e88fb0074800861f0c3a0bb4016802f08fa160c8d081e903ba1b8c71a81e50a6e1a0c8eb851b0d3a1a1459c80d10d1e024c69f908514da199c803885e8b071874016867f0b062194321837915f60a1c3394583818617342e2861d0d3a1f1c29e82fd097b423c041447d88fa0074800802f097a3a342a181e90cfe2bec50a81d516e512f631185451f5a26e223ec47d1c92182c3118fad131511f63058e491f56182c6728000883b177430e915c830f061c6fc43c98c3617e42a54321893a15f216fc2b101ed095e25e886f01a507b604c895c83c307848ba847d237907862cf86408307067412b81ef25e904062fb81ed0306355200ac2e70c0e0052011c05900a617c200ac1010ac2008c00a849d0bbe078430987730e6a0b7c18391cd07f90b7e2848ecf036e08ac0dd8a3283c3414c2b0849d0bbe10c491b8b471ba6173c1838ac719824b2c1904101802a13fc0e2822b1531008e0f083ed0bbe0b9c30584ff002a008c15e8eb71955008e08085df12a2160c01141e1802a0b9c24e84ff0c1610741fb85cf03c208ac2b981c483c312741fb83c9078a173c08185df057a1aac0f081e3180e03248d990c1158e0b7c3b0859a883b0b9c33e860b09fe005420e8951820608ac84e874d038e18c40f0853d205e1f3c1d9467d8bbe0b9c08083e9002a13fc30585830046107615e849d0bbe456490740238456427433e874d1d5e49a200ac41d002a182c28d80230abe34ca011cdbd20020ebc1bd859f0b561a74342895106ba4cb4850902d1a7e1abc011868d0cde0bb41d58401008235ec19f495181063af4056916e84c306ec4f9401587920f142eb85cf0abe12742ef84ff268640b400a895116d2210c1f6909d04c21f9a4a8c5df05ce167c84349399d263a5c23a8e6e9213242449c8cc6922f177448b452589da14924a7caff1c55060e0c18d50929349447d3492ba1ce42f420583a9261e0a12484c93919950e1e1c38c8a881b2424206892b03de33c42038e60925739dc2038e5e881b10340fa81f31e4120fe0bc817b1aa904de09c883f026e3b82484c909080e3c8c6098e62923b3c0c74381331e6d246e94b8a37043d246600c8e7c922f158c7f6424384864192484ccf11ed502fe2da928b20c901f606980bf02f201f2481c5fd0c3523e647a893706662472478c603059e082c6f444a589261292355c5c90d5523be7c783a91f2923ae1e784c9085d238e2788554914b34a411346ff894e1bfa44ec56509ee06fc28c45d38ba635b45b44891894e41b4835464d8c3e12442ce42df8c9a0b7a269c43b09a522362ed861d260d21ce1e3861f0bbe42c48b0486b894e2112424c4a9108b13446ff8dd8907715bc82d420d9d960832198c5a70a9101a619880690aa9207e62a8a3b0e0d1f7e5288a5a8fa306ec44642a9805609d415447a781ea1c9a355c5d30bae1aaa0aecac102ba1e9a3e2c44f1ea915fe185857f11151efe5e7832707f5172e69482228a434b948fb8520861f13fc4dd830f0b951e9e24787a68f6306cc89747a7878e12921f5c0a707d51e9605681928edf0c341858bec87bf005c69142df85be01f204dc09b10910b9e0b1808a854311c464e8e0a82c70f7c30584ff0542058c1738551015a0994370816f058606941f581c68e8b04841d0c1bb14450b9e0b183df0542127c30582e7031e1d142af87812372007c7fd8dbd0742400406182e525990e862af849f0042057c2c883a10046401c8228ec08e8b0f7c359c18f07710b9e1ef818f0fce182c6f182e70c02241c06742e782c60a841ef85df0fce378c173849f196213fc21642e7914a184c3b987490c1618f46d385691f36391c1e38155155636ac6c5416382c60f7c150849f0c16062488882b905ce007c6258da685cf0a8430584ff0abe15420b1c3df0542127c0b180ad0d660b9c86482c317f24c1c6cb81a5035635ba359c1630c1613fc15c80730aa119f63a6867c82c72aac0b187451561058e35981630542157c1ef86b3093e182c15c84711c1a3c7215dc2bb1c5d1ace35983af05411d360178d908db313fc2a846b389fe28b2150c2a107bd0816359820487bf1b643a6849b0bbe0f7c4ae8567207626823a6c99b07be13fc4b7898f134217a47f9830087bf178c4cd9021060e25748cc87790db2159c3a6860b0ede26743c085cf004245641ef476fa332266c3b9873509fe39247ba898e8e8b)))) (q (q (ReplayFast.packedGroup 6 0x4e60208ef91eb639ec06a8f8d03a21e4c7c9410d8b56327a026cf8d05ee01343ea410b9f1e100435640ff80823be406f83a90142100c11c84731ffe3e34075c6e7214e2a3a020c0ff021a010401d80eb1f1e40bc72c810881ff03ac7c7810d02ce010401d82ff1bf6209a075c10d1f1a059c7c980410076133c050834d02160f6424a83f701d604e4796840725461c4c85e90e71256498433c8f9501fe3e4209cc03b0216043472c91aa8217010409c8ed3064a042c796432582ce3e4c0868f8d069a101c5b5816702220c9402081391da644f42b3832f007636fc6e0900b084d04e60b38f93021a3e341a6832f007604e4796840716d61384213432580820524769832f007604e4796832509c223ba09cc1671f2604347c6834d008200ec05087af1cf61c8c32c90bd02710c9602081671f2604347c6834d0076133c050840717fe1b9481b87150cf2117c7ad863901ce1f82086c03b021a12341928f8f07560cda192c10d07ea01041929314875719f4020810d14723b4c0b38f9300760284321840309b23e52086c3ab1f1e059c7c98ae51cf60d440b38ae51cf601049778ed307563e3c02b8f9301421c8c32c865f21ce1c5422483d9021a03940738f2d1eb6101c33c444982ce3e4c01d84cf01424a8c22d8f2d080246aa1d5c32502ce010401d8d89222e4c541f683ab075e4b6c2a843ab80ae370441c910f07690c9617a80eb01d236fc6e09034808301040af8ed280830c9473d80411f1a00ec0aa8f5b07563cb48d584010ed6035402e84cf014213847ff8f951f22112423a82290f5a062a1d5c0a102d213842748f951f26274c34090c7255a11cc23a83379ffe3e42192c0410d223e3218fcf9704623e12020c04101aa19f2020c0411f26059e274803a8083059c7968155063e10c4020803b01420d4c08e84af06f63e4427085912356182496b876b208e109218fc7531cf5059e0b38401080e3e3c0aa8f5b00820c7c0518665010a391218fc37d063d059e01d804102ce1b94335813901463e3c1bd837d1dd23e420b3c0a1206e19e40aa8f5a82731b9c2708f94823b1c8c06a8d0c8217039498b400fa17a439c19b800f023900ee3588139064a11ac200810b1f1a456473d803b075602846df8dc10d6a3e3c0b38659217a49847c883870765059e0508dc102cd1ad68ac83b91126150c2a285ab193e1d3481846b1827245641d5810b03a60ee42a18e7120611abe1bd83b287570c9409c8470864b3e4c09c8c9d212e3e4c09c82fa82170c9409c810a864b0c947c7813901420394073904f1e5a3d6c1d584010cf240dc3578f930cfa197c05083510e460e5c76946af875604e448c84711b7e37042fd850b8a1649421d5c13901ca3cb41928f8f00ae0eac2358f928757101c5b5835107550c9602b81391b7e37044158325262a03a480484f31b4649442fc806521050c9609c805710560bd419285631b7e37047fc469180ae400233ed1591cf519be05084c5121e3e5209cc1390765117646f845c8cdb028473d85ab193e19a2321c3510341086e1a8840703434bf43914139893604e20b3c72300f63b4c06c821b1f0904e66df8dc1232902866e086471cf602847c98c49027205dc77c859102ce065c83a8c9d07661e041dc41679b8202843238e7b18923e4c09c8ef923561644304817701ca36fc80885ed1a961dac2708f951eb6059c769803501aa39c40858f8d03423e441c383708bdb139c2708e59078a0e5421283b5221e26c2050c4e90772059c76986471cf600d406a8593068e16ac7cb8f850462028487b866c8a3b11c424e8db8835f042408280eb07ed059e0d7839b02ce058419c41af835e059c0b08dbf1b82140e5a683b0835f059c0af8ef909d23e4c09c905682cf1d7c73d8167032613a47c98c49027212f477c41678ebe39ec02e92ef1f1a37040b3817502f605e40bb8f5b1f2a3e2c796809102663be410d86b91f0a0dec1c580d9045e3e4417883a51bae06ba25ec04f235d0eae8008e7a867336fc6e0862a862f0c5c189431f8d5a3e4207fc0ff1eb50c5e27f830080d313bc03443038bba457216ed0c305d50b0e41f819684272fe428182c2841f04cc3344205922e0296311861f03620dec10291a105ba06fc1078515042649bc9608d5923860d74822910b0d5e448c34692a70d0a19bc34e83ab0082381c05242dd8ba217342e285cf0aca12f45728397044e0e1406342058b9a0c7c0d88565040a08941cb8e1c840b188c30f85cd0b8a159428a8843060608141118d590b561b3c822910b0d3a1a3c86f867f0a7a14745e842058a2a187c30e81b106f6451c850910b200e020c34692a70d061a4434c91690fee0bc40d782dd0cfe1bdc2a9820486070c0c30f817901b6020a181c0d10aca088c2d5910b2026030a0d8c0ad093e06c42f6802d003a0c5c19c91cf09d20c0c89a8dc48bdb06c405685650bba4044864926883630ee42a28a2e834b151404c4185968618aa0a1d1a105aa06c46f48d0302860abc0c281a51a521b822cdca6f14c2166c53c8a6f14c217b43948fe9201e29da2f6ca6f1e9e29822cdc43f112d160e2f6856d22e113267e78c5b1e9512f62ee85190c421762256c515064511f6212842707a20de223cc7030d61103643c89aa85131034540417f8972125c2e085bb090a23cc31f817f04a2034a127c3bf0f46) (ReplayFast.packedGroup 6 0x5ec0a185ca8027125c24c8638801f179412d860e801715bc2b68a7c8007191c73d800f00063e4404a80411df202840098f8d0016100400e8f95074a00dc1a98f93083613a479683b901ba05c405185ab1c5a03647c24037803a3e5400580411df2191c73d800f014200dc1d590370cbe3da406c84e91ad63e1201bc00b00263e340208ef901423e4c6ea83dd11c9007600580131f1a191c73d800f00823be40508417083e3e4c1fd83dd06a62392005c00f008240bc17f800b003a3e540bd84e1008e010c0c9400b801e40bc17f834900263e343238e7b00820d4c7c984e90f260ee4010800a803b003c817801d0c8e39ec0508dbf1b8200dc39187f11da500de5b580031f220e9402680131f1a0bc40208ef90c8e39ec01b80a10cb2196c36b86db06260da427f84ab060223d2026c00f205e00740098f8d00063e446df8dc106f60df40598ed28027003c047864700260ecc19e83b4802737046df800f009a3b4c6c4804106f60e540318f2d1a3a004c3f6807b20220ee203dc6470cd9018e6e08dbf009a3b4c031809d1f29018e3238e7b01aa010477c8037014205c493887dd0d0101361cb80530165004e78c90ff0765003e3238dbf1b8239ec00981d3089237046df800f1cf6004c0e98f8f06a23e4c274804d1da60ec42d285ab1a6612b419b404d89d205841cb85028027010477c8037001e004c0018f911f1e0bcc0318095014236fc6e081a124c202f476986e902ae198c7ad807f1ed2037c06c86451f0a06e440d8f6100a221b2007c00f009a13847ca807b02ee000c7c880a1025e1fcc6a98f5b08ea21fa03dc04d09d2003c6df8dc100f60134270800f02ee064402084e909ce3be46e987c90f320b2c68c404da046003a009c00f02ee004c0c9804d0026100400781771b7e3704097807b8d5601043e98f9302ee3be40508191025e41d421b87ba809b004c0078177108d004e200800f02ee01343fa8ac101e204bc2748013032d01367c98401001e05dc0208dbf1b8204bc3558903246e1a7a021cf93008248dc17d401391e21294337400f8c8e3cb47c780031f22010477c80a11cf600dc026800f00f64982007c04d0086010477c8e7b006e003c79680dd00063e447c782f30746018c04a80a106a23e4c1a38f97013a3e540b8828500261a04344819b22fe1ba41b5833f039e15d471680d901aa3e147698211040d02766df8dc101d6474c80c404d808639ec0078f2d00063e447c783a30802102c2038f951f2605ec26f804d066640641a584cb0b2611cc316834701461cc47cb809d0ded01367c780031f2202841a580eb08e60e5c3988ed30dea1974391404380823be473d8037001e3cb406e80031f223e3c17983a301423e340e9804d00863e54200840702f63e4c26f834b099611cc39886f50dba0c5a007c0411df23cb406e80031f223e3c1d180a106f6003c7c6837d1da61d7c0e9804d01d63e52021c04317fe01ee37286e9206e198c05c9270801f3cb41bd8f8f001e01ec76940eb89c20eca03dc0eb00063e44050879304363e4a007cf2d06f6000c7c88f8f0746010477c80a11b7e3704977815702c23d6c0b480ff1f0a2b9473d803701b2003c7c984e90a05003e1a8840700f6003c32c40ffa5de014c436881a81d72b9473d40b381660ecc56380b081670e6c03880b2814716ac2cf831e811f10046c4408583021312023c41709ba0ecc1dc902f1c2e048c24886970017150c23440038016000c769838b0f25000e3238e7b01aa010477c80471f1a010c00580a109d2000c0e986af0239000e00180411df2011c7c6804300161e4c20b837b1f2a028c6b883aa8007011c32380030d5a074a001c041008e3be400186471cf63e3402180a1023a0dec09c4003811e002c0208ef901422b0479680dd00063e540b886f304521ab47c788ef081638b406a86471cf50136142840b0d121ba45ff4047864a002e02081671da603fc023804d00163e341c682f68017013417e81d11eb6002c7ca816d00823be406f81671da63e4c0508a8f0cf602140a28473238901360058f951f263e3c07f80411df207447ad80df014203ac02640ff80163e540e88f5b02ce3b4c7c9835d1b7e370473d810b01b23e141c58387042e3e3c1a8816b02c203fc2d492f082d7100c0208ef901424bbc31c8f8d07ba1174373400b8016059c7698391071e0ce2005c00b232e3e3423f80411df207447ad80df02ce3b4c7c980a11b7e37040588a8f0cf602140b091751a1e14e4239814502d205ac7968f8b05460de20e8c1671da60e2c0e8800b016107460b381571da5059e7c980a10c8e39ec0e88f8f06a2059c39141d186ba191c22d8f951cf63e4c0e893291eb5074606a80411df2074411c8f8c88b739ec06a810a870f36fc1c5904705fa4bec1d991b119b5042e7c8810b076636fc6e08386821739ec085833d01e5042e2678f9300823be401b80a11f1a0d4c1ee807b0cb2197c85e87150dce042c22d433d9cf6117c7b080a10b2616ac2cf8f85193e3e5c06c82310f960cf222fcdbf1b82145422f85a507b218aa22fc51509d20f242a8444987263d8a1ecc3930766125419142f785ee1f3482341239c2e048c26343ab80823be4050840108362b9c79643379cf6028464f879a864b0e143c942399bde1ab4020838501e60ecc29f90ff0645059e32d91512095)) (q (ReplayFast.packedGroup 6 0x22643b38c031192233c277850102360c1c91288c684730d7492e421b8132235c44c85612506232c2538363060a150c468409984361d2439a85e3013243c40db889910ee3ccc11588c08133233c43b860b047218b404c42398986235210dc5e31c9506be0d783fe842f0ac40614211a4de0aba103c1bb111d075e42b800083a711542278b8e83a33bc4185830d1379073e02b80f5020a142c88f414988ce173c30f8dfb082a3ffc57281491e55070e24c8dde8383218c48d41b98612373a0d0c2fd21e61e1a02dc60500b5066e1e78d2a832f22740e0419186923f0a0c2c61f001238f2078c80308ca03c20c0c2b10dbd051e1c9859c80871c0c38c804281f706c41d840f78bba3eca043c51d0331002e53f800b150901ae0dd8509220a0a02002c005171e03ec5b7806b1782496c30987730e06265455281b117060c243e288cc80d703ec2a280fb0a822d645dd8bbf143e021c0028b8f01f617745b78821119a01dc07e806b0bfa0ac407b8bc30ade051c12a82eb0c8e162c73a8e550a1a25220a3c8cd16de01dc04381fb0d521d948bb4087810e26540db8aa501f606c400085451781021e4ca81b701f62efc0438bbb154a15040d880011781021e4ca8a1f036e00145c780fb0bba2dbc552856503622e0c000830917822d648b98bab010e2f0c8bb827f08f21d6a043c82105be021a002c0051782051c30989950ef2194c24e800501f617745528fad1f662efc0c88bc2800b00142a280fa800b03ec5df8b59000a41d40c0400596b203ec2a088cd16de287c03b8463173a2eec00283330562191c1a48e90828f10c40a38bc1030a41d45ac4185828e2f0407d8545177e06064668a1f0a8201ac5dd4147a03a2dba07dc8cd028e2f045b78459177203ec30987730e6a1c0c0cb849b143e06ec2848829132a0c1c07c8db8828f03ec5dc8b6f16b2051c5df88cd154a06042ed81850e761c240cb849b08422ef45e180691329065e5c7830d0f8906168788bbc828f2ee450f8543037623345dd8077028e1cd4090893d154a03f41838185171d051e5dc8a1f03761a940fd82551772051c1588aa50abe01cc16e82cd0f49061607c80211ffa26520b8c6470d1d03ee50f8197030a2f0c0b88bc116de2ee45c1830b037640cc3ad819101f62efa0cbc185178605c45e08b6f17722e0c1858a1f0376142439d87350dde1d6c0c88bbf0a862eec5ac9075056210c4466850700ee2e3c1ab86df06662e720c8d1e7177906160b88bc11042061416f8b58830b26545b78bb917060c2c5808a1f03761424552873d0d8a3a8c46680fd171e414c1d8417196de2e0c5dc830b204a184c3b9873503021422043c8cd00d72c0428d806b17222f02035c06b160207542f9851b248a2e7408c828f0d924a1c5c7800516dd01ae5808aa503aa17cc9228b6f00ee021c5c780fd089e22ac0db806b02e213c45de406b954a1594183830900d62e0c2df899482e33d5438489950b72300c1df8baa810f118c1e28170800b23345dd8b01173a00141998443010d051e50f82e7178203ee0a3854317750016466800501f506060dd8a1e82bb03f46408f5481ff126c07f415783761cd4707414796de2c040ea9245037620141dd88cd00ee22ac0fc80f901fa1a945c78995047640ca07dc82101f617dc67f8b5881f749346aa8b9d160204645e18b9d01f62eac2558e051e9103ee0ae87ab0daa3cfc7a486ad16b218bc26482eb048a1bca002d245119a2c045ce811910420afc94490670d921b2c39a92870e222e3c4ca81811e9200145e184ab17560f1c3d5814702aa193c0698e151dc63cd41268f3902ae03ec0018d271d9100165ce8f3b16de00147a18333177615041b38bb883032c045ce85f5094641dc80d84310822103c5b785b306662eec2a08bb9189e287a0bfc1d502eb000c008ca37002105c696d816d8a8a0ec20a5cf2f1202202c0b6848d0c3e052c47985bb1699052e0b88179029605d20b8c16d21de12e4246863f0c8217242dd858509064a3c0c5927b005a32c41b9416d82da05c425c8d550a8d05c60bc814b02e205d612882d882e305b425c8f3b0aa105b60a584b9091a05b4243848302ea17240eb416d8c3e05b448b8fb106e505b60a584b902da23cc2e4928f1e760adc04588030262123430f84e90112377c454416d81aa1634246861f1bbe12e487c814b01162b0a0a5c14b02d7063c4ae414b831e43bc0a5848d02fe10820a5c48d097205ac0a5848306e600b493d414b8b920f540a5863e82d712e4246928f090e0f4c7f8837282d33f848fc41679ba200020a2c93b0ad624da0a1c92712263d3c49941398312034a097c1631181048e47882a923fd047694b87fb044103c680d85f70c3a176c25d8d13023a4244078802d0f3a109208ec4270e4214bc42e4027804e005c0e1410b9bd2262207fc0a51bbd03763da8bd881ab151406e80d505ca17742ae8cdb075e139c0c240d58c8e15742ee80d481bf3dbc7bc40dd8aba191c2ee82bd01ab030c80840bd94aa28f205cc5dd058902ce7ee878d0669028e54989ec81432804576409d8fa2229a034c56d00d1023e5958b2910922c8a03fd1f516ed01ee2cf82d505ae4382031c59f190e4192026c1d50005011e77a8f0103e23972021c3bf20fd01062d38af28017002c53f403794a63f8a00ec2650ac20b3c6f4860305aa) (q (ReplayFast.packedGroup 6 0x17241218be32036105484b8de5018a48dc126808f13c2277444283c301c50936121861b01f217245f19097049a321491b89da849b425c5f1824301fa2452121c08f17c6425c83a824d0486096c12f8545011e186c07c85c917c6425c83a8bcf07f64a74572812d0022000c04481d5111d097e84b8be301f2186c2e49075011e0934121825b082a2f3c1d8425b82fe2932121cbe320ea004412d8243049a023c30d80f90b922f8c80d909720ea000c0ea894b082a379494c84c524aa3f2c21f887084870934047861b01f217245f1909720ea063c91b8b8f0952004400181d5112a281421f824284b70934047861b01f2172480d825b246e093c52d425b811e2f8c80d907502fe2562127c1d502eb2f8c83a8174849b023c5f1907501fa05fc44742439cae3f2a047d075011e090c07e88748487023c12d907512e9023e12d824f049a2f8c84b9075031e090c5918b8f116210fc0474243831e093c12f824d212e41d407e88b3048622d212fc25b17c641d459480fd1171096e07c861b0b922f8c83a923712fe186c2e480f920ea379420a9237049e09342f0909712f6260c128c56f0dfe416a127c54501f2186c2e48be3212e41d41278415179e0fec94e800515ca04b404488b9116622dc461857f115d093e30d85c520ea093c128922712e909462a29075049e2c9c58a8be31652425c5918b1f0afe2e3c0c78974849f151430d85e10b8a2f8c84b907501fa093c19188b30a8a093483a8afb04a225f4590818f03722d12128c435061a3ef2127d227128225fc4bb897d12e20ccc21a830d103d093680d9075130e406c30d80f920ea172491b8cb9165d090e07e9075117612a4219884483af100443182c70a960994617817d9cd63aa42058ea480f346a403c824d049e097c261824280f3093c18e843100f230c461084950c3a075c6ef85171bf62b2c1e58055020a063c54c40798c1632dc0be80791101093e126831d2352093c2f38991063a46a412785e7031e2d52127c49509de10c43078ff50ee61dc439a827b20dd093682088c3088a2daa121c7db01aa30c211cc4e51bbd04de11d8137047204d460b423b985a3a0c0fa81f31dd508e609b8806843709141214207865e14920fbc3c50535076678c894f1ba9054657291591ba9043e21d884881c710fc8a74099852e214c225407590ee01d401988d304b6226404c88cf049a001409788d900d208ea04cc25100eb21dc468810f025e23642f580750862093400280991196129c8bc409981c62314468809911aa157c9418032821f04bc46c88d10ae2234a071c8d10132235403a8431049a001401988c30a8a233c400888b0afe0d7439d88c9049e01d40198463118e0934002812f11b2230c64688cb24ba21da04cc075049a001409788d90066026425184a9094e232446584631186231c07188c522ee0c243ad86fb06fe08e443b40e3849a001409788d9013212a446484a711960f34251856f0922120c469835d11c5026609792c511b101d609788d9006601d446a88c120ea22b42f78099119e038c2a0883b11a1038e04c88cf00660934002812f11b2128c25484a71192232c2fd83cd111210946af85411bdd026601988c120ea0934002812f11b2026425184a9094e232446585fb11121fcc087887681330264463824d040e001204cc03301c60c1c04c88c509360bbc2e7859d1131026604c80e3825e2364126800501c6232c2538033118241d4456807511aa076446940e3849a001409788d90066226432688c511a6086c0a84075825e2364019854311a217ac3cf8545119e230c44781bb118241d4456827303aa20140ab86a50d921d040fb81f905160a3c29d8377045e01d416080e30af238b213fc31b06be215c02a81ae825f04bc002824d9182063c43b412f90ee04bc4694207a2a6230a097c12f040e2342097c033025e093212dc54311a9093612888cf0066093446488c3118a0c844638717088e0d0c465886111a909462a08032849b00cc1268541119d0936019825b049a23542778033118610ec93f882f0ad21cec79d824f8e5e47ca126c5430065081e12688c9040e0934464824f11aa1484461424f8a8a00ca126c24d119600cc12782510a8a235212dc12f1189094612688cb049e13c430e856b0aaa0d8c18188c4849f00cc467824f118a1c5c19088c6849b146c019861d0926093446484bf1b6a4bfc44c424f825e00ca126c4930c3a081c6ef8898840f00cc30e85db119e226498388c50afe230a097c88d1131026618588c28067234c46b803301322362019c8d7006604bc46787a11182058c57782cf25b2034c447858703763e1c468412f91ae1874097877510ee22646068207046b496c309412f825e08d4002412f899e235c3ae872d0066180430e87a1118221dc44c8c0d24b6077c62b88d48067187401988cf040e04ba11ac61d040f21dc0e18898825f235c0028033119e232411a812f118e21dc3b98703083a23148fa88c2825f00cc467861d10ee303444c403391ae2324019812f000a11bc46482350ee600cc62088cb1bca03e41038120825f179c097860f113221dc3b987190296232c30e83e7118a234c35d9109118100ce46485e7118e0c7430887730e0600cc43b88c51132093c6db88cb0296001211dc8c50437026446b821b11aa15b48f3871f0eb61d6446587351fd2) (ReplayFast.packedGroup 6 0x9cc45581b7037627644b285650c8e023c0848857029234da047ce5b0ce2113c69b89c480df276c024c0490d66150c05e891500de2dac047807715b6191c2b980de80df150c03740df96d631b448a8c8501fa113c1848e5b216e3a8205ec6b30a8601bc05e80e301bd02f62a180bc81df0de40778da2823b04dc540410f8376141a051c37b0761012628d80a30a96012405185db036215940478ac7076101260c780490b9e028c28d80418082152a024c04920ea002c450810f246e2dac28d85db151a2b3c0ea844f01fa011c77f861724f1043e0248b6b20ea028c450807701f22a3413981d5115606ec56c8df506064b6c023844f159d0126051851b0a96043c6fa83030c3e0122087c0a30a36152c2e78303076904360d88df4820f24d42b7814481cf32ec07e87c281c741d42fd818902520f44075842481bf03ac21340bda06217ec83a85db00120a747f240a38a3601bc04788590bb62d32047c00b20ea0b940c2406fa0ea176c2af92270c8e45cc7fd8009008e01245b582c702e20d34346838500970e5c7954049801641d42e28f65215d011e323869280830c0c1d8403b844e012c34340378cfe007e02490008017007c005803b20ea28940ba81d51611007e00f861b0b922f8c84b90750a8a0104023803705f60fec07191330eda00440864037806e01040dd8545003e023c30d85c50b92063c6fd81b9021207147774047806e01040dd8545003e023c30d85c50b922f8c80d9097008e063c6fd81b90212071477940478376037c5ea8f0d1eee37cc4b58fa68083007c047861b0b922f8c84b8a15111e037c227844308aa29346fd8a5e806f151401d8be3212e2dc401b8a610082223a01bc54516e200ec5f1909720ea00dc59a88b700830ccc2218190806f093c01d401f806e151400f8b71212e2f8c920803b0c36171402081b900e64bfc65f8e6880832b640e283330efe02747b94037803e002c01d808f0c3617145f1909720ea01045a58b37006e14445bb9241008e063c69b81091e15011e30d85c5008d0106005803b17c641d40bf8a24806f002c83a8a94803f002c00f90751612007c27f861b0bc2171480d909720ea2b9402081b900e609942b0811d00de327c02c874d006d01be5038a11017a282a020d09717c641d480d8ae5003e00ec27684ff060e186c2e285db038a028c28287331fd200442d58c9f05d6281c50882bf22fa16948088a0a803f023c1838273007613b427f800b0c3617842e2901b2146458c399873d1fd21b1c3628ea30376007c15f828d00822f745008925197e4bfa020c2bf0c36178484b86350812286a00fc00b144a0bac30d85c500e6010465f893e8017007c5f1909700164904037803b20ea004400181d5142a31f4447401f8016425c0378be30b260a4c01d861b20ea004400f8003072607541d8818f129901be073800b060e00ec0379075212e186c047803b00162f8c920810f15f6063c26785c5050a25f443a89770aca04ac69b84430666041c78d410f81ce002c2c9803b0c36425c83a828b0a222bec00f91fb12ee043c4bd40e78b26002c073861b0b8a0ec4126839315e509361ca83b081cf09440c7909717c6002c920824d0b26023c30d85c9203641d47868057251a04140738fc311f23d1c7af811909c203cc7458fcb1f9211d465a42518016164c2ed90150c36171480d90970a2209ac485424da036425c83a8b3b15f6093422188be849b00ec84b901b20ea2cec57d833317c60642005c00b212e406c83a824d167600ec30d85c917c62bec1998191087610d45a48dfb165d0936005907515f6097c01d800b011e186c2f085c9212e41d41268b231bf60fdc6f9849d04a22cca126cafb0b260ed4546812b0c9a2ccc1268b308517164c1e4428592b6063c548425f801600ec087907512de096e0c78004849b111c448400ba0ea2f8c01d859302fe002a121c59b14f5080698389ee828f24bc60c835306a23e62071d15907f5002e80d8be300762854047800b0b123f047888fcd06a6456474c403b81c61ecc01d40df9e1a0d248ac878e807700ec5f18a20817b12a40398a15057e134a01dcbe320ea2c140718005028e06ec0478ea30d821ce48788be320360804121843f126e051c0dd808f02421e2475186c30e121b0439c90f10486382401d80e317c6186c8be8767057e09340e28ad3017a037a126c5db00e64052121cbe3212e3322100cf7712d6023c78680550076186c2e49134828f00ec071808f0c362f8c80d909719d6330c67b84a9028e3f2c8158df31c2232820a3ccc319d610fc49840bd9be640aa01dc03b17c62aa2023c147076100ee30d85c50bb6093401d80471ce20cac9838108808f00ec071824d15ca023c5f1901b212e41d40238201025a022448289371252384448a404781c6023c5f1901b212e1934121403b849a2b9483a8be300220c1c071808f2036425c2a28515017a00ec1d8864d098a0314023403b84b61314062803a84b7300c3268106849b186c2e28f8301c60eca01dc03b1ef207c474b4243898a031478741b98bb6139c78340e3831e2f8c4cc408f811e090c30d85c517c6176c4e580e3260e2aa2071c08f04862f8c0718c6301fa23ea071c08f04862f8c4e5818f049a425c1db901b0a8a0bec19180e301fa32841878fbc81c7241449b8929037223b2047c0f90c36))))) (q (q (q (ReplayFast.packedGroup 6 0x10043a6896b025a04543af8ae5234d045634c8693080a19ca05ec0f5015e002c24f80bd022a193405682e91b8a25ac5fc411580ea01b405780bd20ea012407a84011c0a045409d81c501fa2e3c21f8f2702322a2a09dc1bb046e027208ac1c5080204ec17d8ef281eb02bc08480bd01ea127c024840120ea4a3403682fb22b21a4c2ce811522b2051404e40bd8092100417d80bc81eb04247d38d8d036225aa057c0af01ea018409f832d00aa215a09fc0af01ea0184024840120ea4a3424d841905561db409f41459526363c54d413f80da0124200800b20ea0ba449681e5205e0a2207acde5015e126c1fc83ff0636173c2ce81c50092100483a9155083201b407a813f15263bcc7938e79026621d207ac0f51b1e01d207ac1c50802230c5b883010d2a098408c924d1e5102be0579237168e379c1cf8ffa815f126c83a80490802381420c8145015e03d446181190ce616b207ac44300e902be0a29075093601242008e05015e106403680f5038a05240a88d8f01390546793811900e905260e28b7104c204520a2c04920ea04fc07a8a88827f04fc2218cce827f230c21f8b18827706ec5534115801641d403682e505d2057c0aa8f7b15023db47688f59252e04fc7b340f59f064564349406d9286223c024806d08862852036c88f0092100483a806d0a8203d424e8e050c8e28540238d33221e289408a8119141a148450741159cd60d247a9834f0a223d4207aca190092223c83a814501fa314c385868b027501b6005806d111e012420090750bb60b941748e0501ea04540a2c119140504566c28f4d1e7a08bc08a8f27221639ac09487e31d9904a610e881a822b08bc6c2888f0ffa3b343af815f1036085473587e9123903d62008e05111e071407a8f271e9a3cf411787fd1d9a05840af8a4307fe076c7a840f5823227b2077cd3120c902f60238302815f0c0c2e792da8093012450d808f809202f44a1407186121f12036c0470bb60802028cf83076101260388051009201b432385f90a8241d47eb85430bb602bc742808f078a10ac21480ef0eda03a402b86b705de0ec2074c061078a041407492510342053c798926881df17e41e2842b0a6e150400581d900de220a047c08f0a822dc408480ef00ee396c22789c881df150444140af811e150400590750bb602bc084867101ea45ec24b859d038a19c417480ef0a5608ea07ac543076902be2a090750b22410c24d90751baa4a741bc408f8bf2150483a85db01f23bc478c8dd524560f1457f929d0c46341413c853280db01240288071015e17e42a0907500163f5c2ed854300da023c05b80f51fc625ac0dd864705ca0de408a90331d36399c352828703f104562fc85410a8641d403685db011e1034186898e81eb06ec98c86470bb603d2029c3230652014c08a40f58cea0502057c64700920144038806d0bb641d42fc85430a82023c08481bb1c9e07143388140811f06ec0a880af01f207dc3b681210a6e14a433a86a51ce649440fd8105011e037e35b83b0815f3c6487f83b0811f0f1478c849b03ee1db4759852922ce4ac2036c0bb00da41d400585f90a82176c04788c301be02bc1e28f191baa076494e8d050a6e14a4077806e815f06ec83a840d1b5a02ba035c1bb101a1424035873b0b6e09cc38483e31629037e0dd8fd701f204240fb83c5206a09c4057c2810d821ce46e389b4811f01dc43b407180922642037c2e90239014602490750bb601bc2fd807101f2037c057910b00a203d46ea89cb081a02dc0ea867f011e051a07ac51500b20714240854a80a302bc07c805101ea14543a6886881eb02bc071910b01be03e483a8dd5139602dc0ea867f1e2a0e6457940b790ea03f44ba40af81f241d40a480b7015e095413280f5139603b4443856b0b2e1d743a1921d12dd02be0a480f9015e03d69158a391ba902be07a80df02921d7c54080b720ea272c20680af10ea113c4ba40af8ebe41d40ea867f06f2408c00c80af0162085473640f5816e17ec0a4875f01be03e483a8129023a272c43a81d50cfe03d43a08157028a3bc207ac5fb01f204a44e5907502921d7c06f811d10ea17cc0ea85fb02921d7c06f867f01f204a44e580b701ea152c0a2c5651d8e05146ef40f58ac2151407a82071de102de0a480f92632375478c80b6829325740a486e10a9615944e6800b05c6176c0179269028105264ae92dd0dc2152a094c3c51fd6375206fc0f9001641d435081ad03d2218c0f58a37003600ac01780d1015e04a40e090cf263101c6024907500e21a840f48863146e006c05781c112b902be0578375016101c6037804901be01c20a2ca390a3101c600582e900e104de174800a826b0714132854a80e341d42fd80710c8e19c411d80e301eb17ec83a85db201a11f2071c5131bd6071206fc04901c6400c06f40e381ea40c206fc06f0bf641d433885db011f0a74818407183ee0422037c04910fa2dac037804920ea01dc047897703aa191c00590750bb60b9406f81e903d600ac0179269125a185c93c83d715e601c455040df9d0204d47028e60811f2dac03b806f0092002c83a808f0c8e037c07a82c700c207a407181d512ed038e030810916d6176c0a38e810cfe185c8f28455039e39cc42b88e881bf01dc72d845516660754728892d03d5023e5b5807700de012483a897703aa) (ReplayFast.packedGroup 6 0xa400c8867008a177c27d918f0ff1015e018860900320f142ef918f085501160148019006218242ef918f0335006601890010032396414183c50802188c33a868d0ce60fdc022805f00ae00bc17685f102b61d3c333912b01c21a04322819d033e19fc8d0868280af187c30e83c500ae027c8168efb0105027e30492e680af19cc061861f0c120a0c200851b00ae10bc8228083052a432c33f80c70cce0674342822d0aed015e30f85cd0c12105c8168083052a213429e4019a0fa00a430483c507e610ac98d82f5206200640a79269044209247584019878a177c4338d930c620062018d07d010e00a430483c50bbe049405c80572002031417c8327006206cc680809e818b187c7ff80bd8186424404140b98172040c8008023017a031415e82651e09031625e8226817b049483e8087004600a41e285df0186364c2a640b99d6a013e00d804e812f18e44d3404f809e17c2043c029010e219c05e856520fa025c09284f50c661adc10680c4812f00a404388671d8e025c1f78dde812f00a41e280870172219c05e8565012e13dc0118609057a3ae478282110df102f6014808710ce143c72c8c0d017a376c1d940bd8052021c4338d091d8e0fc46ef40978052021c1e280b90bbe182414c8097092a127406240979bbe021e2e68d6d014a187c011900122ea030c04182e50579008e01483c50bbe118c043802306360c6404b85cd0c3e1b7c2a091572062309a04bc0230aca021c2318029078a219c05c850f20fa155a011c0232456118c1e28eb3010e027c04b861f0dbe02f418a80ad205a32ca05ec6090495025e011922b010e118c1e28eb30052027c00486090bbe0be497f92af012e301c0d98d01223d027e00c81048047021c23180290c120f142ef86290c46126c24e83f510ce0be404f869b00461efa04fc4fd15ee006c3d8408788c600a41e29181244a0bbc6ea86290c46219c03081a90d45016e2b983b08053027c13a8029017a016c23186b70baa35b42b0802301be0ab402a808704ca032206fc04f014e021c49687830881027e13a8029013e02f61e285670156045c02a85f0813f037c014405b878a3acc314849d0046375436886a28053174430485df0052118424a85ed0c5500a605e80e9033215942e88f831af200a419082bc80531b7c0748561005215941e285df01ea016c2c7854704ea09dc0188341013e13e202dc27704ea17542e886090c7618fc2c682a300b503d60148cf281d302f42e88d33033102f62e88f8304ea02f40748d33125a1e0c0e3912e81d315842e88050819309d42e88609078a177c69989e5125a480a05ec0290ba23e0c13b85d50aca303429685191e2a0324174892d017903262ea8565005209dc2e8852d0a323e0c6068f1504ea06042ef82dd04ca4034062805b0a9d00a62e880c9005203a4606819281d300a48d990a503021542014c0290ba23e0c87f8e59092a377c88f40c5824e064a012c2650761006611980c507a2049413b802d0032009401586091c26065417092eb01ea053c07440f5818a0b843048019024a384c97580f512d6363428b92ef218503d61e88277005a182493480e981724aba062c125005a0064012802b0c1240040628a71253a0b24709819501d218840a7926921e649bc4f2916e81d3177c09286091c26126c15283d104ee14ca062c5dd00324004092802d004a00ac30481090466384c0ca8ec701d102f63c18222815f0a0454f806f81fa00ca036c1b1131101ae0b18ec4809306ec940400b887610fc4614009801600241d9400b8016125420c8049080241d47f780090bb601ac08a87ee80d700241da817b031e002c24a80090092100406a8c4d07120f1c266400b831e012420090751c0a0024036804920ea002c2a08323015e01ac20680b703a2110c55d406ba0ea0124036800900161504057810900de01ac5b8406f80da01bc02440af8646042446180af10f610d478b88f71d8502be77881bb11ce21ea005c04908020d24084806d0092002c4e58885136601be32380770886396a005c0750092191c05e85db2022038c00581090c8e02bc004806d009241d403781c126320ed476f80d502b102be005864702120024036804920ea3c5497780b1003607a403788c30666051c0ea88af0b2a22c2004c049080241d405784971c0a03142ce8647017a002481740c592ba063c05740bd8d2619cc203868e815f031405e80f5015e01b4024840120ea0bec0968137026a04ec77989cb081a0ccc1a48f7c82774c6478481f503de396c1018efe826b15040ac93191de504b63d981c4818b1ecc06280af01ea442c05e917b0092100483a896b025a1d347f1909d05f61934036813510c6152c03184c503ae230c2068a631cb5031632385670276188c32680bd01ea02bc2ed900d009210040059075027e150430b82fb028a03140a4d297146e0882062c06d0092100461d890f018a1a54199807706923a920a2c06d00921004005907514d635541a480bf05c60a2209fc06d0092002c83a81451aaa3cec17181dd027e08ea0a2c06d0092100483a813f028a06ec48482fb1e3d051602484011dea3bcc4878439087e2e3a09fc4011de202dc44381bb0bea09cc27790f10e66271c325413b8c9a159c05e80f5015e01b4024840120ea176c210859d098a029409d86470ce219d40dd8ef08277)) (q (ReplayFast.packedGroup 6 0x1614832824910a2088a01dc75f0075029e1d9862d00a2158430e85db201618b41a28050813f00247da4095817e01660ea861900050146028805916ae2e345b68009086227dc28388a280b301445b68059192630040048431144a06ec283892280b302545188051149e2edc04f8059111d027e3eb82de80b328245db8b6d0bee2054186805109fe299c5db80090bee18740788a6b00b20c8c7a0811914b902560288b6d171a06ec04a8b6d037600242188bb70a0e04ba04acfaf11b501465db8051025d024e233800880a301445db8e1f0c3a0ec424d859d1545014605582b300a20ac45184051976e2db427f81bb00ee0144233829f0c8e00245fb84431cf2024c04a8bee80a32db45db8077037613fc2fb809f014e29ac02882b317ee2c3c05b811922163992028cbb716da01dc30e80ab00a202de3238e7481571864004405180a20712053c6df08c60024159409f976e027c0c080291571027e5db84ff16ae17dc1588de9059e2bbc2a585310415025e03b835b06aa1baa04ac94f06163a82049c1c50c3a3e0a048c2cf15de0ac4091408d8bee27aa043c4910781004630185f705720042026c5f7133d0046301808d0b761724175804d010e004413180930922078467986f309150046043804d0bfe180c008800305d617dc2dd861d012203dc3158563155e144c1154091829609542fb86030bc2123c2498091130a2c9430887790ca616644ce409184aa124c2ff809103aa2662048c493091e052c2fb8a2505a6216c4cf4087809a17fc301801100060bac2fb85bb0c3a021c04880950c56124404b80730859025e0e2822b17a607544ab40958bfe0bac2fb833081271874131820919e61902048c5ff0bee16ec1989172810f180c2fb8b0b02c62c0a026c5ff0c060bac04685f7010e063466c8549010e17fc301818f002217dc0488bd3130a01344ab4091810e187417585ff0c0602340c68cd91c0a00442fb80930472024403c8bf2812709a4122834b0c8102460c782391bbe125445e8109016e3c32043c08701220bac2518cfb0c8102462fb8087012a27fc2ff86030bee00440018095010e024404981d5152d02562ff8603010e024429185ff0c06004404380910126025400181d5152102562ff8603010e024429189f8812717fc2fb8bd315d23104570409180222b6c00189f503aa2a32043c0730bee17fc2a7405b8932444451f4055925a33ca022c04500aa183c02285e90ffe202402285e30b5e016c0488095012620dc40e882d15de37a42b484a3241611ea02dc045010e016c2f487fe810f025c0228055010e202204bc04500aa466441b408781ae017e03c861280b70154307804480ab1dcc02a87491b3e20b202ac77310461f9437d87b7036236844074045901201140c780451066015400484310bb60e0466d879701fa37243e04059892e167202ac0451066002423387bc808b00140228833103a1e7c02a83810012016440b8463102501660048095080205a423587ff0f6e34cc02bc647042d015604a80911b321c6c38290e50f3d011641987b70bb60e048b940318bbe0a8200bc017106900b62488420804b00b400c82b9093a00c41e2802502ca02b49638ae521fe030c02d4031808a00c4027c5df028101162b98031805a00a400c83c5006211841f9804501162d8a022c61f0b8a01145f5808322ea23f40c4859111d5011630f9045239e0eca018c61f0b8a3d94041918305b610a40c78efa805b12740148019078a10042ef84630bf648ac047829b005a174416d81a1010500b624e8030804b0554012802d008a05bc6074045a1fe009439383b0804b0f14963849d245643fc0278025064e3eb41d84025803201140278025078a12749158029014e426410f8d97019d009687f8024809f011424e922b0362015c1e28dbd015a06c42b391b717f1011600c808b093a48ac5b140319f06377c2be4029803200a42318009242900a6014861d0032022c7c1829f006100a60149053093a0a7c2ef8421076100c61d890a503bd00a630e89a71f060a7c30083c50bbe2b5c22083b0804746d41134019810e00c400c81b7010e008c0148609078a177c0228867034e013c35b805900aa42646ea8117258e18a402f83b104ca02d44f2405f886213ac4d38d7d1345013e1e285df008a021c3048ba90031012e84c81c6808b00641e28623010e442c061804525a60a5496683fc808b00641e28623008a00a4043804b005a442c017861f0b9a187431086090a7a1b3c9608d7f044643fc1fe86610f5202f4760404b878a188c84c85cd0bbe43cc0258461184e3b6a025c61f0c3a182493490f31df63674760910b01790116311861f00320f141a0904524d201141fe910b018627ec7954045878a00643119099010e0c9c30f90452216012a00cc019010e008c1e280450c460ff43a3862100ae089c3af8661215e030a022c087004621540228029078a177c7148019010e008c02782250442015c7c180971d5a4b1a02bc2650aa1013e83e80450052219c29583c50bbe1a6c0278e3900ae08fc9378609055e0a9c093826680af006487f822701560eca027c609024a0842022c0870063008c2a64019803215842b38621010e00a41e285df006238a43e783b08063021c00c80230ac2151a00cc04f008a00a400c8867010e0f142ef8057006214cc27e40318062) (q (ReplayFast.packedGroup 6 0x1de43298b5316b633d402f81b720be2d4202fc05b0ee61cd48788b5e809b03ec021c013007a013412b80430c3a00f424c80391bbe0db2026c4992221010e01e801300720b5406a910d031500f600089888073000454c400f807a003c0a585f70c06004c2ff8bd3008600e43008c950066013407e8ccd198a2b740d1812b18dd0136009803318a61c047c08b0a8087010c2fb800f01aa2bd406a861d03860232021c0430b7a003a021c00f0bee18740218af1038627a2021c5f7001e052c3008c950bfe2f4c30185e109e2052c02f861d152e070c4c2403d8bee00f456a803d00022ad201ec03d00022d4a01ec00f0c3a00f40e185f713a100f6007814b0bee180c2ff8601007a2f4c64a8b2d1946201452c403d8c06004e000808a801f180c009800f011500e627684f119f1004e00285f7155e013401c8043007a004c60185f7170e17dc2ff8bd30c022e9c035908b16d901ae2fb80dd1da9017e13987510ed21d2c3a08361243a292a021c5f7155e00e40d8804c807b17dc5cb4039807217dc5e54039807a00e42fb85ff17a6201402183bd172d010e2fb8601174d00f62fb8603161500e62fb8a26802718042fb8064802303ac79d834700110006000861d0086003c0e1820501ee159426d8de90022200c689903d007100460218001001e03dc26d8de90026182c15c861d03861254084910b09ca38140448876801f010c000802d077100060218001083a2572000c16b12ba00440218001001e187485a86511b1a017c1678de9094602a401e849d1b8606ac319405f8086000402f8513096d017e0218001036e496c30987730d7e182c0578273151100f692d91c10009003e021800f00be180c2ff8011007a2a22007c5ff001e2aa2021c087031201b40b18aa7014a01b40b180870022010c03580b701620b4481e8c87213a1132058c63f0946131c01291c1016102de043806d014a01ac2f0860102c600440028b9f20b1010e0368163014a021c30e83e7002201ac30987730ef61cbc26b8cd100862e3a058ccd118f2249c6768ad1171d01ae03c802500d502960c7808680a73f8c0294087814e01b6060860b0a4e1542008c011016201b40b7895c80db02c404384bf094601b40a580a5003a058c6568c8320b2001205acc870c7902c60368a2c814f058c4cb40a592ba004691e80870982052c30580111aae321c06980cf05aa0cec10983b680230044036923d010e13043058c8701a6377406782d50a91004691e8087097e34840088906810f021c0368de902c6029c2e485bb0bc218042ff80790c1a1dcc4cb87490926491c753835d0149029e6f4816300da18fc4cb911b190d021e0368de902c62a9a036c5dd016201b4289917280db029c0a5860b08e2029c084814b0c1602d40368f0d0572016c6f4877b09461cbc268800480db029c043806d01d9021e2c9808702960ec205ac14b24b5021e2ee861d010d02c62ee861d010e0002053c61d014e34e400040a7a162123c07b861d0a26145469992bb183502965e48bc506c22f1a03fc02d131100e67db92c1003602c4011402d807201fc44e802d034a099406a85650bba029442880b5044501fe01681a50a2a20f2036c61f0bba021c01cc0d5076500b6036802d0a8a1c92016c02d00fe03542ee8ea70aca18746998545016e03fc01c80bb217e1b8497780a680ff01fc06a80390bba3a9c132856509420e4c1cc889d18a101fe06a8039214a04e2016c2d10bba3a9c0b78c03005a01fc05dc2651aea1be203fd26f217e2baa037ca9900db167c577405f8aba12dc4ae403981a20b442c29206804f009c18e806d0072009c02d877b0362017c54d8a9f15421074558877d04b500e6013805b0ee61c0c305806f16fa00e45bf406f80b61dcc35f8001036e009c38180c9050201bc29f807e80df01bc5c585e7017501be305806e8177016c3bc86530175032602d8773004e1de432987030b6e16c429f807f04fa0f8405dcb5306de15a45778b9923ce2e4a03fcb9500fe2e92036c02700b61dcc381860b063a263c4c88039877a407c0194027804e257401387b9007212542478005132231044c9403989e6059c0df8027036e181c02d87730d7e174c036861d0ba2187c05d805b00f21de4353894303f2073402d87711322264c38689a0804f127430580391f5a13cc0b381bf00b61dcc35f81b70c0e1de432986a7004e174c03680bb01ae095406481fb1449035e2b284f301ae43141118a4501061b4c39f40d78362127428a86b9032d01b627985dd0c0e3aec03685d88193016c3bc86532509009e0139285106100e629f805b09e6059c30387711fd200e42b18873019100e602d87730d7e13cc0b381b70c0e035c24e8ebf007201b206bc05b09e6059c289853f0ee23fa4064caa315422aac5568583096e2ac2036c5d704e244741fe405f80da2a6202dc05f00b6032414f801923322ac2064c05b00322a94309845300b6006454d405b8c2603245f080d70976016c08540d7a332032430980d708a2238206bd19917ea032611a9199022624343094045808a08f2063c04506210316237801908e102f63af81610186206c97f80308173218c0a440b7803a1c92053c89d24dd01460538a99107e18b402880a71bc634d407740a78c5a014405b883f014d02de27f910c814f18b402880a701a634bc2b0861d0bb6) (ReplayFast.packedGroup 6 0x8ac0db90f119c63374639801502363242029c053176a01240b1805b0ee61d2439a8001176e178c4c98f331761014e5da804900a6058a02ac5930db20122029c05b0ee61cd44fb90f115c501265d68aa31326063c5da8001176e46643bc86530092014c8f38cd480a72ed40008bb723321de4329804923ce014c559807920f1014e0248bb500022edc8cc87790ca6479c3bd872f1326009458e84d6809300b45d94045800e1f6201fc30d006d00d659f8545168100c65d685451765001e323803109c20234003805d1a49001e01885dd0bbe00d4003803f1c460c8c98882f5201235241bd8d4314e23f8c6c18d63010e083a01fc03109ba0162003c035006201242ed85df000e37dc20b84dd08d1001e01a80311a7a012431385dd0bbe189401f83df075e016402980071bde0e2c3ca851b0a6e350c6e681831b6608640d58054800f00c401a8d3d007e0ebc02c80450846360c200859f1c8608c41bd80d90bba176c71b82f10a9a0e9c0188d3d0b26146c29b857b1b9a154c0038de1030e3862022cd3d0b3e00c41d780590bbe1774312862707be16ec2e086ad008a021202cc5db0bbe105c234403f81d600c201ac035006e17742ef832300b200fa01ac035006e00fc02ec5df00b300c42ed8058806b00c42ed85df006a38bc02cc4dd08e100d669e83af0bbe1774312862707be13541bd80311a7a012431385bb0b8237dc1d78385072e036471b8d43006a0164042842b253611cc0a9873080b334f4029c59f0b76011605a807b1a3d00c669e86270bba16ec2ed85df0b82025401b806f0eee00c4212803f060e0c8c1c2839706f60ebc24180651c5e38dc6a183a905e6167c31d8059121204f402d86490ee6199439a86d71d9e0daa01fc2bb06a60d44710403180d61ddc03780370062025469e85dd0bbe00fc26783af064601141a980910b76170c2ed85c1080210a497480671ab6026407280b1096a07fc0c79248808b167c06c805d0b7617047218231075a01142008429013238640b9862f0966031a022c5dd0bbe0c8c7118677109e373201fc06b0eee01bc01b8031012a34f431385dd0b76177c2e0803f0b3e011431d82fd0906023471180530cee24246e6830d03e61f7a029c06b1a7a02543bb859f006201bc02285dd0bb62512022c5930b76176c2ef85c1205e40c4214851b193a036402e85db1c86011470c8297057100fe03587771a7a164c02486270bba177c3128323072e402417a8d8906f60f7c5388fe300a6021c044805f1a8600fc11492ec811336cc0448d4e80d71ddc01b80951a7a01242ee85df1bee0d440358df106460bd41d7805300bd021e29b808680df00dc04a8d3d0bba176c2ef80a91b0e029471f806f08e202bc71840a5806e025469e85dd0bbe0d4c1a88e271c620c8c1cb87ed24ee0dec1d78d45010e0292054c0370bba16ec2ed85df0b8204443bb8e3f08520d4c05480648163177c08440319a7a00c404a40a583a619a2018c5dd0bb6177c01b8031075e13a419180a51c1502be1a780a9875e0c8c71340a586a6380204ac5bb0b8202540528d2508520242052c5db0bbe11b421880951a7a17742ed85df0de20cbc01b86bd075e0c8c68d8d15183a0ae402d91ed06b102562ed85df012a4c4c69240958092176c2ef8625012210040338cfd01ca48447d38227113e00da048c5db0bbe1a7a046c5db0bbe3272044c5db0bbe019c2008064810f021c0448d0703e63692044c1f5186d021e0248d111b5207c46dd406f8bb6177c20d846c80d7012468883531bd9017e01b85df23aa2b2202cc5dd0bb604f41738908809317742ed83da806f00dc5b8830100b22dd40248a1480b301642a1805e806f00dc5b9854100bd01a630c80c280b32dcc01bc98b00b200dc54d806b00d22d3c132818f017a0b72034c05f05622d3a02cc51b153601642c487c700be01ac037925301f6152a01bc0590a3600dc2c487c700d201be00f869c80d301ac02f8e9d00be01ac9298069006e2ddc03780870112017c004843100b2146c3e38b7700de023461e886b188902365bb84f1048e2852044cbe917ca2f9c38f8bde810f01ac941805e80d3016428d80370f8e2ddc037806b00be176c58d80691626021c9298b190e3e45cc58b40878b16061201bc06f00d6017c2ed9283006e2c5c04384a709562c645b58ac724763f4c041408780be01ac54d9283006e2c5c03780870ae215145b884ed0bd6206463083630d9a489c589403780de021c2b8805f0a362a6c50a854516e201ac05c928303aa275c01b80b304ca2f9492984a717cd021e02f851b153628542a28b7100d602e49418b1b187a075401b8573184a0efc402406996ee01bc54d81b100d22dc2037cb7b00b32d3c02f861d0a3601ac2ed8009142a01bc0788ac7012202fc02c897080df01bc03584b7131501be02f83010a36262c036806b00be176c8b98b6d00be285400488c300de017c0048431060215145bb85f71632039c58a406f8a360252036c5450bee0b7c16780cb1c7501ae50a8a9b0aca2dc4180805f0c4218a497f8b7500932ddc0248b7a80bf01ac5bc805f05ce016c3b9873509fe0c0462c8ce921e101ae02f878b16f1017e5ba8b7915362dc45a78001005a2ddc2618b7a809b004c03f806e808700f400980011532010c0008be1009a342c02183b2809b00040268b6100b6)))) (q (q (ReplayFast.packedGroup 6 0x63c2618b5e8027004c0158996802700ac5e38013003e000401580971791004e0158b5b031e004c000802f0ac200ac056806d000a00547628e531799004e0158aa68003000404d804325f20132000c043007200a400080130136009c5b0801300b61de4329800116be4b945ae409b800200be5ad802b81660b9c02d87730e6a00ac01780b90c7100be173805b0ee61cd405980b7005606dc11580a9005e06dc04d825505ce02f42b0805b0ef2194c2cc8b60805f02ec01781b7015202f42b083c705ce016c3b98749002a02cc27f860b01622d7c27790d303fa0fac2a481b516d102f605d85cf1a6600ba05dc4ff003e02f405d81bb142502f602d87730e6a1424183802f21e202ec0908e9f134902ee015822b0166016c3b98735017306dc05bc509061600da059c0b302c6016c3b98735005608ac0db843c816b306c00a40ad804615ca017c2e7015a00bc68b8074805f00bc059c02b16a102c6015822a815b2d4c017c03700b61dcc015822b036e40e4819402b806e0b9c02d8773015200ac01780ad174600941d08b93061a40ca056c99b005f0b9c02d87730e9213bc054873521e206dc76783070ab600dc7ba802b131e00644c8402b85ce016c3b987490e6a02a4017802b09de3b3c8788307036e156c01ec03d134100ae173805b0ee61d14173805b0ee61c0c01b8c55005603e4056402f85ce016c3b98703006e31540158735005e03e483180ad97260e840588c1a805f0b9c02d87730e0600dc62a85e700561de432987490e6a02a409083a11e66479c4ce816f131d00ae173805b0ee600ac07c8121037602a405a8019143602b401580f905ce016c3b984ef024200543b885e7078600ba056c2e700b61dcc01580f90e8900ae173805b0ee61cd401581bb016e00ac0dd80b50042288c27781bb05ce02a400c8a1b07760b9c02d87710bce00be13d864a805702a4173805b0ee602d40158735016500ae24d8567015a00bc3938dc5234e00ac18385f1036e40ca017c0ad09361cd42b380f9024206dc2f8802f234e0c1c76783a0816f0c1c7678a22816b0b9c02d87730e0600dc00a86ed0e921cd4054804317262e642f18f33131d02ce878899a81630c1c81940a981522aaa057c06d002902a654c816300b61dcc39a92cf21e1029e2418014814b05e442588a48047008c31080a5044e1d7c01180a517f2030c30f926a814b188401180a50be2006c76e40a5815a1d7c0524023a216030c30f80a705ca020c06d82e90106188c30f862100463b5c6bf8dc4814f00b408640a58c3e45d41c140a3886a00da04cc55f00a1025e02d87790ca6479c5e64079892e0142038c6150c3203441dc80790a8601c464f4095872a014202bc52b0a6a015a048cfbf1f7611d47ae406789d2019a046c51100a1019e0048a9900ce200c79d814b0695019e2cf806709c243e46d8909d0a821632033c08d0436019c00491a280cf0234271806709ba0ed42d18f3a811b0234271861d0122159c0284091811a17dc1da84dd1dcd023604d80092036023412b82b2811b021c30e8089838601a42a5408780122622003c0071cfd02160038d408103001c14e407b800e04a203cc007056901c6003808080df001c66d406d800e45ca035c0070a3d01a6003878480cf001c2104065800e4c1a02fc007103501760038b4c80b3001c8084057800e1762029c0fd131d0146003862a806b124400a40318c1607b200fc08b02c62a9c053803102c6007c0288037000233bc7f3877b0e5e1dcc381860b006a06f200fc0370062058c000860b00a208ac15c8c43221641cc061877b0e5e007c0128573048611bc8248142803f182c01b832308e23ef4066801f07610146003860b0572191c0619306806b128c63f8037126601c4652802508de36bc4844031831e029a00fc0070ac2394c8b9801596ae015c029837b0762014c01b8015001200c423180590862007c2c9854500a2323c01a830902ba3d540db870715be1b8437e900480a30054004803108c6014c1bd8545064600dc1858051038a27dc30c8f7080a300dc029830b002a0024018846306f6151419186470d1a4c3497f40318062017c003801500a2264c004805708d612742a28ea715bd00c602b800500ba005402f85930061017e02b80a300a50176029803700b2005400484310616025c52e8053006e0054004843100b20c2c04b8bb7003e12a4268872b0e5a1cd43878a0900a600dc02c905d0b6620ba02cc05900ae014c00a8009086200dc47f891f08c6223c02e892100a20c2c0dd890f2066372a02ec01500a6015c1bd816c80b3014c02b837b002a05b401b8057002a0024218891f124220442584057831e264a029c0150012264c0298b8100ae0154181405780ea2eb400a8037001210c45c6810f14390156323806880a72e0400a8993093a191c0048aa300d2167200fc99316ae063c0028015003e13fc029805700aa1d8c8bb803080af005400f80530a362d5c0368bb680ab1cbc00a8b57001210c426b401f802a264c5ab801f00a6146c2a58bad00aa2e342b98aa280ab00545ab8a1d001210c401b810f00e9014e00a80530a862eba029cbb3132600545ab8aa300a6164c6fa401f803e085a029c49f00ae1672024c4191d4a0b1c920904c802b2d5c02480150a3613fc2a6401580aa2ed4024816300b61dcc39a899300a6) (q (ReplayFast.packedGroup 6 0x2b60008ac48053007c00080288157000460a40a980022ad2053c903003d02960008d648143000454c409f8002409a04ec0011e89026e00089f0812f00043b04093a036007a048d227003d023e84b801e811717f400f40878bf2007a041c001180902060008c0880ff00045aa407d800209b203dc001033101ce00088dc80e30004137406f8c32007a036c61b003d01ae0008abc80c3000444d405f8002304202ac00116b5014e0008b60808300045ae40278002284a012c00116c9008e0008a348027007c23384a309563b94009402180022622006c001056500265a98001803e002430c8000800f03f403a4001801a0004084807500a600844a14001831e0ee400f8001004a489a000c01f0a8615140068323000e0004323818901d6030c01181c512d601ec071826500e6009c0a69103015e09246ca893900820242011c3231ee2010473a4001803e15140008007036e008c050800d031e191c07589110186015425385a500d501561918fbf1d2e010602681da804715840118054800f007c2a2800d0646001c4478e0300823dc404e856100ab017c3704041803e150c2a2910b038a195c747826522d5008602686471ca9003600f80ab001a01b400f400d803e00340048ae501860fbc049805d1ae6152a006c647003e024c03080b5003201bc00680090c32030c0368041125a0ee41d985450b4a16ac24d859d0042064c0e2884300fa05dc0f58c9f00a901be00f806100da010404980010a960d7c0374061803e01040498009125a0fc41f4801700c2186406183b30b3a034c3aa807113dd01564478055230e028425389108083007c00480930c3201b40128d330b4a010203bc541003d00d601a803080df05b400f4069803e1274043404f803e1254233804f1bf6173c7f892ff0769013e00f846701261254027856504fe377c18c802b0066020c28a8f450149013e00f8467092a013c2e78415071201841cb8d7f0c6d013e00f849525fe013a00fc09700d2007c1dc402d9d2a3ef401b8fc28027004c016406d8a86024c1dc40559cea3c940998eee803b007402a8008803b0074012c6470185007631185cf003218641fb8d890b9a150c2fc80f3010643548b4853c8033006403f8019004a022a00cc463003a006415986de803300640368463003a2a62036c019011501ae0178050800f001c2e3405380a601d2034c18f00fd019e9968756805b00b40534037869e00da031c351006d016e1a98036809b01dc01b4045889e00da021c34d006d00f6221803680770ccc01b4039888e00da019c47306e1005624280148063122400a402f89260052016c48f002900ae30f80148053019c1614027a5fe009a00ec401011d001e27f8456800300a42a28007221a018c00e800720a61874032803700561dbc2b0806d002a2d4c1df800f000200b47fb87c511b900b6383873916ba09745a8402b8a8a2d6a003c0070b422a6200ec95d000e00744c440118a8a00a2003c02900220004003859f1c35004601485f7013e1874007802b0022104c7734011805217dc008809f02021d842174011805200b430e811f002100b601480091a6a00040ef846a800f001c00083b2805702048184029812e007e013808a801f003c2a1808a801f003c2a18026801f150c04b40018c3a011403380010056019c30e802700d200c2000c029001e019c06a814b002a0dec00f8363005a016c000863b094611dc38e86fd00de485a000c0670296005400f836301aa00042b48581247e00bc04d402d80ce007c06a8001100600b42b483648053052c00a806701aa000401485690b02026c00f8363247e00be3a58737111600da014c0671842158401c8c210ac2251c57780d5006e019c2ff809b0296005400f800109de0a7c4458733005e41c4014402d803e06dc01b84ff0296200c14f80150ad200b41d780430f2200aa016c037100615a414f801f09fe158403580431db207f462e4027804e0ebc013818f007600b42b0806f06461104273805103961a32013c03b006e00b40008561006611c464e86470d260144026803d0212396c03b80271f5e0c340db8f170dc20e74191404d8ac200ec64e84710c8e1a4c0288033006e00b40328cbf00de3a8403b80a8807705bc05680b3003202dc00e84c5009a00b413285610172014401d80370066031441280b100ee3aa205cc6470d3102de05680b3003205bc00a82650ac240fc61087eb01720b3486184cd0ebe3f4c3ab40b3816602dc81f40b9810645d43d39268816f1c941328841218902ce132816f015a1c9405980151df60ecc7c187eb218a42843af8756816718747c183b2800300045e540b18002255a054c001144d026e0008bd2812f00045b1408b80022aba03fc001133d01be0008c1c80b7000464a404d800204f2021c00118cd00f600087ba8073000456140318002269a017c001174d00ae0008acc8053000458540278002296200fc00117b1004e1e380148003000400f83b88003009c009802d000200c2013c0270c16000400f801300522a640d88b6516a200145af8fd516a6477c32a80148053009c009807f1531009e0008b610116016c3bc865316ca479c5af401f803e00f400f8001031e2d9200fc01f12ba004c06a801f0aca08148cc877300de00543a4899d133646242b682551f6e07f42ac898c803f004c06a818f16c2) (ReplayFast.packedGroup 5 0x8c034800507ee000c1fc4005804601a400a85cf00020014058809d013e09640f3801b035e021402e8292800b173c002800101120282002c0050046133c055807b07720ecc15592690121002e01185710a36288c0068013003201a403a8ba3009a00f4005401391a600440408009007e01141f2893c801b15bc2b88bd680074564001831b06321ae4006802b00663caa006c01f0007000c8ac83ed00d20e141ca80971a9a00d43ab8050800745641f680690002435c1c48155006203ac03383b300b216942a54001800200340008003003201bc01282ab205e007400790190c8e00a41dc802f159646ac00b8065015a02bc030803d002605f47ef80371fb1005e00080030032003c1dc806f005e2b2c8d58dfb0bae00a401282ab205e406432380870162005c157804f0a6202b40578061007a004c0be8fd1006e3f7a017c001004a000c00e806f00d20252001c00f076a0284001864700ee003c03280a50056094c3a690f280070004006864700de027c0848877005e000c4ae402d809a396c02280a8800700b42eb8001005e01dc0e2800f00e200ec14a80028077003c1dc802f01160abc0f187e7031500b6000802d00ae003c017807100ee0714001402f801e0ed401680650ace01e403d402d8d26464c3394025801e0ed2011c06f000100560068000801700ec0244003823a026a000c0010766002c001849f0c8e008a005c0010771000e03d800189d2023c00084e10016000c00a8025007602d2012c08f00fd0056005808f015e000c04783491f8a3f0c03685c9014e009420284ab1e86139c09880148017191c001802d011e0d24005802f002216ac03680010b920ebc1ec832315fe012c64f8026805f000c0478349001600b42a5851500da17241da92db004e002403f80a323a100b6001802d014e00bc04788630692010c0138fa51ee607d43af8e908087023c059402f848228dc007807c805b029c00181c08017010c01640018c8e0ecc005800f00020d2402183930047030c04c400b800600040498349076200bc005802317421624619856b1f8e018c74c402f80860c6c2a540238016322401c8cbc80030004001c08700d900060008fcb01264932000c0011742024c04184a900bd00060c8805b011a000c049806d011600bc01181d5000100be036807f01161724251840b095212ac7a38131002a00bc4ca408d814e077202dc4a3069231ec0129263014e16d2012c0930049010e0218e9100b63ee2021c04300c63a3a005c0a300162e3a02bc29100ad007e034808c80030004588401d803a007a05ac001157d02ce00090608163000469640af80022ada042c0010109))) (q (ReplayFast.packedGroup 2 0x27bc00a8013001600140018011004601c428d8017036e0184022804d0c8e00b47558a8123fa47fa00bc0610006008c022804d0c8e00b473c91fd1b1a42d40e44015800e01aa009c003153d001e0018009000e009c0dd8efd0e761cf438486c5050216dc01f83e2801b01dc020400580062a7c07e88988007) (q (ReplayFast.packedGroup 1 0x152a001c00700aa00440118005004206c401486470006011c0e183b08007000c0048045007201cc008851b03861624083869c800b00140148ab0800b) (ReplayFast.packedGroup 0 0xc0068001000a003c029400580060102000c5930002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35321 : (runProg 6 (evenMask 217) (s35321,get4 s35321 0) p35321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h76 h80 h84 h90 h93 h100 h103 h104 h116 h117 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s35321 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4316 u29 29) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1046 u22 22),(R (R Z5072 u22 22) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2189,(R Z5629 u32 32),Z2189,Z2189⟩,⟨(R u121 Z3056 121),(R Z6538 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z166,(R (R Z4744 u14 14) u76 76),Z166,Z166⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5186 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2336,Z5754,Z2336,Z2336⟩,⟨Z3424,Z6814,Z3424,Z3424⟩⟩,⟨⟨Z473,(R Z4861 u76 76),Z473,Z473⟩,⟨(R u65 Z1701 65),(R (R Z5424 u29 29) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5962,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3707,Z7104,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4962 u14 14) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5534 u29 29) u93 93),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2856,Z6212,Z2856,Z2856⟩,⟨Z3868,(R Z7568 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4396 u29 29) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z5110 u29 29) u84 84) u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2230,(R Z5665 u100 100),Z2230,Z2230⟩,⟨(R u126 Z3197 126),Z6602,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4775 u22 22) u76 76),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1381,(R (R (R Z5226 u22 22) u29 29) u93 93),Z1381,Z1381⟩,⟨Z2396,Z5774,Z2396,Z2396⟩,⟨Z3505,Z6859,Z3505,Z3505⟩⟩,⟨⟨Z518,(R Z4877 u76 76),Z518,Z518⟩,⟨Z1758,Z5458,Z1758,Z1758⟩,⟨(R Z2634 u52 52),Z6004,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3752,Z7202,Z3752,Z3752⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4978 u14 14) u29 29) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1975,(R (R Z5554 u29 29) u93 93),Z1975,Z1975⟩,⟨(R u116 Z2911 116),Z6284,(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨(R (R (R Z3996 u29 29) u76 76) u93 93),(R Z7648 u28 28),(R (R (R Z3996 u29 29) u76 76) u93 93),(R (R (R Z3996 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4486 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1161 71),(R (R Z5137 u84 84) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2250,(R Z5686 u100 100),Z2250,Z2250⟩,⟨(R Z3261 u128 128),Z6692,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R (R Z4813 u29 29) u32 32) u76 76) u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1572,(R (R (R Z5243 u22 22) u32 32) u117 117),Z1572,Z1572⟩,⟨Z2443,Z5801,Z2443,Z2443⟩,⟨Z3568,Z6895,Z3568,Z3568⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4906 u14 14) u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1805,Z5485,Z1805,Z1805⟩,⟨(R u116 Z2694 116),Z6080,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3786,(R Z7249 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z909,(R Z5007 u14 14),Z909,Z909⟩,⟨(R u57 Z2093 57),(R (R Z5570 u29 29) u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2952 121),(R Z6412 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4091 u14 14),(R Z7747 u28 28),(R Z4091 u14 14),(R Z4091 u14 14)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4645,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1212,(R Z5159 u84 84),Z1212,Z1212⟩,⟨Z2269,Z5710,Z2269,Z2269⟩,⟨Z3357,Z6751,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4837 u32 32) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1605 u93 93),(R Z5287 u22 22),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u104 (R u80 Z2489 80) 104),Z5831,(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,⟨Z3644,Z7040,Z3644,Z3644⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4926 u14 14) u22 22),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1877,(R (R (R Z5518 u29 29) u32 32) u93 93),Z1877,Z1877⟩,⟨(R u126 Z2813 126),Z6148,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3830,(R Z7491 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z958,(R Z5037 u14 14),Z958,Z958⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5588 u32 32) u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3018,Z6478,Z3018,Z3018⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4371 u29 29) u32 32) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5094 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2202,(R (R Z5639 u32 32) u117 117),Z2202,Z2202⟩,⟨(R u121 Z3060 121),(R Z6548 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4748 u14 14) u76 76),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1359,(R (R (R Z5208 u22 22) u29 29) u93 93),Z1359,Z1359⟩,⟨Z2346,Z5758,Z2346,Z2346⟩,⟨Z3430,(R Z6829 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4865 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1723,(R (R Z5428 u29 29) u93 93),Z1723,Z1723⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5976,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3713,Z7124,Z3713,Z3713⟩⟩,⟨⟨(R u80 Z787 80),(R (R (R (R Z4966 u14 14) u29 29) u32 32) u93 93),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u104 Z1953 104),(R (R Z5541 u29 29) u93 93),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2872 u103 103) u117 117),Z6224,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩,⟨Z3882,Z7584,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4404 u29 29) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R (R (R Z5114 u29 29) u84 84) u93 93),Z1129,Z1129⟩,⟨Z2238,(R Z5670 u100 100),Z2238,Z2238⟩,⟨(R u126 Z3207 126),Z6620,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z291,(R (R Z4782 u22 22) u76 76),Z291,Z291⟩,⟨Z1390,(R (R (R Z5230 u22 22) u29 29) u93 93),Z1390,Z1390⟩,⟨Z2407,Z5787,Z2407,Z2407⟩,⟨Z3515,Z6878,Z3515,Z3515⟩⟩,⟨⟨(R Z540 u76 76),(R Z4884 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1762 u100 100),Z5468,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2642 116),Z6018,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3758,Z7212,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4991 u14 14) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),(R (R Z5558 u29 29) u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u104 Z2920 104),Z6358,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R Z4010 u76 76),(R Z7693 u28 28),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4531,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1169 71),(R Z5145 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,(R Z5691 u100 100),Z2254,Z2254⟩,⟨Z3322,Z6713,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4817 u29 29) u76 76) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1579 u29 29),(R (R Z5256 u22 22) u100 100),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2451 u103 103),(R Z5807 u117 117),(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3574,(R Z6907 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z632,(R (R Z4910 u14 14) u84 84),Z632,Z632⟩,⟨(R (R Z1816 u100 100) u103 103),Z5493,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6100,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3803,(R Z7254 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R Z915 u90 90),(R Z5015 u14 14),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 Z2117 121),(R (R Z5574 u29 29) u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),Z6424,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R (R Z4136 u29 29) u84 84) u93 93),(R Z7755 u28 28),(R (R (R Z4136 u29 29) u84 84) u93 93),(R (R (R Z4136 u29 29) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4670,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z5169 u84 84),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R Z2289 u100 100),Z5716,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3375,Z6757,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4842 u76 76) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u80 Z1649 80),(R Z5293 u22 22),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u104 (R u80 Z2498 80) 104),Z5837,(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,⟨Z3651,Z7060,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4930 u14 14) u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1893,(R (R (R Z5522 u29 29) u93 93) u100 100),Z1893,Z1893⟩,⟨Z2825,Z6172,Z2825,Z2825⟩,⟨Z3835,(R Z7512 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5052 u14 14) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2166,(R (R (R Z5594 u32 32) u100 100) u117 117),Z2166,Z2166⟩,⟨(R u57 Z3022 57),(R Z6496 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4206 u22 22) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4380 u29 29) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1105,(R Z5101 u84 84),Z1105,Z1105⟩,⟨Z2214,(R Z5646 u32 32),Z2214,Z2214⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6568 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4755 u32 32) u76 76) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1369,(R Z5215 u22 22),Z1369,Z1369⟩,⟨(R u126 Z2382 126),(R Z5764 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,(R Z6841 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z493,(R Z4869 u76 76),Z493,Z493⟩,⟨Z1734,(R Z5442 u32 32),Z1734,Z1734⟩,⟨(R u116 Z2598 116),Z5986,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3722,(R Z7136 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u80 (R (R Z805 u72 72) u76 76) 80),(R (R (R Z4970 u14 14) u29 29) u93 93),(R u80 (R (R Z805 u72 72) u76 76) 80),(R u80 (R (R Z805 u72 72) u76 76) 80)⟩,⟨Z1960,(R (R Z5546 u29 29) u93 93),Z1960,Z1960⟩,⟨(R (R Z2877 u103 103) u117 117),Z6248,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,⟨(R (R Z3918 u29 29) u93 93),(R Z7591 u28 28),(R (R Z3918 u29 29) u93 93),(R (R Z3918 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4412 u29 29) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1139 7),(R (R Z5119 u32 32) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,(R Z5674 u100 100),Z2242,Z2242⟩,⟨(R (R Z3232 u61 61) u64 64),Z6642,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4803 u76 76),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1427,(R (R (R Z5234 u22 22) u29 29) u93 93),Z1427,Z1427⟩,⟨Z2425,(R Z5792 u117 117),Z2425,Z2425⟩,⟨Z3522,Z6887,Z3522,Z3522⟩⟩,⟨⟨Z545,(R Z4889 u76 76),Z545,Z545⟩,⟨Z1771,Z5473,Z1771,Z1771⟩,⟨(R u116 Z2646 116),Z6032,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3763,Z7223,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4996 u14 14) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R (R (R Z5562 u29 29) u93 93) u117 117),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u57 Z2941 57),Z6380,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4024 u76 76),Z7715,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4582,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1175 71),(R Z5150 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2258,(R Z5699 u100 100),Z2258,Z2258⟩,⟨Z3333,Z6735,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4821 u29 29) u76 76) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1588,(R Z5271 u22 22),Z1588,Z1588⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5817,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3610,Z6955,Z3610,Z3610⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4914 u14 14) u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1827,(R (R (R Z5510 u29 29) u32 32) u93 93),Z1827,Z1827⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6116,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨Z3818,Z7268,Z3818,Z3818⟩⟩,⟨⟨Z921,(R Z5019 u14 14),Z921,Z921⟩,⟨(R u121 Z2125 121),(R (R Z5578 u29 29) u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2960 121),Z6440,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4150 u84 84),Z7772,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z4733 u14 14) u76 76) u84 84),Z158,Z158⟩,⟨Z1235,(R Z5173 u84 84),Z1235,Z1235⟩,⟨(R (R Z2294 u76 76) u100 100),Z5727,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3384,Z6772,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4846 u76 76) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1666 1),(R (R Z5308 u22 22) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z5846,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,Z7088,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4954 u14 14) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1919 u103 103),(R (R (R Z5526 u29 29) u93 93) u100 100),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2836,Z6192,Z2836,Z2836⟩,⟨Z3858,(R Z7523 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z973,(R (R (R Z5060 u22 22) u32 32) u84 84),Z973,Z973⟩,⟨Z2175,(R Z5610 u32 32),Z2175,Z2175⟩,⟨(R u57 Z3032 57),Z6506,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4230 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4388 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1115,(R (R (R Z5105 u29 29) u84 84) u93 93),Z1115,Z1115⟩,⟨Z2222,(R Z5651 u32 32),Z2222,Z2222⟩,⟨(R u116 Z3117 116),Z6586,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z4770 u22 22) u29 29) u76 76) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1375,(R (R (R (R Z5222 u22 22) u29 29) u32 32) u93 93),Z1375,Z1375⟩,⟨(R u126 Z2390 126),(R Z5770 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3498,(R Z6847 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z503,(R Z4873 u76 76),Z503,Z503⟩,⟨Z1746,(R Z5447 u100 100),Z1746,Z1746⟩,⟨Z2611,Z5996,Z2611,Z2611⟩,⟨Z3735,Z7151,Z3735,Z3735⟩⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R (R (R Z4974 u14 14) u29 29) u93 93),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨(R u104 Z1965 104),(R (R Z5550 u29 29) u93 93),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6264,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,⟨(R (R Z3976 u14 14) u76 76),Z7605,(R (R Z3976 u14 14) u76 76),(R (R Z3976 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4420 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1146 7),(R (R Z5128 u84 84) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2246,(R Z5679 u100 100),Z2246,Z2246⟩,⟨Z3257,Z6660,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z304 7),(R Z4808 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5239 u22 22) u32 32),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2430,Z5797,Z2430,Z2430⟩,⟨Z3546,(R Z6891 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z561,(R (R Z4898 u76 76) u117 117),Z561,Z561⟩,⟨Z1788,Z5479,Z1788,Z1788⟩,⟨Z2651,Z6056,Z2651,Z2651⟩,⟨Z3780,(R Z7238 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u26 Z866 26),(R (R Z5000 u14 14) u100 100),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R (R Z5566 u29 29) u93 93),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6404,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R (R Z4068 u14 14) u29 29) u93 93),(R Z7741 u28 28),(R (R (R Z4068 u14 14) u29 29) u93 93),(R (R (R Z4068 u14 14) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4603,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1205 u22 22),(R Z5155 u84 84),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2262,(R (R Z5704 u100 100) u117 117),Z2262,Z2262⟩,⟨Z3351,Z6741,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4825 u29 29) u76 76) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1600 u93 93),(R Z5279 u22 22),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u104 Z2482 104),Z5821,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3632,Z7016,Z3632,Z3632⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4920 u14 14) u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R (R Z1843 u40 40) u52 52),(R (R (R Z5514 u29 29) u32 32) u93 93),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6136,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3826,Z7316,Z3826,Z3826⟩⟩,⟨⟨Z940,(R Z5023 u14 14),Z940,Z940⟩,⟨Z2136,(R (R (R Z5582 u29 29) u93 93) u117 117),Z2136,Z2136⟩,⟨(R u121 Z2964 121),Z6460,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4162 u84 84),Z7812,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4739 u14 14) u76 76) u100 100),Z162,Z162⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5180 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5732,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3390,Z6802,Z3390,Z3390⟩⟩,⟨⟨Z440,(R Z4853 u76 76),Z440,Z440⟩,⟨(R u65 Z1694 65),(R (R (R Z5418 u29 29) u32 32) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z5858 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,(R Z7097 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4958 u14 14),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R Z1923 u103 103) u117 117),(R (R (R Z5530 u29 29) u93 93) u100 100),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z2842,Z6202,Z2842,Z2842⟩,⟨Z3862,(R Z7528 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R Z5066 u22 22) u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2185,(R Z5618 u32 32),Z2185,Z2185⟩,⟨(R u121 Z3046 121),Z6520,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4246 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4319 u32 32),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R (R Z5088 u29 29) u84 84) u93 93),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2194,(R Z5630 u32 32),Z2194,Z2194⟩,⟨(R u121 Z3057 121),(R Z6540 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4745 u14 14) u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1341,(R (R Z5187 u84 84) u117 117),Z1341,Z1341⟩,⟨Z2342,Z5755,Z2342,Z2342⟩,⟨Z3425,Z6815,Z3425,Z3425⟩⟩,⟨⟨Z484,(R Z4862 u76 76),Z484,Z484⟩,⟨(R u65 Z1703 65),(R (R Z5425 u29 29) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5964,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3708,Z7114,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z748 71),(R Z4963 u14 14),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5535 u29 29) u93 93),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2858,Z6218,Z2858,Z2858⟩,⟨Z3875,Z7574,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4399 u29 29) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1126 u94 94),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2233,(R Z5667 u100 100),Z2233,Z2233⟩,⟨(R u126 Z3198 126),Z6614,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4776 u22 22) u76 76),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1386,(R (R (R Z5227 u22 22) u29 29) u93 93),Z1386,Z1386⟩,⟨Z2401,Z5777,Z2401,Z2401⟩,⟨Z3506,Z6860,Z3506,Z3506⟩⟩,⟨⟨Z519,(R Z4880 u76 76),Z519,Z519⟩,⟨(R Z1759 u100 100),Z5464,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2635 u52 52),Z6008,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3753,Z7204,Z3753,Z3753⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4985 u14 14) u32 32),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),(R (R (R Z5555 u29 29) u93 93) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u104 Z2914 104),Z6292,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R (R Z3998 u32 32) u76 76),(R Z7689 u28 28),(R (R Z3998 u32 32) u76 76),(R (R Z3998 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4488 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1163 71),(R Z5138 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2251,(R Z5687 u100 100),Z2251,Z2251⟩,⟨Z3318,Z6698,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R (R Z4814 u29 29) u76 76) u93 93) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5245 u22 22) u32 32),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2446,Z5802,Z2446,Z2446⟩,⟨Z3569,Z6897,Z3569,Z3569⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R (R (R Z4907 u14 14) u29 29) u84 84) u93 93),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5487,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u116 Z2697 116),Z6086,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3787,(R Z7250 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5008 u14 14) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),(R (R Z5571 u29 29) u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2953 121),Z6416,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4123 u22 22) u84 84),(R Z7750 u28 28),(R (R Z4123 u22 22) u84 84),(R (R Z4123 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4650,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1217,(R Z5160 u84 84),Z1217,Z1217⟩,⟨Z2271,Z5712,Z2271,Z2271⟩,⟨Z3359,Z6753,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4838 u76 76) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1637,(R (R Z5288 u22 22) u117 117),Z1637,Z1637⟩,⟨(R u104 Z2491 104),(R Z5832 u117 117),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3645,(R Z7043 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z696,(R (R Z4927 u14 14) u22 22),Z696,Z696⟩,⟨Z1879,(R (R (R Z5519 u29 29) u32 32) u93 93),Z1879,Z1879⟩,⟨(R u126 Z2815 126),Z6154,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3831,Z7494,Z3831,Z3831⟩⟩,⟨⟨Z961,(R Z5039 u14 14),Z961,Z961⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5589 u32 32) u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3019 57),Z6480,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4197 u22 22) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4374 u29 29) u93 93) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5095 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2207,(R (R Z5643 u32 32) u117 117),Z2207,Z2207⟩,⟨Z3071,(R Z6554 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R Z4749 u14 14) u76 76),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R Z1363 u28 28),(R Z5212 u22 22),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2347,Z5759,Z2347,Z2347⟩,⟨Z3439,Z6832,Z3439,Z3439⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4866 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1724,(R (R Z5429 u29 29) u93 93),Z1724,Z1724⟩,⟨(R u116 Z2589 116),Z5978,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3715,(R Z7130 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R (R Z4967 u14 14) u29 29) u93 93) u100 100),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u104 Z1954 104),(R (R Z5542 u29 29) u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2873 u117 117),Z6232,(R Z2873 u117 117),(R Z2873 u117 117)⟩,⟨Z3883,(R Z7588 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4406 u29 29) u93 93) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5115 u32 32) u84 84) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2239,(R Z5671 u100 100),Z2239,Z2239⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6628,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z292,(R (R Z4783 u22 22) u76 76),Z292,Z292⟩,⟨Z1391,(R (R (R (R Z5231 u22 22) u29 29) u93 93) u117 117),Z1391,Z1391⟩,⟨Z2413,Z5788,Z2413,Z2413⟩,⟨Z3517,Z6880,Z3517,Z3517⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4885 u76 76) u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1763,Z5470,Z1763,Z1763⟩,⟨(R u116 Z2643 116),Z6020,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3759,Z7216,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4992 u14 14) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),(R (R Z5559 u29 29) u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 (R u104 Z2923 104) 116),(R Z6362 u28 28),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩,⟨(R Z4014 u76 76),Z7705,(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4539 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1171 71),(R Z5146 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2255,(R Z5692 u100 100),Z2255,Z2255⟩,⟨Z3323,(R Z6721 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4818 u29 29) u76 76) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1584,(R (R Z5257 u22 22) u100 100),Z1584,Z1584⟩,⟨(R Z2452 u103 103),Z5810,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3578,Z6910,Z3578,Z3578⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4911 u14 14) u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1817 u103 103),Z5496,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6104,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨Z3805,(R Z7256 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5016 u14 14),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),(R (R Z5575 u29 29) u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),Z6428,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4142 u84 84) u100 100),(R Z7763 u28 28),(R (R Z4142 u84 84) u100 100),(R (R Z4142 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4702,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1232 u72 72),(R Z5170 u84 84),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5717,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3376,Z6760,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4843 u76 76) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5296 u22 22),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2507,Z5838,Z2507,Z2507⟩,⟨Z3653,Z7082,Z3653,Z3653⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4931 u14 14) u22 22),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1894,(R (R (R Z5523 u29 29) u93 93) u100 100),Z1894,Z1894⟩,⟨Z2826,Z6180,Z2826,Z2826⟩,⟨Z3837,Z7515,Z3837,Z3837⟩⟩,⟨⟨(R Z968 u84 84),(R Z5054 u14 14),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2167,(R (R Z5596 u32 32) u100 100),Z2167,Z2167⟩,⟨(R u57 Z3029 57),Z6500,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4211 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4383 u29 29) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,(R (R (R (R Z5102 u29 29) u32 32) u84 84) u93 93),Z1108,Z1108⟩,⟨Z2216,(R (R Z5647 u32 32) u117 117),Z2216,Z2216⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6572,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1370,(R Z5216 u22 22),Z1370,Z1370⟩,⟨(R u126 Z2384 126),Z5765,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3446,(R Z6842 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z496,(R Z4870 u76 76),Z496,Z496⟩,⟨Z1735,(R Z5443 u100 100),Z1735,Z1735⟩,⟨(R u116 Z2599 116),Z5988,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3725,Z7145,Z3725,Z3725⟩⟩,⟨⟨(R u80 (R (R Z806 u72 72) u76 76) 80),(R (R (R Z4971 u14 14) u29 29) u93 93),(R u80 (R (R Z806 u72 72) u76 76) 80),(R u80 (R (R Z806 u72 72) u76 76) 80)⟩,⟨(R u104 Z1961 104),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2878,Z6252,Z2878,Z2878⟩,⟨Z3939,(R Z7593 u28 28),Z3939,Z3939⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4415 u29 29) u93 93),Z35,Z35⟩,⟨(R u7 Z1141 7),(R (R (R Z5123 u32 32) u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2243,(R (R Z5676 u100 100) u117 117),Z2243,Z2243⟩,⟨(R (R Z3233 u61 61) u64 64),Z6644,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4804 u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5235 u22 22) u32 32) u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2426,Z5794,Z2426,Z2426⟩,⟨Z3524,Z6888,Z3524,Z3524⟩⟩,⟨⟨Z548,(R Z4893 u76 76),Z548,Z548⟩,⟨Z1773,Z5474,Z1773,Z1773⟩,⟨(R u116 Z2647 116),Z6036,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3775,Z7224,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4997 u14 14) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R (R Z5563 u29 29) u93 93),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104)⟩,⟨(R u57 Z2945 57),Z6386,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4030 u76 76),Z7727,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4590,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1177,(R Z5151 u84 84),Z1177,Z1177⟩,⟨Z2259,(R Z5701 u100 100),Z2259,Z2259⟩,⟨Z3335,Z6737,Z3335,Z3335⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R (R Z4822 u29 29) u76 76) u93 93) u117 117),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1589,(R Z5272 u22 22),Z1589,Z1589⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5818,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3611,(R Z6961 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4917 u14 14) u84 84) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1833,(R (R (R Z5511 u29 29) u32 32) u93 93),Z1833,Z1833⟩,⟨Z2735,Z6120,Z2735,Z2735⟩,⟨Z3823,Z7274,Z3823,Z3823⟩⟩,⟨⟨Z922,(R Z5020 u14 14),Z922,Z922⟩,⟨(R u121 Z2126 121),(R (R Z5579 u29 29) u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2961 121),Z6448,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4154 u84 84),Z7778,(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z4734 u14 14) u22 22) u76 76),Z159,Z159⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5175 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2295,(R Z5728 u117 117),Z2295,Z2295⟩,⟨Z3385,Z6793,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4847 u76 76) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1672 1),(R (R Z5309 u22 22) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z5848 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,Z7091,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z725 7),(R Z4955 u14 14),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1920 u103 103) u117 117),(R (R (R Z5527 u29 29) u93 93) u100 100),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z2837,(R Z6194 u28 28),Z2837,Z2837⟩,⟨Z3859,(R Z7524 u28 28),Z3859,Z3859⟩⟩,⟨⟨Z976,(R (R (R Z5061 u22 22) u84 84) u100 100),Z976,Z976⟩,⟨Z2177,(R Z5615 u32 32),Z2177,Z2177⟩,⟨(R u57 Z3033 57),Z6508,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4231 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4390 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1118,(R (R (R Z5106 u29 29) u84 84) u93 93),Z1118,Z1118⟩,⟨Z2224,(R Z5658 u100 100),Z2224,Z2224⟩,⟨(R Z3120 u128 128),Z6588,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1376,(R (R (R (R Z5223 u22 22) u29 29) u93 93) u100 100),Z1376,Z1376⟩,⟨(R u126 Z2391 126),Z5771,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3500,Z6848,Z3500,Z3500⟩⟩,⟨⟨Z514,(R Z4874 u76 76),Z514,Z514⟩,⟨Z1755,(R (R Z5450 u100 100) u117 117),Z1755,Z1755⟩,⟨Z2613,Z5998,Z2613,Z2613⟩,⟨Z3737,Z7154,Z3737,Z3737⟩⟩,⟨⟨Z811,(R (R (R (R Z4975 u14 14) u29 29) u93 93) u117 117),Z811,Z811⟩,⟨(R u104 Z1966 104),(R (R Z5551 u29 29) u93 93),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2907 104),Z6268,(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R (R Z3978 u76 76) u84 84),Z7608,(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4422 u32 32) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1148 7),(R (R Z5132 u84 84) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2247,(R Z5680 u100 100),Z2247,Z2247⟩,⟨(R Z3258 u128 128),Z6664,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4810 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5240 u22 22) u32 32),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2433,(R Z5798 u117 117),Z2433,Z2433⟩,⟨Z3547,Z6892,Z3547,Z3547⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4900 u76 76) u117 117),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1789,Z5480,Z1789,Z1789⟩,⟨Z2658,Z6060,Z2658,Z2658⟩,⟨Z3782,Z7241,Z3782,Z3782⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z5001 u14 14) u100 100),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2083,(R (R Z5567 u29 29) u93 93),Z2083,Z2083⟩,⟨(R u121 Z2949 121),Z6406,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4082 u14 14),(R Z7742 u28 28),(R Z4082 u14 14),(R Z4082 u14 14)⟩⟩⟩,⟨⟨⟨Z88,Z4614,Z88,Z88⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5156 u84 84),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2264,(R Z5706 u100 100),Z2264,Z2264⟩,⟨Z3352,Z6744,Z3352,Z3352⟩⟩,⟨⟨Z387,(R (R Z4830 u32 32) u76 76),Z387,Z387⟩,⟨(R Z1601 u93 93),(R Z5280 u22 22),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u80 Z2484 80),Z5827,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3633,Z7018,Z3633,Z3633⟩⟩,⟨⟨Z683,(R (R Z4922 u14 14) u22 22),Z683,Z683⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R (R Z5515 u29 29) u32 32) u93 93),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6138,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3827,(R Z7322 u28 28),Z3827,Z3827⟩⟩,⟨⟨Z942,(R Z5024 u14 14),Z942,Z942⟩,⟨Z2140,(R (R (R Z5583 u29 29) u93 93) u117 117),Z2140,Z2140⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6464,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4171 u84 84),Z7814,(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4741 u14 14) u76 76),Z163,Z163⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5182 u84 84),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R Z2321 u61 61),Z5738,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3412,(R Z6808 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u26 Z454 26),(R Z4854 u76 76),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R u65 Z1695 65),(R (R (R Z5419 u29 29) u93 93) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z5956,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3672,Z7099,Z3672,Z3672⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4959 u14 14),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1924,(R (R (R Z5531 u29 29) u93 93) u100 100),Z1924,Z1924⟩,⟨Z2848,Z6204,Z2848,Z2848⟩,⟨Z3863,Z7535,Z3863,Z3863⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5068 u22 22) u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2186,(R (R Z5621 u32 32) u117 117),Z2186,Z2186⟩,⟨(R u121 Z3047 121),Z6524,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4250 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4334,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1049 u29 29),(R Z5092 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2196,(R Z5633 u32 32),Z2196,Z2196⟩,⟨(R u121 Z3058 121),(R Z6542 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4746 u14 14) u76 76),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1352,(R (R Z5189 u84 84) u117 117),Z1352,Z1352⟩,⟨Z2344,Z5756,Z2344,Z2344⟩,⟨Z3427,(R Z6819 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4863 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1704 65),(R (R Z5426 u29 29) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z5968,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3710,Z7120,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z749 71),(R Z4964 u14 14),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z1951 104),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2860,Z6220,Z2860,Z2860⟩,⟨Z3880,(R Z7578 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4400 u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1127 u94 94),(R (R (R Z5112 u29 29) u84 84) u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2236,(R (R Z5668 u100 100) u117 117),Z2236,Z2236⟩,⟨(R u126 Z3204 126),Z6616,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4777 u22 22) u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1388,(R (R (R Z5228 u22 22) u29 29) u93 93),Z1388,Z1388⟩,⟨Z2402,Z5778,Z2402,Z2402⟩,⟨Z3509,Z6865,Z3509,Z3509⟩⟩,⟨⟨Z535,(R Z4882 u76 76),Z535,Z535⟩,⟨(R Z1760 u100 100),Z5466,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2637 u52 52),Z6014,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3754,(R Z7205 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),(R (R Z5556 u29 29) u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z6350,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,⟨(R (R Z4002 u76 76) u100 100),(R Z7690 u28 28),(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4524,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1165 71),(R Z5142 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2252,(R (R Z5689 u100 100) u117 117),Z2252,Z2252⟩,⟨Z3319,Z6700,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4815 u29 29) u76 76) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R Z5246 u22 22) u32 32),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R Z2448 u103 103),Z5805,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3570,Z6898,Z3570,Z3570⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4908 u14 14) u32 32) u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5488,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u116 Z2703 116),Z6090,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3789,(R Z7251 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5012 u14 14),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2112 121),(R (R Z5572 u29 29) u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2954 121),Z6420,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4124 u22 22) u84 84),(R Z7751 u28 28),(R (R Z4124 u22 22) u84 84),(R (R Z4124 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4654,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1223,(R Z5163 u84 84),Z1223,Z1223⟩,⟨Z2274,Z5714,Z2274,Z2274⟩,⟨Z3372,(R Z6754 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4839 u76 76) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u80 Z1638 80),(R Z5290 u22 22),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2493 80),(R Z5834 u117 117),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3647,Z7045,Z3647,Z3647⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4928 u14 14) u22 22),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1885,(R (R (R Z5520 u29 29) u32 32) u93 93),Z1885,Z1885⟩,⟨(R u126 Z2816 126),Z6160,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3832,Z7497,Z3832,Z3832⟩⟩,⟨⟨(R Z964 u84 84),(R Z5046 u14 14),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5590 u32 32) u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),Z6484,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4199 u22 22) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4376 u29 29) u93 93) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5097 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2209,(R Z5644 u32 32),Z2209,Z2209⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6556 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z194,(R (R (R Z4751 u22 22) u76 76) u84 84),Z194,Z194⟩,⟨(R Z1364 u28 28),(R Z5213 u22 22),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2377 126),Z5760,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3441,Z6835,Z3441,Z3441⟩⟩,⟨⟨(R Z491 u90 90),(R Z4867 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1726,(R (R Z5430 u29 29) u93 93),Z1726,Z1726⟩,⟨(R u116 Z2590 116),Z5980,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3716,(R Z7133 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u80 Z794 80),(R (R (R Z4968 u14 14) u29 29) u93 93),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1957,(R (R Z5543 u29 29) u93 93),Z1957,Z1957⟩,⟨(R (R Z2874 u103 103) u117 117),Z6240,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,⟨Z3884,(R Z7589 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4407 u29 29) u93 93) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),(R (R Z5116 u32 32) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2240,(R Z5672 u100 100),Z2240,Z2240⟩,⟨Z3211,Z6632,Z3211,Z3211⟩⟩,⟨⟨Z293,(R (R (R Z4799 u29 29) u76 76) u93 93),Z293,Z293⟩,⟨Z1392,(R (R (R Z5232 u22 22) u29 29) u93 93),Z1392,Z1392⟩,⟨Z2415,Z5790,Z2415,Z2415⟩,⟨Z3519,Z6884,Z3519,Z3519⟩⟩,⟨⟨(R Z543 u76 76),(R Z4887 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1764 u100 100),Z5471,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2644 116),Z6028,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3760,(R Z7217 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4993 u14 14) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),(R (R Z5560 u29 29) u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),(R Z6364 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4020 u76 76),Z7708,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4554,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1172 71),(R Z5148 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,(R Z5696 u100 100),Z2256,Z2256⟩,⟨Z3325,Z6724,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4819 u29 29) u76 76) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1585,(R Z5266 u22 22),Z1585,Z1585⟩,⟨(R Z2453 u103 103),(R Z5812 u117 117),(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3608,Z6913,Z3608,Z3608⟩⟩,⟨⟨Z647,(R (R Z4912 u14 14) u84 84),Z647,Z647⟩,⟨Z1820,Z5502,Z1820,Z1820⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6108,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3806,Z7261,Z3806,Z3806⟩⟩,⟨⟨Z917,(R (R Z5017 u14 14) u117 117),Z917,Z917⟩,⟨(R u121 Z2121 121),(R (R Z5576 u29 29) u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2958 121),Z6434,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4146 u84 84),(R Z7765 u28 28),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z4706,Z141,Z141⟩,⟨(R (R Z1233 u72 72) u84 84),(R Z5171 u84 84),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5720,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3378,Z6761,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4844 u76 76) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1659,(R Z5302 u22 22),Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R Z5839 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3656,Z7084,Z3656,Z3656⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4934 u14 14) u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1897,(R (R (R Z5524 u29 29) u93 93) u100 100),Z1897,Z1897⟩,⟨Z2827,Z6184,Z2827,Z2827⟩,⟨Z3840,Z7518,Z3840,Z3840⟩⟩,⟨⟨Z969,(R (R Z5058 u22 22) u84 84),Z969,Z969⟩,⟨Z2171,(R Z5598 u32 32),Z2171,Z2171⟩,⟨(R u57 Z3030 57),Z6502,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4214 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4384 u29 29) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1112,(R (R (R (R Z5103 u29 29) u84 84) u93 93) u100 100),Z1112,Z1112⟩,⟨Z2219,(R (R Z5648 u32 32) u117 117),Z2219,Z2219⟩,⟨(R u116 Z3105 116),Z6576,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4758 u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1372,(R Z5219 u22 22),Z1372,Z1372⟩,⟨(R u126 Z2386 126),Z5766,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3447,(R Z6844 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z499,(R Z4871 u76 76),Z499,Z499⟩,⟨Z1743,(R Z5444 u100 100),Z1743,Z1743⟩,⟨(R u116 Z2602 116),(R Z5990 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3729,Z7146,Z3729,Z3729⟩⟩,⟨⟨(R u80 (R Z808 u72 72) 80),(R (R (R Z4972 u14 14) u29 29) u93 93),(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,⟨(R u104 Z1962 104),(R (R Z5548 u29 29) u93 93),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z6256 u28 28),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨(R (R Z3974 u14 14) u76 76),(R Z7594 u28 28),(R (R Z3974 u14 14) u76 76),(R (R Z3974 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4418 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1143 7),(R (R Z5126 u32 32) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2244,(R Z5677 u100 100),Z2244,Z2244⟩,⟨(R (R Z3234 u61 61) u64 64),Z6652,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4806 u76 76),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5237 u22 22) u32 32),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2427,Z5795,Z2427,Z2427⟩,⟨Z3525,Z6889,Z3525,Z3525⟩⟩,⟨⟨Z550,(R Z4895 u76 76),Z550,Z550⟩,⟨Z1779,Z5475,Z1779,Z1779⟩,⟨(R u116 Z2648 116),Z6040,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3776,(R Z7228 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z859,(R (R (R Z4998 u14 14) u100 100) u117 117),Z859,Z859⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R (R Z5564 u29 29) u93 93),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104)⟩,⟨(R u57 Z2946 57),Z6392,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4042 u76 76),(R Z7735 u28 28),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4594,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1182,(R Z5152 u84 84),Z1182,Z1182⟩,⟨Z2260,(R (R Z5702 u100 100) u117 117),Z2260,Z2260⟩,⟨Z3337,(R Z6738 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4823 u29 29) u76 76) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1597,(R Z5275 u22 22),Z1597,Z1597⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),(R Z5819 u117 117),(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,⟨Z3613,Z6964,Z3613,Z3613⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4918 u14 14) u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R (R Z5512 u29 29) u32 32) u93 93),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6124,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3824,Z7287,Z3824,Z3824⟩⟩,⟨⟨Z926,(R Z5021 u14 14),Z926,Z926⟩,⟨(R u121 Z2128 121),(R (R Z5580 u29 29) u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2962 121),Z6452,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4158 u84 84),Z7799,(R Z4158 u84 84),(R Z4158 u84 84)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4736 u14 14) u76 76),Z160,Z160⟩,⟨(R u121 Z1276 121),(R Z5176 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,Z5729,Z2310,Z2310⟩,⟨Z3386,(R Z6796 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4848 u76 76) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),(R Z5310 u22 22),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z5852,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3665,Z7092,Z3665,Z3665⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4956 u14 14),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R Z1921 u103 103) u117 117),(R (R (R (R Z5528 u29 29) u93 93) u100 100) u117 117),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨Z2838,(R Z6196 u28 28),Z2838,Z2838⟩,⟨Z3860,(R Z7525 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z982,(R (R Z5064 u22 22) u84 84),Z982,Z982⟩,⟨Z2180,(R Z5616 u32 32),Z2180,Z2180⟩,⟨(R u57 Z3034 57),Z6512,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4239 u22 22) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4391 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1121,(R (R (R Z5107 u29 29) u84 84) u93 93),Z1121,Z1121⟩,⟨Z2225,(R Z5661 u100 100),Z2225,Z2225⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6592,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4772 u22 22) u76 76) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1377,(R (R (R Z5224 u22 22) u29 29) u93 93),Z1377,Z1377⟩,⟨(R u126 Z2393 126),Z5772,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3501,Z6853,Z3501,Z3501⟩⟩,⟨⟨Z515,(R Z4875 u76 76),Z515,Z515⟩,⟨Z1756,(R Z5452 u100 100),Z1756,Z1756⟩,⟨Z2632,Z6000,Z2632,Z2632⟩,⟨Z3738,Z7155,Z3738,Z3738⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4976 u14 14) u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1968,(R (R Z5552 u29 29) u93 93),Z1968,Z1968⟩,⟨Z2908,Z6272,Z2908,Z2908⟩,⟨(R Z3990 u76 76),Z7614,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4434 u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1149 7),(R (R Z5133 u84 84) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2248,(R (R Z5683 u100 100) u117 117),Z2248,Z2248⟩,⟨(R Z3259 u128 128),Z6672,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4811 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5241 u22 22) u32 32),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2437,Z5799,Z2437,Z2437⟩,⟨Z3550,Z6893,Z3550,Z3550⟩⟩,⟨⟨Z599,(R Z4902 u76 76),Z599,Z599⟩,⟨Z1790,Z5481,Z1790,Z1790⟩,⟨Z2665,Z6068,Z2665,Z2665⟩,⟨Z3783,Z7244,Z3783,Z3783⟩⟩,⟨⟨(R Z887 u22 22),(R Z5002 u14 14),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u57 Z2086 57),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2950 121),Z6408,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4083 u14 14),(R Z7744 u28 28),(R Z4083 u14 14),(R Z4083 u14 14)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4632,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1207 u32 32),(R Z5157 u84 84),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2266,(R Z5707 u100 100),Z2266,Z2266⟩,⟨Z3353,Z6745,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4831 u32 32) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1602 u93 93),(R Z5283 u22 22),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u104 Z2485 104),(R Z5828 u117 117),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3635,Z7019,Z3635,Z3635⟩⟩,⟨⟨Z687,(R (R (R (R Z4923 u14 14) u22 22) u29 29) u93 93),Z687,Z687⟩,⟨Z1871,(R (R (R Z5516 u29 29) u32 32) u93 93),Z1871,Z1871⟩,⟨(R u126 Z2809 126),Z6142,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3828,(R Z7354 u28 28),Z3828,Z3828⟩⟩,⟨⟨Z943,(R Z5031 u14 14),Z943,Z943⟩,⟨Z2151,(R (R Z5585 u29 29) u93 93),Z2151,Z2151⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6468,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4174 u84 84) u117 117),Z7819,(R (R Z4174 u84 84) u117 117),(R (R Z4174 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4742 u14 14) u76 76),Z164,Z164⟩,⟨(R u30 (R u26 Z1294 26) 30),(R (R Z5183 u84 84) u117 117),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2323,Z5741,Z2323,Z2323⟩,⟨Z3413,Z6810,Z3413,Z3413⟩⟩,⟨⟨(R u26 Z456 26),(R Z4859 u76 76),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u65 Z1698 65),(R (R Z5421 u29 29) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2556 u117 117),Z5958,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3675,Z7100,Z3675,Z3675⟩⟩,⟨⟨(R u71 Z742 71),(R Z4960 u14 14),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1931,(R (R Z5532 u29 29) u93 93),Z1931,Z1931⟩,⟨Z2850,Z6206,Z2850,Z2850⟩,⟨Z3864,Z7548,Z3864,Z3864⟩⟩,⟨⟨Z1023,(R (R (R Z5069 u22 22) u84 84) u117 117),Z1023,Z1023⟩,⟨Z2187,(R Z5623 u32 32),Z2187,Z2187⟩,⟨(R u121 Z3048 121),Z6532,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4313 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4342,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1072 u117 117),(R Z5093 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2198,(R Z5636 u32 32),Z2198,Z2198⟩,⟨(R u121 Z3059 121),(R Z6544 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z4747 u14 14) u76 76) u117 117),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1358,(R Z5191 u84 84),Z1358,Z1358⟩,⟨Z2345,(R Z5757 u117 117),Z2345,Z2345⟩,⟨Z3428,Z6825,Z3428,Z3428⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4864 u76 76) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1712,(R (R (R Z5427 u29 29) u93 93) u117 117),Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),Z5974,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3712,Z7121,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z751 71),(R Z4965 u14 14),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1952 104),(R (R Z5540 u29 29) u93 93),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2869,Z6222,Z2869,Z2869⟩,⟨Z3881,Z7581,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4403 u29 29) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1128 u94 94),(R (R (R Z5113 u29 29) u84 84) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2237,(R Z5669 u100 100),Z2237,Z2237⟩,⟨(R u126 Z3205 126),Z6618,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z290,(R (R Z4778 u22 22) u76 76),Z290,Z290⟩,⟨Z1389,(R (R (R Z5229 u22 22) u29 29) u93 93),Z1389,Z1389⟩,⟨Z2404,(R Z5784 u117 117),Z2404,Z2404⟩,⟨Z3512,Z6866,Z3512,Z3512⟩⟩,⟨⟨Z538,(R Z4883 u76 76),Z538,Z538⟩,⟨(R Z1761 u100 100),Z5467,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2640 116),Z6016,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3756,Z7211,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4989 u14 14) u32 32),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),(R (R Z5557 u29 29) u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2917 116),Z6352,(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨(R (R Z4004 u76 76) u100 100),(R Z7691 u28 28),(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4526,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1167 71),(R (R Z5144 u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2253,(R Z5690 u100 100),Z2253,Z2253⟩,⟨Z3320,Z6708,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4816 u29 29) u76 76) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1578 u32 32),(R (R Z5248 u22 22) u100 100),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2449 u103 103),Z5806,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3572,Z6900,Z3572,Z3572⟩⟩,⟨⟨Z629,(R (R (R Z4909 u14 14) u84 84) u100 100),Z629,Z629⟩,⟨(R Z1815 u100 100),Z5492,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6092,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3801,(R Z7253 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5013 u14 14),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2955 121),Z6422,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4130 u84 84),(R Z7753 u28 28),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4666,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5165 u84 84),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2280,Z5715,Z2280,Z2280⟩,⟨Z3373,Z6756,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4840 u76 76) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u80 Z1640 80),(R Z5292 u22 22),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u104 (R u80 Z2495 80) 104),Z5836,(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,⟨Z3649,Z7046,Z3649,Z3649⟩⟩,⟨⟨Z705,(R (R Z4929 u14 14) u22 22),Z705,Z705⟩,⟨Z1888,(R (R (R Z5521 u29 29) u93 93) u100 100),Z1888,Z1888⟩,⟨(R u126 Z2818 126),Z6168,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3833,Z7508,Z3833,Z3833⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5051 u14 14) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2164,(R (R Z5591 u32 32) u100 100),Z2164,Z2164⟩,⟨(R u57 Z3021 57),Z6492,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4200 u22 22) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4379 u29 29) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1103,(R (R Z5098 u84 84) u117 117),Z1103,Z1103⟩,⟨Z2212,(R Z5645 u32 32),Z2212,Z2212⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6560 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z4754 u29 29) u76 76) u84 84) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1365 u28 28),(R Z5214 u22 22),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2380 126),Z5762,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,(R Z6840 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4868 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1729,(R Z5435 u32 32),Z1729,Z1729⟩,⟨Z2596,Z5984,Z2596,Z2596⟩,⟨Z3719,(R Z7134 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z4969 u14 14) u29 29) u93 93),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1959,(R (R Z5544 u29 29) u93 93),Z1959,Z1959⟩,⟨(R (R Z2875 u103 103) u117 117),Z6244,(R (R Z2875 u103 103) u117 117),(R (R Z2875 u103 103) u117 117)⟩,⟨Z3885,(R Z7590 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1137 7),(R (R Z5117 u32 32) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2241,(R Z5673 u100 100),Z2241,Z2241⟩,⟨Z3231,Z6638,Z3231,Z3231⟩⟩,⟨⟨(R Z294 u72 72),(R Z4802 u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1393,(R (R (R Z5233 u22 22) u29 29) u93 93),Z1393,Z1393⟩,⟨Z2423,Z5791,Z2423,Z2423⟩,⟨Z3521,Z6885,Z3521,Z3521⟩⟩,⟨⟨(R Z544 u76 76),(R Z4888 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1765,Z5472,Z1765,Z1765⟩,⟨(R u116 Z2645 116),Z6030,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3762,Z7220,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4995 u14 14) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z2070 104),(R (R Z5561 u29 29) u93 93),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z2940 57),Z6368,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4022 u76 76),Z7714,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4562,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1174 71),(R Z5149 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2257,(R (R Z5698 u100 100) u117 117),Z2257,Z2257⟩,⟨Z3326,Z6734,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4820 u29 29) u76 76) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1586,(R Z5268 u22 22),Z1586,Z1586⟩,⟨Z2454,Z5816,Z2454,Z2454⟩,⟨Z3609,(R Z6949 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4913 u14 14) u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1822,(R (R (R (R Z5509 u29 29) u32 32) u93 93) u100 100),Z1822,Z1822⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6114,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨Z3808,Z7265,Z3808,Z3808⟩⟩,⟨⟨Z919,(R Z5018 u14 14),Z919,Z919⟩,⟨(R u121 Z2123 121),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2959 121),Z6436,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4147 u84 84),(R Z7767 u28 28),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨Z155,Z4707,Z155,Z155⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5172 u84 84),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5723,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3382,(R Z6769 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1663 1),(R Z5305 u22 22),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z5842,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3658,(R Z7085 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4952 u14 14) u29 29) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1902,(R (R (R Z5525 u29 29) u93 93) u100 100),Z1902,Z1902⟩,⟨Z2830,Z6188,Z2830,Z2830⟩,⟨Z3854,(R Z7522 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z971,(R (R (R (R Z5059 u22 22) u29 29) u84 84) u93 93),Z971,Z971⟩,⟨Z2173,(R Z5600 u32 32),Z2173,Z2173⟩,⟨(R u57 Z3031 57),Z6504,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4218 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4387 u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R (R (R Z5104 u29 29) u84 84) u93 93),Z1114,Z1114⟩,⟨Z2220,(R (R Z5649 u32 32) u117 117),Z2220,Z2220⟩,⟨(R u116 Z3106 116),Z6580,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4762 u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1373,(R Z5220 u22 22),Z1373,Z1373⟩,⟨(R u126 Z2388 126),Z5768,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3489,(R Z6845 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z500,(R (R Z4872 u76 76) u117 117),Z500,Z500⟩,⟨Z1744,(R Z5446 u100 100),Z1744,Z1744⟩,⟨Z2605,(R Z5992 u28 28),Z2605,Z2605⟩,⟨Z3733,Z7148,Z3733,Z3733⟩⟩,⟨⟨(R u80 (R (R Z809 u72 72) u76 76) 80),(R (R (R Z4973 u14 14) u29 29) u93 93),(R u80 (R (R Z809 u72 72) u76 76) 80),(R u80 (R (R Z809 u72 72) u76 76) 80)⟩,⟨(R u104 Z1963 104),(R (R Z5549 u29 29) u93 93),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6260,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R (R Z3975 u14 14) u76 76),(R Z7596 u28 28),(R (R Z3975 u14 14) u76 76),(R (R Z3975 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4419 u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1145 7),(R (R Z5127 u84 84) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2245,(R Z5678 u100 100),Z2245,Z2245⟩,⟨(R (R Z3235 u61 61) u64 64),Z6658,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z298,(R Z4807 u76 76),Z298,Z298⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5238 u22 22) u32 32),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2428,Z5796,Z2428,Z2428⟩,⟨Z3545,Z6890,Z3545,Z3545⟩⟩,⟨⟨Z555,(R Z4897 u76 76),Z555,Z555⟩,⟨Z1787,Z5478,Z1787,Z1787⟩,⟨(R u116 Z2649 116),Z6052,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3778,Z7234,Z3778,Z3778⟩⟩,⟨⟨Z864,(R (R Z4999 u14 14) u100 100),Z864,Z864⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),(R (R Z5565 u29 29) u93 93),(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨(R u57 Z2947 57),Z6400,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R (R Z4067 u14 14) u29 29) u93 93),(R Z7737 u28 28),(R (R (R Z4067 u14 14) u29 29) u93 93),(R (R (R Z4067 u14 14) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4602,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5154 u84 84),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2261,(R (R Z5703 u100 100) u117 117),Z2261,Z2261⟩,⟨Z3341,Z6740,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4824 u29 29) u76 76) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1598,(R Z5278 u22 22),Z1598,Z1598⟩,⟨(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),Z5820,(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3620,Z6985,Z3620,Z3620⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4919 u14 14) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1842 u52 52),(R (R (R Z5513 u29 29) u32 32) u93 93),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6128,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3825,Z7289,Z3825,Z3825⟩⟩,⟨⟨Z938,(R Z5022 u14 14),Z938,Z938⟩,⟨Z2131,(R (R (R Z5581 u29 29) u93 93) u117 117),Z2131,Z2131⟩,⟨(R u121 Z2963 121),(R Z6456 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4160 u84 84),Z7800,(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z4737 u14 14) u29 29) u76 76) u93 93),Z161,Z161⟩,⟨(R u121 Z1277 121),(R (R Z5179 u84 84) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5731,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3388,Z6799,Z3388,Z3388⟩⟩,⟨⟨Z436,(R Z4849 u76 76),Z436,Z436⟩,⟨(R u65 Z1692 65),(R Z5312 u22 22),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z5856,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3668,Z7096,Z3668,Z3668⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4957 u14 14),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1922 u117 117),(R (R (R Z5529 u29 29) u93 93) u100 100),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2839,Z6200,Z2839,Z2839⟩,⟨Z3861,(R Z7527 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5065 u22 22) u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2183,(R Z5617 u32 32),Z2183,Z2183⟩,⟨(R u121 Z3045 121),Z6518,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4240 u22 22) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4392 u29 29) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1123 u94 94),(R (R (R Z5108 u29 29) u84 84) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2226,(R Z5663 u100 100),Z2226,Z2226⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6600,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z247,(R (R Z4774 u22 22) u76 76),Z247,Z247⟩,⟨Z1379,(R (R (R Z5225 u22 22) u29 29) u93 93),Z1379,Z1379⟩,⟨(R u126 Z2394 126),Z5773,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3503,Z6856,Z3503,Z3503⟩⟩,⟨⟨Z517,(R Z4876 u76 76),Z517,Z517⟩,⟨Z1757,Z5454,Z1757,Z1757⟩,⟨Z2633,Z6002,Z2633,Z2633⟩,⟨Z3739,Z7167,Z3739,Z3739⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4977 u14 14) u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1969,(R (R Z5553 u29 29) u93 93),Z1969,Z1969⟩,⟨(R u116 (R u104 Z2910 104) 116),Z6280,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩,⟨(R (R (R Z3995 u29 29) u76 76) u93 93),Z7627,(R (R (R Z3995 u29 29) u76 76) u93 93),(R (R (R Z3995 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4478 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1158 71),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2249,(R Z5684 u100 100),Z2249,Z2249⟩,⟨(R Z3260 u128 128),Z6690,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4812 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1553,(R (R Z5242 u22 22) u32 32),Z1553,Z1553⟩,⟨Z2439,Z5800,Z2439,Z2439⟩,⟨Z3564,Z6894,Z3564,Z3564⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z4904 u14 14) u22 22) u84 84),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1791,Z5482,Z1791,Z1791⟩,⟨(R u116 Z2693 116),Z6076,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3784,(R Z7248 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z897,(R Z5004 u14 14),Z897,Z897⟩,⟨(R u57 Z2089 57),(R (R Z5569 u29 29) u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2951 121),(R Z6410 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4084 u14 14),(R Z7745 u28 28),(R Z4084 u14 14),(R Z4084 u14 14)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4636 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1210,(R Z5158 u84 84),Z1210,Z1210⟩,⟨Z2267,Z5709,Z2267,Z2267⟩,⟨Z3355,Z6750,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4836 u32 32) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1603 u93 93),(R Z5286 u22 22),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u80 Z2487 80),Z5829,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3642,Z7039,Z3642,Z3642⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z4925 u14 14) u22 22) u100 100),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1874,(R (R (R (R Z5517 u29 29) u32 32) u93 93) u117 117),Z1874,Z1874⟩,⟨(R u126 Z2812 126),Z6144,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3829,(R Z7358 u28 28),Z3829,Z3829⟩⟩,⟨⟨Z956,(R Z5033 u14 14),Z956,Z956⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5587 u32 32) u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6472,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4176 u84 84) u117 117),Z7827,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4743 u14 14) u76 76),Z165,Z165⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5184 u84 84),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2332,Z5742,Z2332,Z2332⟩,⟨Z3422,Z6811,Z3422,Z3422⟩⟩,⟨⟨(R Z462 u14 14),(R Z4860 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1700 65),(R (R Z5423 u29 29) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z5960,Z2560,Z2560⟩,⟨Z3677,Z7103,Z3677,Z3677⟩⟩,⟨⟨(R u71 Z745 71),(R Z4961 u14 14),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5533 u29 29) u93 93),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2851,Z6208,Z2851,Z2851⟩,⟨Z3866,Z7561,Z3866,Z3866⟩⟩,⟨⟨(R (R Z1044 u22 22) u29 29),(R (R Z5071 u22 22) u84 84),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2188,(R (R Z5628 u32 32) u117 117),Z2188,Z2188⟩,⟨(R u121 Z3055 121),(R Z6536 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4315 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35321 ok35321)
