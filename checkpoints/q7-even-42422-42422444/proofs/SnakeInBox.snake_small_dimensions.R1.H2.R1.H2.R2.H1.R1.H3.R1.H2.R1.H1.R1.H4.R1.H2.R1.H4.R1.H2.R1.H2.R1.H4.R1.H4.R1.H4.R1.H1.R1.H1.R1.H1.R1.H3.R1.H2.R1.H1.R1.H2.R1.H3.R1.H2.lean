import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s35187 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 102266124582956) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104460) (lf 1026920779055136822) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1957999) (lf 134703462809670) (lf 1957999) (lf 1957999))) (node (node (lf 79174032212100) (lf 1008900883859898412) (lf 79174032212100) (lf 79174032212100)) (node (lf 11216124826914795126800) (lf 13691240524) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5704933443) (lf 9150593979034708475980) (lf 5704933443) (lf 5704933443)) (node (lf 8523800679) (lf 7969849200743446724620) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 1008922871206674443) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 7527136367765052981292) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 1117018059967381604) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227925) (lf 7453376403172240179226) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 125351036878872) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1008911876090232884) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 134700510019610) (lf 15369789635) (lf 15369789635)) (node (lf 3211601) (lf 7969885249331675054128) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335429) (lf 123154362794008) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 14362001460) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963875027648652) (lf 8265096210403906191418) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 131957436235950) (lf 828743704423596040) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 112711552868493) (lf 125351036878859) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 126458870415456) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 8855401042256591503444) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307161176) (lf 7969741118750436147220) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 116558232961156) (lf 123153758814219) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564735) (lf 8412670155297269645356) (lf 1564735) (lf 1564735)) (node (lf 136904298930391) (lf 1103472077786349576) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195173) (lf 7969903257133114802212) (lf 3195173) (lf 3195173))) (node (node (lf 1843345) (lf 954868679756480536) (lf 1843345) (lf 1843345)) (node (lf 15369674949) (lf 1008922871206674484) (lf 15369674949) (lf 15369674949)) (node (lf 1099008066820260004) (lf 1103486373450989606) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293535) (lf 1071964475802632260) (lf 3293535) (lf 3293535)))) (node (node (node (lf 2483101701) (lf 1138740) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 12214681654) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 1116994970625966138) (lf 13893198023) (lf 13893198023)) (node (lf 132507057660081) (lf 8191327221019652587528) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302667) (lf 1116992771199516683) (lf 1302667) (lf 1302667)) (node (lf 11437512780695877238806) (lf 136355548954736) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775721031) (lf 1035944470984310868) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 7674593214670058078230) (lf 3187075) (lf 3187075))) (node (node (lf 963870385950048390) (lf 11543085080) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115691405471) (lf 1035922479409578028) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825498701911) (lf 1103478675124649996) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244337) (lf 101166210678822) (lf 3244337) (lf 3244337))) (node (node (lf 15235080355) (lf 1008922871206674456) (lf 15235080355) (lf 15235080355)) (node (lf 15503843527) (lf 1117015860944044084) (lf 15503843527) (lf 15503843527)) (node (lf 135805726941351) (lf 1103489672657010736) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342697) (lf 7453376422963449479230) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221798021) (lf 15436144742) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 116561118134336) (lf 7449600047) (lf 7449600047)) (node (lf 12396716473473078755344) (lf 8855464081656258527296) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2007219) (lf 8781316788803793485836) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 963875879145439243) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 7084369473998944649260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 117656200757334) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 8191246163922941165590) (lf 3293449) (lf 3293449))) (node (node (lf 12550627475) (lf 819749693805658136) (lf 12550627475) (lf 12550627475)) (node (lf 12953526449) (lf 1026920777309929524) (lf 12953526449) (lf 12953526449)) (node (lf 193520556818520) (lf 1103490770289606676) (lf 193520556818520) (lf 193520556818520)) (node (lf 3342661) (lf 7305793452179133595690) (lf 3342661) (lf 3342661))) (node (node (lf 125355869642884) (lf 1080987063388209176) (lf 125355869642884) (lf 125355869642884)) (node (lf 118760544960648) (lf 7084387493895012302902) (lf 118760544960648) (lf 118760544960648)) (node (lf 1621361844068098150) (lf 134706147819630) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3482023) (lf 7969930299621600002122) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548869) (lf 3506559) (lf 548869) (lf 548869)) (node (lf 90068884532267569981440010) (lf 123156845821996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082829) (lf 9150666024534118629430) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574823) (lf 134703731245130) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 352267) (lf 1116987274648551468) (lf 352267) (lf 352267)) (node (lf 132503030849709) (lf 126458065109076) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 9150611993433217990732) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 7969885229540465754124) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 116556688949259) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 8412580083304722071596) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287348761) (lf 1080990361923174502) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227927) (lf 7969759141945038684196) (lf 3227927) (lf 3227927))) (node (node (lf 1564831) (lf 8456142872) (lf 1564831) (lf 1564831)) (node (lf 55530505150469) (lf 1080969471201902644) (lf 55530505150469) (lf 55530505150469)) (node (lf 1035953273856082082) (lf 1103486373316771876) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391829) (lf 882809992917844030) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335431) (lf 9060565016) (lf 1335431) (lf 1335431)) (node (lf 3288703013) (lf 868404) (lf 3288703013) (lf 3288703013)) (node (lf 6376005711) (lf 954865384040333370) (lf 6376005711) (lf 6376005711)) (node (lf 131407076245678) (lf 828753600028393480) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046280383705464964) (lf 136348502523956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550856883) (lf 15033417824) (lf 12550856883) (lf 12550856883)) (node (lf 1531270608053633044) (lf 8486511196778003169364) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905708437688) (lf 972878684514615316) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 47830836387863) (lf 125352782102539) (lf 47830836387863) (lf 47830836387863)) (node (lf 69823350956087) (lf 954857687458938924) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711885013) (lf 1103486371437723656) (lf 16711885013) (lf 16711885013)) (node (lf 3211559) (lf 7305676356389798494246) (lf 3211559) (lf 3211559))) (node (node (lf 2617548835) (lf 105560230330392) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 1117009263874179124) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 1103496269055787046) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 999907981276201030) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630618117) (lf 12885426183) (lf 4630618117) (lf 4630618117)) (node (lf 1062944631225090188) (lf 105565599039546) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 7896161332227578953792) (lf 16040714439) (lf 16040714439)) (node (lf 132507124760752) (lf 6124985642184786214924) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1433735) (lf 1008908580172857402) (lf 1433735) (lf 1433735)) (node (lf 105015777091751) (lf 864785690750517292) (lf 105015777091751) (lf 105015777091751)) (node (lf 47834326425623) (lf 9150666041026793046100) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 7674611229068567592982) (lf 3260675) (lf 3260675))) (node (node (lf 48929945346069) (lf 12885426200) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911309471) (lf 1080958476085968940) (lf 105015911309471) (lf 105015911309471)) (node (lf 105785658228184424395685918) (lf 1103492968776024076) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3424565) (lf 8191246172719034187814) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 1117009263874179096) (lf 1351717) (lf 1351717)) (node (lf 14027382981) (lf 1117018059967332404) (lf 14027382981) (lf 14027382981)) (node (lf 1108016365720846502) (lf 1103500667773452336) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457387) (lf 936856481612562500) (lf 3457387) (lf 3457387)))) (node (node (node (lf 319495) (lf 16107044875) (lf 319495) (lf 319495)) (node (lf 16040468655) (lf 126456722931776) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353743) (lf 1116998268758081600) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859795) (lf 8781343810401557757964) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 105560230330379) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 819749697295401004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 9150612004428334268512) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244301) (lf 8191264178321450680342) (lf 3244301) (lf 3244301))) (node (node (lf 12550660251) (lf 963864884028997656) (lf 12550660251) (lf 12550660251)) (node (lf 5033730115) (lf 864793387331960884) (lf 5033730115) (lf 5033730115)) (node (lf 15101321433) (lf 1103473178237517846) (lf 15101321433) (lf 15101321433)) (node (lf 3260743) (lf 7969885246033140170794) (lf 3260743) (lf 3260743))) (node (node (lf 10847144907794593103878) (lf 125351439925272) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175202411205714526218) (lf 7896071254737473241142) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 58830516477995) (lf 1103503967247908926) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506547) (lf 8781623070961850581072) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548875) (lf 9328558104) (lf 548875) (lf 548875)) (node (lf 6862972516324592599178) (lf 131952938975276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323589) (lf 8265006138411358617658) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324303) (lf 1103512764549021776) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1400971) (lf 94566456066059) (lf 1400971) (lf 1400971)) (node (lf 132503030833297) (lf 14228111444) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761491) (lf 1035940072937799756) (lf 1761491) (lf 1761491)) (node (lf 16712130743) (lf 6124994653782087483412) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 1080981565829988363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816283967642) (lf 9150449846254446313516) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526426865689) (lf 1080990362862747750) (lf 66526426865689) (lf 66526426865689)) (node (lf 3490073) (lf 936849888569327652) (lf 3490073) (lf 3490073))) (node (node (lf 14966579355) (lf 100064014286872) (lf 14966579355) (lf 14966579355)) (node (lf 11953940565911115702276) (lf 963882476215304244) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1603338648727339076) (lf 1103496268921569316) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3539285) (lf 999903583229689918) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597579) (lf 136348502523928) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 102266795671606) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 9150593969139103825978) (lf 7449731147) (lf 7449731147)) (node (lf 62129856716849) (lf 855785093397463048) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647199) (lf 8456142859) (lf 647199) (lf 647199)) (node (lf 12550824083) (lf 136354743648356) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 1008922873220038740) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007277) (lf 7969930269934786052116) (lf 2007277) (lf 2007277))) (node (node (lf 84023517546404981246148614) (lf 136348502524010) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 69823216705567) (lf 8855401020266358947884) (lf 69823216705567) (lf 69823216705567)) (node (lf 14967005339) (lf 1103496267042521096) (lf 14967005339) (lf 14967005339)) (node (lf 3326247) (lf 7969786164642314584102) (lf 3326247) (lf 3326247))) (node (node (lf 6644097059) (lf 954875276826345496) (lf 6644097059) (lf 6644097059)) (node (lf 12027664488512300269574) (lf 117654858416180) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029808365639) (lf 1103478677137915946) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375461) (lf 972891881070067792) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000343173) (lf 13690830859) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 123157785346106) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412365) (lf 8855392024062220468288) (lf 53331750412365) (lf 53331750412365)) (node (lf 974899) (lf 7010429357724455305228) (lf 974899) (lf 974899))) (node (node (lf 1695919) (lf 102263641948218) (lf 1695919) (lf 1695919)) (node (lf 135802102669463) (lf 1008900880973856812) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 8855446079352376918102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3449251) (lf 7969786155846221561878) (lf 3449251) (lf 3449251))) (node (node (lf 1261056275853262856) (lf 15033171992) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 864796144299262110) (lf 1080958477025542188) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101321375) (lf 1103512759985618956) (lf 15101321375) (lf 15101321375)) (node (lf 3244351) (lf 999890383721447462) (lf 3244351) (lf 3244351))) (node (node (lf 10773348923200854310916) (lf 1035945568885194776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027382921) (lf 1117019159478976564) (lf 14027382921) (lf 14027382921)) (node (lf 9076870067985174806694) (lf 134702926594110) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260783) (lf 8781560015069509140550) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1368199) (lf 1032203) (lf 1368199) (lf 1368199)) (node (lf 12819226791) (lf 12885934144) (lf 12819226791) (lf 12819226791)) (node (lf 132505178579089) (lf 8265096220299510841420) (lf 132505178579089) (lf 132505178579089)) (node (lf 2040053) (lf 7305658327697637818380) (lf 2040053) (lf 2040053))) (node (node (lf 1450129) (lf 105562176995392) (lf 1450129) (lf 1450129)) (node (lf 136352328261814) (lf 7084387488397454164012) (lf 136352328261814) (lf 136352328261814)) (node (lf 135804116066455) (lf 123153758896224) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 8191327228716233981974) (lf 3162383) (lf 3162383))) (node (node (lf 10403094669) (lf 1116987273641295896) (lf 10403094669) (lf 10403094669)) (node (lf 14161584323) (lf 1008908577555300404) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 1103490770423824406) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 855785096081817648) (lf 3195211) (lf 3195211))) (node (node (lf 100617059360931) (lf 1080990361923141656) (lf 100617059360931) (lf 100617059360931)) (node (lf 13758980291) (lf 864791192469504054) (lf 13758980291) (lf 13758980291)) (node (lf 1630361895557480490) (lf 1103500669115629636) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557292929048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837765199679471754) (lf 12482723892) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062963875027697860) (lf 864793391492759610) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 110621361574202983892762670) (lf 134705073422430) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 9887797105876965343236) (lf 117656804573236) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1080961229026328720) (lf 131955757547606) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728659) (lf 1117004866230616140) (lf 1728659) (lf 1728659)) (node (lf 1117028512710705334) (lf 7969669061156398088212) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10182836929063844724740) (lf 1026943867054456843) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 483373) (lf 9150503889449974857772) (lf 483373) (lf 483373)) (node (lf 123709622509781) (lf 1117024657439916144) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244315) (lf 1071957877390688292) (lf 3244315) (lf 3244315))) (node (node (lf 1581215) (lf 1026922976333217816) (lf 1581215) (lf 1581215)) (node (lf 125908377182403) (lf 1080976068271767604) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497681061) (lf 1103512761596231716) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342681) (lf 936856486981271620) (lf 3342681) (lf 3342681)))) (node (node (node (lf 7158066364012550996100) (lf 11543830572) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 117659958689846) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448523) (lf 1026922978078392378) (lf 14027448523) (lf 14027448523)) (node (lf 1657386792259289136) (lf 101164197412872) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1187975) (lf 1008906381149601846) (lf 1187975) (lf 1187975)) (node (lf 1499191) (lf 136354877866086) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 9150611997831264501844) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1720444884563640382) (lf 7305649325995941199894) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118209782145171) (lf 1117024657037197323) (lf 118209782145171) (lf 118209782145171)) (node (lf 96114251527134608588390430) (lf 9150593961442522431532) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14899822746) (lf 1103463281961631756) (lf 14899822746) (lf 14899822746)) (node (lf 3260715) (lf 909828290939273254) (lf 3260715) (lf 3260715))) (node (node (lf 12013838499) (lf 1035940071326973976) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 1026943867054456884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 1103500667370799146) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506533) (lf 999917876880851032) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074117765) (lf 14362402902) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 131953878499386) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192721) (lf 963875880487796800) (lf 62128917192721) (lf 62128917192721)) (node (lf 1666396739890462770) (lf 7674512144379207122956) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473613) (lf 1116994970222805003) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 1080958476085526572) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881991) (lf 8855464093750886432854) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178761) (lf 7969849206241004863510) (lf 3178761) (lf 3178761))) (node (node (lf 10404224882845061103626) (lf 16107044888) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4362592305) (lf 918834384642424884) (lf 4362592305) (lf 4362592305)) (node (lf 1008928926440472734) (lf 1103478675661520916) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3547567) (lf 882806693443436586) (lf 3547567) (lf 3547567))) (node (node (lf 125355869642914) (lf 117656200593432) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564237449) (lf 8456585268) (lf 14564237449) (lf 14564237449)) (node (lf 66528037642341) (lf 134704134553680) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375473) (lf 8191327255104513048646) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9739988966106397196292) (lf 954857684640038923) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450033) (lf 126457528238156) (lf 1450033) (lf 1450033)) (node (lf 132506252353681) (lf 9150539935839179931724) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523817079) (lf 882806691430170636) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 1117004865827602443) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 8412553061706957799468) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 1035953265735155812) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293455) (lf 828753601236353050) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 105557411659800) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 102263037575220) (lf 15235342531) (lf 15235342531)) (node (lf 6778806307) (lf 1103475377529241626) (lf 6778806307) (lf 6778806307)) (node (lf 3375437) (lf 101166881767472) (lf 3375437) (lf 3375437))) (node (node (lf 1035923583015338118) (lf 1117024657037197336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921925) (lf 9150548930943806783542) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676941) (lf 1103492972668338246) (lf 15906676941) (lf 15906676941)) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 58827831877675) (lf 105564659515436) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495237412451287052) (lf 1035927978309894198) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929895) (lf 1103512763877933126) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1138699) (lf 1026915279751708683) (lf 1138699) (lf 1138699)) (node (lf 11216124835161333678096) (lf 117661971955796) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5704933395) (lf 8486529206778466173004) (lf 5704933395) (lf 5704933395)) (node (lf 8523800663) (lf 7305793435686459179020) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 1080980466318344203) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276715) (lf 7822284272944942678060) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426882133) (lf 125352782151780) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326229) (lf 7674737332057157451802) (lf 3326229) (lf 3326229))) (node (node (lf 6375858207) (lf 126450682724376) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150531) (lf 1026926274868150324) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789603) (lf 1103475378200330276) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 8781541988576371720240) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597573) (lf 123151744958475) (lf 1597573) (lf 1597573)) (node (lf 3020251173) (lf 15033172020) (lf 3020251173) (lf 3020251173)) (node (lf 1695823) (lf 954865382698156090) (lf 1695823) (lf 1695823)) (node (lf 1080995317645164718) (lf 828744803935240200) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11610988677) (lf 126452897726516) (lf 11610988677) (lf 11610988677)) (node (lf 3691421747) (lf 15033253984) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 9150548947436481200212) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307046488) (lf 8191102047635353419796) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1237015) (lf 125351439925259) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 954857686116761644) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711885015) (lf 1103473177297993736) (lf 16711885015) (lf 16711885015)) (node (lf 3227941) (lf 7969930278730879074340) (lf 3227941) (lf 3227941))) (node (node (lf 1843393) (lf 963875879145439256) (lf 1843393) (lf 1843393)) (node (lf 14295801989) (lf 1026937269984591924) (lf 14295801989) (lf 14295801989)) (node (lf 1099004218327990436) (lf 1103489671985922086) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3318163) (lf 909835988728627270) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 12214919222) (lf 4630585349) (lf 4630585349)) (node (lf 792728653582860428) (lf 131953610063926) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 918839884214009920) (lf 14966972619) (lf 14966972619)) (node (lf 132507124990160) (lf 5534689831825006821388) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1433739) (lf 100064618856502) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503480342) (lf 16107159664) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232775720983) (lf 1080980466318524500) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 7969741119849947774998) (lf 3195139) (lf 3195139))) (node (node (lf 963870386419851398) (lf 426008) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115691372719) (lf 8855473077860397006892) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701903) (lf 134702523580428) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309873) (lf 1071957877524906022) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 1026937269984591896) (lf 12013887651) (lf 12013887651)) (node (lf 15503909063) (lf 123153758814260) (lf 15503909063) (lf 15503909063)) (node (lf 131407143297191) (lf 1103490772168654896) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359083) (lf 7674737351848366751806) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1105927) (lf 15435874315) (lf 1105927) (lf 1105927)) (node (lf 11879702699) (lf 117660629778496) (lf 11879702699) (lf 11879702699)) (node (lf 14027448525) (lf 1026926276613275712) (lf 14027448525) (lf 14027448525)) (node (lf 2023651) (lf 7305586270103599759372) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 1008911876090232843) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 7527091331768779194412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 9150666042126304673878) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326217) (lf 8781541974282720559126) (lf 3326217) (lf 3326217))) (node (node (lf 1269907) (lf 837764092583575576) (lf 1269907) (lf 1269907)) (node (lf 106115624272048) (lf 1035927976698888244) (lf 106115624272048) (lf 106115624272048)) (node (lf 193520556818512) (lf 1103500665894404116) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162439) (lf 7969876238833885413418) (lf 3162439) (lf 3162439))) (node (node (lf 1368103) (lf 1117015860944044056) (lf 1368103) (lf 1368103)) (node (lf 118761216065672) (lf 8412553067204515938358) (lf 118761216065672) (lf 118761216065672)) (node (lf 1621361844068098148) (lf 1103489673596534846) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3359091) (lf 8191291228506517274698) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 155655) (lf 1105944) (lf 155655) (lf 155655)) (node (lf 102816082665643) (lf 125355869110316) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871749) (lf 1116992771602710582) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856897071) (lf 1103512764146368586) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 614411) (lf 1116987273641295883) (lf 614411) (lf 614411)) (node (lf 132504104607919) (lf 14227947604) (lf 132504104607919) (lf 132504104607919)) (node (lf 1745107) (lf 1035940071595622476) (lf 1745107) (lf 1745107)) (node (lf 7986667575) (lf 8781541968785162420236) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 1008923973335646294) (lf 14161207443) (lf 14161207443)) (node (lf 104466155454634) (lf 8486367059599694495788) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526426882073) (lf 1117019159479009382) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277079) (lf 7969786163542802956324) (lf 3277079) (lf 3277079))) (node (node (lf 1826975) (lf 864791188308672536) (lf 1826975) (lf 1826975)) (node (lf 11953868503918561476612) (lf 1116998268757737524) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1876069) (lf 1103489671851704356) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 891817192172601406) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597575) (lf 9329000472) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 16107044916) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 8265105217603160948794) (lf 7449747535) (lf 7449747535)) (node (lf 1974385) (lf 8191102041038283653128) (lf 1974385) (lf 1974385))) (node (node (lf 253969) (lf 136347495333899) (lf 253969) (lf 253969)) (node (lf 12282388643) (lf 126459138850916) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522401300) (lf 1008922871877861460) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1121531563521802424) (lf 101165002719252) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 47832447000599) (lf 126452897759334) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823350956063) (lf 8412679162496524402732) (lf 69823350956063) (lf 69823350956063)) (node (lf 16711950553) (lf 1103489669972656136) (lf 16711950553) (lf 16711950553)) (node (lf 3227943) (lf 8781415882289246978086) (lf 3227943) (lf 3227943))) (node (node (lf 2885984291) (lf 1080969471201902616) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 116556688949300) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 1103500667102363686) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473761) (lf 108864000032838) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630683653) (lf 12886007872) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693858444) (lf 112162668904506) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 8265096213702441074752) (lf 16040845519) (lf 16040845519)) (node (lf 132506990543024) (lf 6272559594774731063308) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1695879) (lf 1026922978682372154) (lf 1695879) (lf 1695879)) (node (lf 105015777091735) (lf 918828887084269612) (lf 105015777091735) (lf 105015777091735)) (node (lf 65427317907527) (lf 1080980467258097748) (lf 65427317907527) (lf 65427317907527)) (node (lf 3318163) (lf 7969759134248457289750) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346057) (lf 13690830872) (lf 48929945346057) (lf 48929945346057)) (node (lf 7084410014100092207262) (lf 1116987273641803820) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12913288357382309134366) (lf 1103496267310956556) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3522869) (lf 7969930279830390702118) (lf 3522869) (lf 3522869))) (node (node (lf 55528894275619) (lf 116556688949272) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564253893) (lf 125352782102580) (lf 14564253893) (lf 14564253893)) (node (lf 1071983720075411622) (lf 1103503966308384816) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506539) (lf 7674755370644922777670) (lf 3506539) (lf 3506539)))) (node (node (node (lf 581639) (lf 16644104312) (lf 581639) (lf 581639)) (node (lf 11745452199) (lf 12885770304) (lf 11745452199) (lf 11745452199)) (node (lf 15101206733) (lf 105561572851776) (lf 15101206733) (lf 15101206733)) (node (lf 1859763) (lf 828752500785184780) (lf 1859763) (lf 1859763))) (node (node (lf 1187977) (lf 1080969471201902603) (lf 1187977) (lf 1187977)) (node (lf 136902151184567) (lf 8855256905078282829868) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804653068487) (lf 8855473106447699329120) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260685) (lf 7969930271034297679894) (lf 3260685) (lf 3260685))) (node (node (lf 12550627475) (lf 1008900880973791256) (lf 12550627475) (lf 12550627475)) (node (lf 5033746499) (lf 918836583665713204) (lf 5033746499) (lf 5033746499)) (node (lf 15101321425) (lf 1103478675795738646) (lf 15101321425) (lf 15101321425)) (node (lf 3293511) (lf 8781541985277836836906) (lf 3293511) (lf 3293511))) (node (node (lf 10847144912192639614982) (lf 1080989262411497496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291179273090748661770) (lf 8412580088802280210486) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098570) (lf 134702925938750) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3252619) (lf 999913473465630800) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 100064618266648) (lf 286739) (lf 286739)) (node (lf 783720904639398026) (lf 136350985551916) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724033677) (lf 8412580091001303466042) (lf 114912724033677) (lf 114912724033677)) (node (lf 110620845065368920025317422) (lf 1103503968992739416) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1663115) (lf 100064618266676) (lf 1663115) (lf 1663115)) (node (lf 132504104607889) (lf 123159664394326) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134467) (lf 1080976068272013388) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 828744804740546580) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 1117010364392734806) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 864785694911365164) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526963769369) (lf 1117019159881777254) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522841) (lf 972878685588357156) (lf 3522841) (lf 3522841))) (node (node (lf 12819095703) (lf 864793387331960856) (lf 12819095703) (lf 12819095703)) (node (lf 13758931139) (lf 1008918473160097844) (lf 13758931139) (lf 13758931139)) (node (lf 1603338648727339044) (lf 1103500666968145956) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359063) (lf 104465953521726) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 9060728856) (lf 1335443) (lf 1335443)) (node (lf 130304007577771) (lf 105565330604086) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989319) (lf 1026922976736215098) (lf 6375989319) (lf 6375989319)) (node (lf 62129454063665) (lf 891813890416492552) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 647215) (lf 837769595309211702) (lf 647215) (lf 647215)) (node (lf 3557187621) (lf 15301853284) (lf 3557187621) (lf 3557187621)) (node (lf 119311307415701) (lf 8486529211176512684116) (lf 119311307415701) (lf 119311307415701)) (node (lf 1999084) (lf 936830093333495828) (lf 1999084) (lf 1999084))) (node (node (lf 84023517546408279848181766) (lf 136347495776267) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823216672815) (lf 9150548925446248644652) (lf 69823216672815) (lf 69823216672815)) (node (lf 14966939803) (lf 1103500665089097736) (lf 14966939803) (lf 14966939803)) (node (lf 3162411) (lf 855785095410728998) (lf 3162411) (lf 3162411))) (node (node (lf 3422904355) (lf 963882476215304216) (lf 3422904355) (lf 3422904355)) (node (lf 12027736546106338197510) (lf 1080981565829988404) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 56631493189671) (lf 134702523826218) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391845) (lf 999913478834339920) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074084997) (lf 14228185172) (lf 11074084997) (lf 11074084997)) (node (lf 4228259887) (lf 125356808634426) (lf 4228259887) (lf 4228259887)) (node (lf 62127843434573) (lf 9150539929242110165056) (lf 62127843434573) (lf 62127843434573)) (node (lf 811091) (lf 7231790286609372577804) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581133446) (lf 102261695397899) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642841255) (lf 1026915279751774252) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511405016791359471638) (lf 9150593984532266614870) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3482023) (lf 972878684648833046) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 15301640216) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 1116987274044571692) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162959) (lf 1103464382010146836) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277119) (lf 8781650069469870669862) (lf 3277119) (lf 3277119))) (node (node (lf 125905692565667) (lf 117654858416152) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564253833) (lf 126452293746740) (lf 14564253833) (lf 14564253833)) (node (lf 62129454243941) (lf 134703329247300) (lf 62129454243941) (lf 62129454243941)) (node (lf 3285391) (lf 7969930297422576746566) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1630343) (lf 94567328546860) (lf 1630343) (lf 1630343)) (node (lf 16040452263) (lf 116561923440716) (lf 16040452263) (lf 16040452263)) (node (lf 16175079633) (lf 8412670172889455689804) (lf 16175079633) (lf 16175079633)) (node (lf 2007269) (lf 7305676342096147333132) (lf 2007269) (lf 2007269))) (node (node (lf 1712273) (lf 105561572507659) (lf 1712273) (lf 1712273)) (node (lf 16644513974) (lf 7822257251347178405932) (lf 16644513974) (lf 16644513974)) (node (lf 9076798002144061571270) (lf 9150666047623862812768) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211535) (lf 972859989864153110) (lf 3211535) (lf 3211535))) (node (node (lf 1220749) (lf 94566456066072) (lf 1220749) (lf 1220749)) (node (lf 15235326147) (lf 1026922976333217844) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 1103496267982045206) (lf 6913040483) (lf 6913040483)) (node (lf 3244363) (lf 891813893100847152) (lf 3244363) (lf 3244363))) (node (node (lf 127005875298467) (lf 126452293746712) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198019) (lf 954863185017077814) (lf 13893198019) (lf 13893198019)) (node (lf 16175177957) (lf 1103503967650562116) (lf 16175177957) (lf 16175177957)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 117653515730951) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 12885426228) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 7822338323837052616762) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192058063) (lf 134706147213416) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 81000834017446539126980612) (lf 117657073008692) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8855301943827497320592) (lf 136353804124246) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1744981) (lf 8265105231896812109908) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 8191029990041315360788) (lf 2039929) (lf 2039929))) (node (node (lf 10182981044251920580612) (lf 123152416636939) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 532533) (lf 918828890439909420) (lf 532533) (lf 532533)) (node (lf 14564384981) (lf 1103458883646619656) (lf 14564384981) (lf 14564384981)) (node (lf 3277083) (lf 7453376408669798318116) (lf 3277083) (lf 3277083))) (node (node (lf 1843359) (lf 102261695397912) (lf 1843359) (lf 1843359)) (node (lf 14295867589) (lf 1117004865827602484) (lf 14295867589) (lf 14295867589)) (node (lf 125909316706469) (lf 1103475378334548006) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162463) (lf 972885284000301124) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1089541) (lf 11543085067) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 123157516910646) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 1035930175990972474) (lf 14027448519) (lf 14027448519)) (node (lf 132507192107217) (lf 1071957875511640072) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302673) (lf 1035927978913873974) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 15436071014) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098995421161226388) (lf 1035944469642133588) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1720444884563509310) (lf 7674584207470803320854) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 118209782210711) (lf 136348502573176) (lf 118209782210711) (lf 118209782210711)) (node (lf 96114251522628260181950494) (lf 1008900882987483180) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14094516378) (lf 1103466580496564236) (lf 14094516378) (lf 14094516378)) (node (lf 3309867) (lf 936849888703545382) (lf 3309867) (lf 3309867))) (node (node (lf 15235063971) (lf 112157300195352) (lf 15235063971) (lf 15235063971)) (node (lf 14430036163) (lf 1035951066443415604) (lf 14430036163) (lf 14430036163)) (node (lf 131407143526567) (lf 134701583761450) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408231) (lf 118759604682840) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221601413) (lf 14362001419) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 136351925076026) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502292496) (lf 9150548936441364922432) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023669) (lf 7969660049559096819724) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 102263642112058) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322647) (lf 1116987273641361452) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653084887) (lf 9150611998930776129622) (lf 135804653084887) (lf 135804653084887)) (node (lf 3211529) (lf 7674728322658879438870) (lf 3211529) (lf 3211529))) (node (node (lf 10671579283) (lf 16643981336) (lf 10671579283) (lf 10671579283)) (node (lf 106115691389105) (lf 954863182198259764) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 134702523645972) (lf 1843297) (lf 1843297)) (node (lf 3178821) (lf 891813892698193962) (lf 3178821) (lf 3178821))) (node (node (lf 1026915284114751620) (lf 1026943867054456856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564335753) (lf 1117024657037197364) (lf 14564335753) (lf 14564335753)) (node (lf 13282196226605860044900) (lf 134704671424600) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408241) (lf 8781623065464292442182) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1188959098322862084) (lf 963864884028997643) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 62126769446957) (lf 13691076684) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609906966672) (lf 954875279644983372) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121147495) (lf 891813890684928012) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 963886877550231636) (lf 1812111379) (lf 1812111379)) (node (lf 4228341803) (lf 837764095804915756) (lf 4228341803) (lf 4228341803)) (node (lf 9076798002144061472918) (lf 8855473108646722584676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326223) (lf 7969759136447480545306) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 116553870114840) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 918839882200645684) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 1103478676064174106) (lf 7181492323) (lf 7181492323)) (node (lf 3457357) (lf 1071957878195994672) (lf 3457357) (lf 3457357))) (node (node (lf 1035927981061849222) (lf 136347898544152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921869) (lf 8412724203990356328502) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676909) (lf 1103496271203270726) (lf 15906676909) (lf 15906676909)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 90067113590792198824411146) (lf 116559775957036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 1116992771199942710) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574827) (lf 1103496271471706186) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 106507) (lf 94565113888779) (lf 106507) (lf 106507)) (node (lf 11216124835161333661712) (lf 123159530176596) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5839151171) (lf 1026932872340865100) (lf 5839151171) (lf 5839151171)) (node (lf 8523800631) (lf 7453376395475658784780) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 1117009264881107028) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276699) (lf 7896071249239915102252) (lf 105015911276699) (lf 105015911276699)) (node (lf 48934106603545) (lf 1080989263351119972) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162391) (lf 7969930273233320935450) (lf 3162391) (lf 3162391))) (node (node (lf 1302683) (lf 131948911951896) (lf 1302683) (lf 1302683)) (node (lf 55531042021443) (lf 1035933474257109044) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 1103478676735262756) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 7969903263730184568880) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1138823) (lf 123154631229464) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 15301640244) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 8855392020763685584954) (lf 5436465227) (lf 5436465227)) (node (lf 131957436039342) (lf 7969669054559328321544) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 13758472325) (lf 9060565044) (lf 13758472325) (lf 13758472325)) (node (lf 3557187619) (lf 131956428636256) (lf 3557187619) (lf 3557187619)) (node (lf 1531272257522516036) (lf 963886876946251860) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905775325369) (lf 7969759133148945661972) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 30238247673875) (lf 1080989262411497483) (lf 30238247673875) (lf 30238247673875)) (node (lf 35738356244511) (lf 8855392013067104190508) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272277) (lf 1103478674856214536) (lf 15101272277) (lf 15101272277)) (node (lf 3309861) (lf 936838889426518052) (lf 3309861) (lf 3309861))) (node (node (lf 123158188507280) (lf 1008911876090232856) (lf 123158188507280) (lf 123158188507280)) (node (lf 15369543813) (lf 116555346772020) (lf 15369543813) (lf 15369543813)) (node (lf 9003074083391570215076) (lf 1103490771497566246) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375457) (lf 936857586492899398) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409392645) (lf 12214255627) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693907620) (lf 136351656640566) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 8855355995265201438784) (lf 16040714443) (lf 16040714443)) (node (lf 132507124990128) (lf 5682263784414951669772) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695883) (lf 918836587893719098) (lf 1695883) (lf 1695883)) (node (lf 101717107957927) (lf 819749693805723692) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 1117009263874359380) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 8191102048734865047574) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551422750854) (lf 12214255640) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115691372703) (lf 9150620983040286703660) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825498701855) (lf 1103489670241091596) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326257) (lf 7969849215037097885734) (lf 3326257) (lf 3326257))) (node (node (lf 15235113123) (lf 1035944469373550616) (lf 15235113123) (lf 15235113123)) (node (lf 127008023044291) (lf 1035953265466703924) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 1103492971191943216) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391851) (lf 7969930293024530235454) (lf 3391851) (lf 3391851)))) (node (node (node (lf 73735) (lf 16107044871) (lf 73735) (lf 73735)) (node (lf 11879702695) (lf 123158187999296) (lf 11879702695) (lf 11879702695)) (node (lf 15101206735) (lf 1035933474525855808) (lf 15101206735) (lf 15101206735)) (node (lf 2023635) (lf 7674521151578461880332) (lf 2023635) (lf 2023635))) (node (node (lf 1187981) (lf 1026926274868150283) (lf 1187981) (lf 1187981)) (node (lf 9076626847213796245654) (lf 7822239236948668891180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631495) (lf 1026943867457142880) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178765) (lf 7674755344256643710998) (lf 3178765) (lf 3178765))) (node (node (lf 1532059) (lf 864785690750451736) (lf 1532059) (lf 1532059)) (node (lf 1597507) (lf 1116992771199516724) (lf 1597507) (lf 1597507)) (node (lf 193520556769360) (lf 134700107366420) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211591) (lf 7453376411968333201450) (lf 3211591) (lf 3211591))) (node (node (lf 56628540203047) (lf 123153758814232) (lf 56628540203047) (lf 56628540203047)) (node (lf 118761216049288) (lf 9150422830154240180278) (lf 118761216049288) (lf 118761216049288)) (node (lf 61030076801067) (lf 1103490773108179006) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391859) (lf 8191327257303536304202) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155659) (lf 94560952975371) (lf 155659) (lf 155659)) (node (lf 102815948431523) (lf 126455380754476) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 7527136375461634375738) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574799) (lf 1103500669920936016) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1155211) (lf 1116987274916986924) (lf 1155211) (lf 1155211)) (node (lf 106114751766673) (lf 131955623329876) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 8855473095452583051340) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 7969903243938975268876) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 1035945571099918422) (lf 12013756563) (lf 12013756563)) (node (lf 104466155454618) (lf 864785693569187884) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526963769429) (lf 126452293779558) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293463) (lf 855785095276511268) (lf 3293463) (lf 3293463))) (node (node (lf 10671579287) (lf 1008906378532012056) (lf 10671579287) (lf 10671579287)) (node (lf 11953940561512599404548) (lf 105561572507700) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57731139264549) (lf 1103490771363348516) (lf 57731139264549) (lf 57731139264549)) (node (lf 3473749) (lf 936853188446388286) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1204363) (lf 131948911722507) (lf 1204363) (lf 1204363)) (node (lf 3020201997) (lf 16643981364) (lf 3020201997) (lf 3020201997)) (node (lf 5302214727) (lf 8412679170193105797178) (lf 5302214727) (lf 5302214727)) (node (lf 62129856913489) (lf 7969759126551875895304) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 647185) (lf 136348770959412) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 15301689444) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 8855446078252865290324) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531563521802424) (lf 7969849205141493235732) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84022336846697872777953286) (lf 126452897923174) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576148527) (lf 8486466138791496826924) (lf 34638576148527) (lf 34638576148527)) (node (lf 1117015867454570708) (lf 1103490769484300296) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260711) (lf 828759099599880230) (lf 3260711) (lf 3260711))) (node (node (lf 2886000675) (lf 1116998268757737496) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 1008923970718318644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616103) (lf 134701315325990) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490145) (lf 1071965575314260038) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630814725) (lf 12885426187) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 116560715481146) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 8412670166292385923136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974947) (lf 6493920523659648335884) (lf 974947) (lf 974947))) (node (node (lf 1433759) (lf 1026922976333217803) (lf 1433759) (lf 1433759)) (node (lf 101717107859607) (lf 954857684640104492) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 1117009264277127252) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326211) (lf 7305703369191469744150) (lf 3326211) (lf 3326211))) (node (node (lf 48929945329673) (lf 14227767320) (lf 48929945329673) (lf 48929945329673)) (node (lf 864796144299327662) (lf 94566456573996) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101321431) (lf 1103500665357533196) (lf 15101321431) (lf 15101321431)) (node (lf 3359031) (lf 8191291208715307974694) (lf 3359031) (lf 3359031))) (node (node (lf 55528894341157) (lf 1008923970718318616) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277897) (lf 126450951569460) (lf 13356277897) (lf 13356277897)) (node (lf 1108012517094375590) (lf 134701986414640) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3162479) (lf 7969903275824812474438) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1122439) (lf 16643981323) (lf 1122439) (lf 1122439)) (node (lf 12819226795) (lf 131954281152576) (lf 12819226795) (lf 12819226795)) (node (lf 16174948557) (lf 1116998269160849472) (lf 16174948557) (lf 16174948557)) (node (lf 1728691) (lf 7969732107153134878732) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 1116998269764829248) (lf 11879456905) (lf 11879456905)) (node (lf 12886417590) (lf 9150404810258172526636) (lf 12886417590) (lf 12886417590)) (node (lf 122609976533143) (lf 1035951068054077536) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293453) (lf 936831192845123606) (lf 3293453) (lf 3293453))) (node (node (lf 1269909) (lf 1026915279751708696) (lf 1269909) (lf 1269909)) (node (lf 13356277955) (lf 954865381221548084) (lf 13356277955) (lf 13356277955)) (node (lf 15101272273) (lf 134702523662358) (lf 15101272273) (lf 15101272273)) (node (lf 3342663) (lf 7969903260431649685546) (lf 3342663) (lf 3342663))) (node (node (lf 10847144912193109417990) (lf 1117018059967332376) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12175328513094792527882) (lf 8486367065097252634678) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1630363545429098538) (lf 1103512763341062206) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375481) (lf 1071978764487688286) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 102263641554968) (lf 548883) (lf 548883)) (node (lf 837765199746654346) (lf 11543756844) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130306155323533) (lf 864793390150582330) (lf 130306155323533) (lf 130306155323533)) (node (lf 110621361578709332567638062) (lf 134704670769240) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1155085) (lf 102263909990452) (lf 1155085) (lf 1155085)) (node (lf 864788446912544912) (lf 125358687682646) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134419) (lf 112158642618444) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 7305586274501646270484) (lf 16577781943) (lf 16577781943))) (node (node (lf 29138736029715) (lf 117656804900950) (lf 29138736029715) (lf 29138736029715)) (node (lf 532539) (lf 918828889097732140) (lf 532539) (lf 532539)) (node (lf 12691792317210438565912) (lf 1117024657037197418) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3162395) (lf 999900283352629284) (lf 3162395) (lf 3162395))) (node (node (lf 14966579351) (lf 954865381221548056) (lf 14966579351) (lf 14966579351)) (node (lf 14295802051) (lf 1026932871938015284) (lf 14295802051) (lf 14295802051)) (node (lf 1603336999258325028) (lf 1103503965503078436) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490135) (lf 1071961177267748926) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597587) (lf 8455913483) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 112162400469046) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 8855464078357723643962) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792662138960) (lf 972878683709308936) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 81605370723245044590002182) (lf 864791193073483830) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557072917) (lf 15435907174) (lf 3557072917) (lf 3557072917)) (node (lf 1098997070630109380) (lf 1026937270387376212) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69826438225983) (lf 8191327227616722354196) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517546408279781031942) (lf 136348770959466) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823216672799) (lf 8412724198492798189612) (lf 69823216672799) (lf 69823216672799)) (node (lf 14899888330) (lf 134699302060040) (lf 14899888330) (lf 14899888330)) (node (lf 3195179) (lf 882806693175001126) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 1008918473160097816) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504384708614) (lf 1117010363385823284) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61029808136231) (lf 1103489672254357546) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424613) (lf 114361558171728) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221568645) (lf 14228217940) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 126456320278586) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 954868682575216704) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 7305577262904345001996) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 1080966174210916410) (lf 1187857) (lf 1187857)) (node (lf 105015642841239) (lf 1035922479140732972) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748167) (lf 1008923972731666518) (lf 119311441748167) (lf 119311441748167)) (node (lf 3514795) (lf 999900282413105174) (lf 3514795) (lf 3514795))) (node (node (lf 10404224882845061103626) (lf 15435874328) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 860289795624386718) (lf 837769590141796404) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967038159) (lf 1103472078591655956) (lf 14967038159) (lf 14967038159)) (node (lf 3309887) (lf 7305703380186586021930) (lf 3309887) (lf 3309887))) (node (node (lf 125905692565637) (lf 1080981565829988376) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564335813) (lf 131948912394292) (lf 14564335813) (lf 14564335813)) (node (lf 66527500755045) (lf 134703463465030) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309935) (lf 8191291226307494019142) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1122313) (lf 837764098019508268) (lf 1122313) (lf 1122313)) (node (lf 16040583343) (lf 117661435084876) (lf 16040583343) (lf 16040583343)) (node (lf 15101206673) (lf 954875278302806092) (lf 15101206673) (lf 15101206673)) (node (lf 2007253) (lf 7969759128750899150860) (lf 2007253) (lf 2007253))) (node (node (lf 14027202705) (lf 954875276826345479) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261814) (lf 7896044227642150830124) (lf 136352328261814) (lf 136352328261814)) (node (lf 8191327264458147414166) (lf 1080987064327864416) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244303) (lf 8781623039076013375510) (lf 3244303) (lf 3244303))) (node (node (lf 10335977612) (lf 100059182432280) (lf 10335977612) (lf 10335977612)) (node (lf 13624729795) (lf 1035930175722176564) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 1103500666028621846) (lf 7181475939) (lf 7181475939)) (node (lf 3260747) (lf 936849889374634032) (lf 3260747) (lf 3260747))) (node (node (lf 127005875364007) (lf 136347495776280) (lf 127005875364007) (lf 127005875364007)) (node (lf 927853687049044106) (lf 8265105215404137693238) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177933) (lf 134703328591940) (lf 16175177933) (lf 16175177933)) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 117656804573208) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 13690830900) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027697804) (lf 8412634134196832010298) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507192058031) (lf 5460866824533992112136) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11611021453) (lf 123154362794036) (lf 11611021453) (lf 11611021453)) (node (lf 1080969475564880016) (lf 14362329174) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 48933972369477) (lf 8412679184486756958292) (lf 48933972369477) (lf 48933972369477)) (node (lf 1693419988264484952) (lf 7969732111551181389844) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14295408787) (lf 1117015861950873696) (lf 14295408787) (lf 14295408787)) (node (lf 532525) (lf 7896161321232462676012) (lf 532525) (lf 532525)) (node (lf 136903762043093) (lf 1103463281693196296) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293467) (lf 7674737337554715590692) (lf 3293467) (lf 3293467))) (node (node (lf 15101075615) (lf 1080966172666970136) (lf 15101075615) (lf 15101075615)) (node (lf 15369609413) (lf 112158642372660) (lf 15369609413) (lf 15369609413)) (node (lf 130307497435301) (lf 1103478676869480486) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211615) (lf 999906881764573252) (lf 3211615) (lf 3211615)))) (node (node (node (lf 872488965) (lf 1105972) (lf 872488965) (lf 872488965)) (node (lf 130304007577765) (lf 125356540198966) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 1035930177333149754) (lf 14966989007) (lf 14966989007)) (node (lf 132507192107185) (lf 8191246156226359771144) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1433745) (lf 1080963973643681803) (lf 1433745) (lf 1433745)) (node (lf 11437260579116744491030) (lf 16107044970) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1098997070629994644) (lf 8855473099850629562452) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1720444884026638398) (lf 7969732112650693017622) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 819742003734659206) (lf 136347898544139) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691405495) (lf 9150611975841031946284) (lf 106115691405495) (lf 106115691405495)) (node (lf 122059885199514) (lf 1103472078054785036) (lf 122059885199514) (lf 122059885199514)) (node (lf 3178801) (lf 972878685722574886) (lf 3178801) (lf 3178801))) (node (node (lf 11476983971) (lf 1117004865827602456) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 123152416636980) (lf 15503777987) (lf 15503777987)) (node (lf 127008828350631) (lf 134702523875376) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457383) (lf 1071975470918910040) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074183301) (lf 15033491552) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 12483280954) (lf 4228243495) (lf 4228243495)) (node (lf 12396716465226540220432) (lf 8486529200181396406336) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007267) (lf 8191020978444014092300) (lf 2007267) (lf 2007267))) (node (node (lf 3288473609) (lf 102263037575179) (lf 3288473609) (lf 3288473609)) (node (lf 135801968320663) (lf 94566456131628) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881943) (lf 1035945570495938646) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227913) (lf 7453376400973216923670) (lf 3227913) (lf 3227913))) (node (node (lf 12550660251) (lf 1032216) (lf 12550660251) (lf 12550660251)) (node (lf 12953575609) (lf 963870381587218484) (lf 12953575609) (lf 12953575609)) (node (lf 53332690018385) (lf 1103486372243030036) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195205) (lf 972878685991010346) (lf 3195205) (lf 3195205))) (node (node (lf 125355399856260) (lf 1035951066443415576) (lf 125355399856260) (lf 125355399856260)) (node (lf 118761216065732) (lf 131949851967540) (lf 118761216065732) (lf 118761216065732)) (node (lf 1621357445551800420) (lf 134705074077790) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3441009) (lf 999907975907491910) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1188963496369373188) (lf 1008900883591462956) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 62125695672337) (lf 131955086458956) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728595) (lf 8265105227498765598796) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 972878683977744396) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 1008922871206674439) (lf 1812127763) (lf 1812127763)) (node (lf 3959775259) (lf 8855274919476792344620) (lf 3959775259) (lf 3959775259)) (node (lf 9076798001593970114710) (lf 1035953267077333092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178773) (lf 7969786158045244817434) (lf 3178773) (lf 3178773))) (node (node (lf 6375596059) (lf 117653515960344) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 954868679756480564) (lf 15235375299) (lf 15235375299)) (node (lf 7181459523) (lf 134702523695130) (lf 7181459523) (lf 7181459523)) (node (lf 3490125) (lf 7969849220534656024624) (lf 3490125) (lf 3490125))) (node (node (lf 1035927981531652230) (lf 11543150636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 42336231399437) (lf 8486511180285328752694) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 1103500669249847366) (lf 15906480301) (lf 15906480301)) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3473791) (lf 286725) (lf 286725)) (node (lf 90068884478223274941366282) (lf 117659287601196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323595) (lf 100064014712886) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856929871) (lf 1103500669518282826) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 221195) (lf 1080958476085461003) (lf 221195) (lf 221195)) (node (lf 106114751783085) (lf 125358553464916) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151123) (lf 8855464088253328293964) (lf 5839151123) (lf 5839151123)) (node (lf 7986798679) (lf 7674737324360576057356) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 116557293273172) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 8265006130714777223212) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769431) (lf 1117018060370149476) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211543) (lf 828753601907441700) (lf 3211543) (lf 3211543))) (node (node (lf 1302679) (lf 136347495333912) (lf 1302679) (lf 1302679)) (node (lf 55531042086981) (lf 105560230330420) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 134702523777060) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 7969930285327948841008) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1204359) (lf 126452897726488) (lf 1204359) (lf 1204359)) (node (lf 3020251149) (lf 15435874356) (lf 3020251149) (lf 3020251149)) (node (lf 5436465223) (lf 9150539925943575281722) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317645164718) (lf 8191029983444245594120) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 13758734477) (lf 131948911951883) (lf 13758734477) (lf 13758734477)) (node (lf 3959873587) (lf 136354475212896) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522515988) (lf 8412724220483030745172) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905708437720) (lf 7969786154746709934100) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 30238650343447) (lf 1117018060974129252) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823350956091) (lf 9150539918246993887276) (lf 69823350956091) (lf 69823350956091)) (node (lf 136904298930389) (lf 134702523547656) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162407) (lf 828755801064947750) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 1026926274868150296) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1080980466318344244) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820014244) (lf 1103492970520854566) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408225) (lf 972886383511928902) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483134469) (lf 12483354682) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907596) (lf 12214845494) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 918839885556187200) (lf 14966972615) (lf 14966972615)) (node (lf 1085498367919390896) (lf 6051198665889813790732) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1302663) (lf 963872583899070522) (lf 1302663) (lf 1302663)) (node (lf 101717107957911) (lf 837764092583641132) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641470535) (lf 116556689129556) (lf 52232641470535) (lf 52232641470535)) (node (lf 3252619) (lf 7305676347593705472022) (lf 3252619) (lf 3252619))) (node (node (lf 13745439023113) (lf 12482723864) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911309487) (lf 1035922480751755308) (lf 105015911309487) (lf 105015911309487)) (node (lf 12913153249393488019486) (lf 1103490769752735756) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3391797) (lf 7674737338654227218470) (lf 3391797) (lf 3391797))) (node (node (lf 8338730055520019054755) (lf 116555346771992) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 1080989262411497524) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720846534) (lf 1103496269726875696) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3441003) (lf 7453376426261984362564) (lf 3441003) (lf 3441003)))) (node (node (node (lf 188423) (lf 16107233392) (lf 188423) (lf 188423)) (node (lf 12819243183) (lf 125357211287616) (lf 12819243183) (lf 12819243183)) (node (lf 16174948559) (lf 8855473088855513284672) (lf 16174948559) (lf 16174948559)) (node (lf 2023603) (lf 7969669056758351577100) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 1026926277485690944) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 8264961094718503436332) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631447) (lf 8855464099248444571744) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195149) (lf 7969903249436533407766) (lf 3195149) (lf 3195149))) (node (node (lf 102815008776339) (lf 954857684640038936) (lf 102815008776339) (lf 102815008776339)) (node (lf 4765294659) (lf 100064014286900) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 1103512760522489876) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227975) (lf 7674737340853250474026) (lf 3227975) (lf 3227975))) (node (node (lf 10846928735012479320070) (lf 1035953265466703896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 7822284278442500816950) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 1103500668712976446) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424627) (lf 8781623067663315697738) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286731) (lf 9060122648) (lf 286731) (lf 286731)) (node (lf 102816082649251) (lf 11543593004) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886871693) (lf 7822284280641524072506) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324327) (lf 134704133898320) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1269899) (lf 94567060717612) (lf 1269899) (lf 1269899)) (node (lf 132504104607917) (lf 136353669906516) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916691) (lf 9150621000632472748108) (lf 14295916691) (lf 14295916691)) (node (lf 16712130775) (lf 7969930265536739541004) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 117654858416139) (lf 14161240211) (lf 14161240211)) (node (lf 104466155389082) (lf 8855301941074556616748) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332287332377) (lf 9150666050922397696102) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326231) (lf 891813892295540772) (lf 3326231) (lf 3326231))) (node (node (lf 12819095707) (lf 1080963973643681816) (lf 12819095707) (lf 12819095707)) (node (lf 11953940565910645915652) (lf 954875276826345524) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 57731139018789) (lf 1103492970386636836) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490133) (lf 972881985465417790) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335435) (lf 131950724382744) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 1032244) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 8412724206189379584058) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913457) (lf 7969786148149640167432) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 253963) (lf 9060728884) (lf 253963) (lf 253963)) (node (lf 12550824099) (lf 131956697071716) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530389) (lf 9150593983432754987092) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905573990584) (lf 8191246162823429537812) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 84023517438318590189256710) (lf 131948912394251) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823216705591) (lf 963864885371519020) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967005387) (lf 1103492968507588616) (lf 14967005387) (lf 14967005387)) (node (lf 3309863) (lf 7305703377987562766374) (lf 3309863) (lf 3309863))) (node (node (lf 3422871587) (lf 105561572507672) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 1026938369496236084) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1103512761730449446) (lf 57731273252903) (lf 57731273252903)) (node (lf 3514795) (lf 972888582535184458) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 13690830855) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 117660227125306) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 954868681233039424) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 828743704692031500) (lf 974931) (lf 974931))) (node (node (lf 1695903) (lf 1035930177937129530) (lf 1695903) (lf 1695903)) (node (lf 135802102669479) (lf 963864884029063212) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 8412724221582542372950) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3350935) (lf 7674638250666331865110) (lf 3350935) (lf 3350935))) (node (node (lf 1261056275853262868) (lf 14362001432) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 864796144299327646) (lf 9150666019036560490540) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101321423) (lf 134699570495500) (lf 15101321423) (lf 15101321423)) (node (lf 3424567) (lf 8191327237512327004198) (lf 3424567) (lf 3424567))) (node (node (lf 55528894275589) (lf 1026938369496236056) (lf 55528894275589) (lf 55528894275589)) (node (lf 14564335815) (lf 1080990361923141684) (lf 14564335815) (lf 14564335815)) (node (lf 1108016365720617126) (lf 1103512762401538096) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3244399) (lf 8191264204709729747014) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1237127) (lf 1106046) (lf 1237127) (lf 1237127)) (node (lf 16040452267) (lf 136352327729216) (lf 16040452267) (lf 16040452267)) (node (lf 14027432081) (lf 7896161338824648720460) (lf 14027432081) (lf 14027432081)) (node (lf 1108019663920054450) (lf 828753600296828940) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14026940553) (lf 1116998268757737483) (lf 14026940553) (lf 14026940553)) (node (lf 136352328261814) (lf 819749698637578284) (lf 136352328261814) (lf 136352328261814)) (node (lf 135804653068439) (lf 1117015860944126048) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326221) (lf 8781587010278994346006) (lf 3326221) (lf 3326221))) (node (node (lf 1269901) (lf 1080958476085461016) (lf 1269901) (lf 1269901)) (node (lf 13624713411) (lf 963872580610506804) (lf 13624713411) (lf 13624713411)) (node (lf 123709958062288) (lf 1103489670912180246) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162443) (lf 7969930282029413957674) (lf 3162443) (lf 3162443))) (node (node (lf 88859811120685952352403462) (lf 126450951569432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893214411) (lf 9150449851752004452406) (lf 13893214411) (lf 13893214411)) (node (lf 1630363545428901930) (lf 1103490773510832196) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3408249)))) (node (node (node (node (lf 548899) (lf 105562176487448) (lf 548899) (lf 548899)) (node (lf 837764100167843978) (lf 12214255668) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886822541) (lf 9150449853951027707962) (lf 130305886822541) (lf 130305886822541)) (node (lf 110621361578709332299202606) (lf 1103512765085892696) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 9887652990688889487364) (lf 116557292929076) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1080969475564880044) (lf 126458199326806) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1728707) (lf 9150666036628746534988) (lf 1728707) (lf 1728707)) (node (lf 16577650871) (lf 7674521155976508391444) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801155093) (lf 1026943867054456839) (lf 46732801155093) (lf 46732801155093)) (node (lf 483381) (lf 8855355984270085161004) (lf 483381) (lf 483381)) (node (lf 12691900403601495457816) (lf 136347898544234) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3195163) (lf 101166076461092) (lf 3195163) (lf 3195163))) (node (node (lf 14966841503) (lf 1008908577555300376) (lf 14966841503) (lf 14966841503)) (node (lf 15369543875) (lf 112157300195380) (lf 15369543875) (lf 15369543875)) (node (lf 1603338648727093284) (lf 134701181108260) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3178841) (lf 891820490707484740) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597603) (lf 11543085063) (lf 1597603) (lf 1597603)) (node (lf 130303739125925) (lf 116560447045686) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 9150611983537613340730) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792662138928) (lf 999900281473581064) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1187979) (lf 963870384875814966) (lf 1187979) (lf 1187979)) (node (lf 1387137825643986964) (lf 131956831289446) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1098997070630109332) (lf 8855464092651374805076) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1720444884563640414) (lf 7969687076654419230742) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 100615985488019) (lf 8456585227) (lf 100615985488019) (lf 100615985488019)) (node (lf 96111964126363120197550110) (lf 1008900881645305900) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14899888282) (lf 1103512759717183496) (lf 14899888282) (lf 14899888282)) (node (lf 3244331) (lf 891813892429758502) (lf 3244331) (lf 3244331))) (node (node (lf 11476967587) (lf 1026932871938015256) (lf 11476967587) (lf 11476967587)) (node (lf 12027736550504854511622) (lf 117656200593460) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 108203214782563847118798886) (lf 1103490771766001706) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457381) (lf 1071971072872398928) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 14362001415) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 12483117114) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418129) (lf 8412679173491640680512) (lf 62127843418129) (lf 62127843418129)) (node (lf 679987) (lf 7453151215494289850380) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 1116994971229945914) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 94565113954348) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 1026938369899003990) (lf 119311441748119) (lf 119311441748119)) (node (lf 3383707) (lf 101165136936982) (lf 3383707) (lf 3383707))) (node (node (lf 1270031589404983306) (lf 868376) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1581121) (lf 864791188308672564) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 1103473178103300116) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 7969786166841337839658) (lf 3350935) (lf 3350935))) (node (node (lf 94569074278532) (lf 1117010363385823256) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027366537) (lf 136347495776308) (lf 14027366537) (lf 14027366537)) (node (lf 66528037642343) (lf 134703731900490) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342703) (lf 8781587036667273412678) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9739988966106397196292) (lf 864785690750451723) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8781505959783715651750) (lf 125358016593996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948497) (lf 8855392030659290234956) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 7969786150348663422988) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 954875276826345483) (lf 1204243) (lf 1204243)) (node (lf 16644571321) (lf 8264979109117012951084) (lf 16644571321) (lf 16644571321)) (node (lf 9076798002144061571222) (lf 1117015861346893920) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260687) (lf 999881587628425238) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 102258474123288) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 1080966172666970164) (lf 14161600707) (lf 14161600707)) (node (lf 6778806339) (lf 134700241584150) (lf 6778806339) (lf 6778806339)) (node (lf 3342667) (lf 972878686393663536) (lf 3342667) (lf 3342667))) (node (node (lf 819750800901554310) (lf 8456585240) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 8412679167994082541622) (lf 1679437) (lf 1679437)) (node (lf 16175177901) (lf 1103512763743715396) (lf 16175177901) (lf 16175177901)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 123151744958471) (lf 1204357) (lf 1204357)) (node (lf 3288703019) (lf 14227767348) (lf 3288703019) (lf 3288703019)) (node (lf 1062962225558880396) (lf 918836585679126586) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131957436235982) (lf 7969624018563054534664) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 13758505101) (lf 123154631229492) (lf 13758505101) (lf 13758505101)) (node (lf 1080969475564863632) (lf 125359358771296) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 48933972369429) (lf 963886875604074580) (lf 48933972369429) (lf 48933972369429)) (node (lf 206716307161192) (lf 828753600833699860) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14295408773) (lf 1117015860944044043) (lf 14295408773) (lf 14295408773)) (node (lf 434221) (lf 8265096202707324796972) (lf 434221) (lf 434221)) (node (lf 15101272279) (lf 1103464381204840456) (lf 15101272279) (lf 15101272279)) (node (lf 3326235) (lf 7969885242734605287460) (lf 3326235) (lf 3326235))) (node (node (lf 1581201) (lf 1116994970222805016) (lf 1581201) (lf 1581201)) (node (lf 13758931077) (lf 963886874261880884) (lf 13758931077) (lf 13758931077)) (node (lf 1099008066820260036) (lf 134702523793446) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3277151) (lf 107764488405060) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409359877) (lf 425995) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577741) (lf 126456051843126) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 1116994970223198266) (lf 16040730831) (lf 16040730831)) (node (lf 132507191877809) (lf 7969930263337716285448) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695889) (lf 1116992772206690358) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578646) (lf 1032298) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1761367) (lf 9150621005030519259220) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 828753600967917590) (lf 3162371) (lf 3162371))) (node (node (lf 963857191810515078) (lf 136348771008632) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115691405487) (lf 1026915281496997932) (lf 106115691405487) (lf 106115691405487)) (node (lf 1826911) (lf 1103475376589717516) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 999900283486847014) (lf 3211569) (lf 3211569))) (node (node (lf 12013854883) (lf 963886874261880856) (lf 12013854883) (lf 12013854883)) (node (lf 14430101703) (lf 1080987063388209204) (lf 14430101703) (lf 14430101703)) (node (lf 135805726941383) (lf 1103486374122078256) (lf 135805726941383) (lf 135805726941383)) (node (lf 3309929) (lf 130854232637544) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221666949) (lf 15033171979) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 112163071557696) (lf 7449468967) (lf 7449468967)) (node (lf 12396716473473078771728) (lf 1026926275271098432) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007251) (lf 666609717644263436) (lf 2007251) (lf 2007251))) (node (node (lf 5435957257) (lf 954868679756480523) (lf 5435957257) (lf 5435957257)) (node (lf 7010591510958326464662) (lf 6863008545114027376684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 1117010363385987158) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260681) (lf 7674737329858134196246) (lf 3260681) (lf 3260681))) (node (node (lf 1302683) (lf 94561490010136) (lf 1302683) (lf 1302683)) (node (lf 12953575601) (lf 1008906378532012084) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457315920) (lf 1103489670777962516) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227973) (lf 101166479114282) (lf 3227973) (lf 3227973))) (node (node (lf 1026915284114751620) (lf 123152416636952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114362498449544) (lf 136347898544180) (lf 114362498449544) (lf 114362498449544)) (node (lf 1621361843598311524) (lf 16443179112) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3457393) (lf 8781650087062056714310) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1188963496839159814) (lf 1008900880973791243) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11215908654132681342992) (lf 136353133035596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839167571) (lf 9150548943038434689100) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 101164465848332) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 1008922873824018516) (lf 10134659219) (lf 10134659219)) (node (lf 34638576115755) (lf 837764097147093036) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 1080989262411546724) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 972878684917268506) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 123151745187864) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 963875879145439284) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 1103492969715548186) (lf 15504023779) (lf 15504023779)) (node (lf 3178833) (lf 7453376415266868084784) (lf 3178833) (lf 3178833))) (node (node (lf 8486322024707295297670) (lf 100067101294636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 1008906380545622070) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994217999302828) (lf 1103503967784779846) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p35187 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ad455d514788e6192a8a2ca0314020c9c50a514386ae06928a0c7630db144fe032808b0d96446289ec7170ec9408e03290228f771f943dd513b86d6443a84ad095016944e612b906aa26f1d943b8c7fb0ee144d6048826301a51bc603280b50de21fe436c807b000e0782899c29101a5152e35a854aa12f02d484b812ea2630b641aa512f956e2af43078ac2a25b2ad455b8605157544ae038826501a543f613990fca253156c22f5127857641f2892c2bb216d11be23780d2a24702fc14e51218b16076a88fc03d0135447636e8736a237037421686c6a0470a0c811906aa2331094032836b0765445e06e84330b5e1b1a88ac0b50de21fe43bf845c80f3019400480788df71bec05a51138fd61b12888c6b50675443e2f383eca21b0ae40fb510b8dba1e0a363c0650d8d442626684330d960eda883c6f101691ff605a86f10ff21b6403d41e183c207a23f2c7fd0fca1962882c327146101fe032807e80ef01940208076a2070c0419b51018dba1d02832d06500fd43fe0328078a1fb170c31450a380ca010c03c433982ee02ec06686b50c2e0ce43158357053941f603290a30f461cbc0f38013000e41f2851c0650dc21c348515095a12a07b287dc6b506711d4e3e98752a1f3426438c5087803202d484386c28e771e8c39d50f780de065426e813e8ebf1fac3af50f5836e091a3b6c7570ed943ce3d1871c8e4f1c9c05a50f180b208d4877c1b703ad1bce37980b4a1db0c04844c0b521120552875c36105ed43a61348642933b267418b8984a11f06d48474c35862e30d285fc05d217d439e34d82f2a1cb019406b809700f2438e36e86e8a1c303f409642058602081286fc2f705c51f7e03887dea1bb099c1a850db8112081260ac31706363052635c31518d54366036805120b9435e3c287570ddd1bb639d87a30dd9266e18b899aa1ab09940fb50d38176031c84f46d58daa1e3a3efc2650fbd43468148560a19f148c17950cd8cf21a7a865d0990e6d43262b090290d411fc63f987f08df31be405a47958f2a1ebc40447898ffa1e2252bca57218f0c5c51450c58d06150435d50c3831e0d523ffc8010ffe415237fc6ff0ff61b6a860c43f01a542fe0da81d6a0db01bc0c9906c8e671fe439950bd862e2b7285dc1ad0b6a07ba85cc7eb0e551b763f586dca16f019c05a9097026942d6079856d034942ce39a873f05011b9e3fd86e6a0cf419c14050738b26196483987b0a14f022403481ad214e081c858c729215f1fec39a5095a12a1caa849c069214d1c9e37887f90dc91b3e5a3860516851b2e3b680b50d9e1bea360c7270e5e1b0436586d90ed6424a3b3c6f501691b1e05a86f10dea1b0436386d90ece424e849807aa15b02d41d986f521571fac3b350a98e5e1e8c3b550a7835a07a2852c36b099a0ee2851c077000a04b2850c09704fe1b9c39fc7fb0e7d427e0288080a13b024c84dc43901a542663f58708a12f1c2484ac7eb0de91d0e3658742a12700241d947058ff21c12848c07720cb02d483286d8a11f09c403882c903ed1c6e3e9871aa0f341e4393508d82f204b2845c7f90e4d1c5e3fd87168ec71fe43b150898e2e421e3fd86f2a10b0d7c1a8508381760a52840c0e3010141fe07f813c8e171c2c3e9872ca0fb04b403b907b8e0a41e63fc86d8a0ef1fec37f507587a213ca839c8010fc541c6365872ea0df200c3e2c7fd0f8941b6165813c83c31cbc05a86cb0df107660ec802103c141ae0d681e6a0d309fc833c0b50e7a41963fc86f08fbf06d40fb46d38da61f7a831c6790d7241867fd869ca0bf008c01b81d6a0bb03ac0404fff889e10621a7c6791ffd0d361a780cd0699416e33a839b096941660df81c10cdd1a9e33885290d4d415e3c786a10dab1b543fb46d78dae1ffa82ac6790d751d1e3fe87468daf1b5c3f686a0a0a71a4433882eb0d5541268248560a0a319e4350504f837600e2826c56108fe1ea43c584a6a0971a1435d474d90021d32824c7890ffa1e9a823c31b15a541162278642857f04ac15f50438d1e19c429186a68fcf1f9c32c478b8fe61e2a388c6d50e21410607882948e9f19c435346d18da21d3c15f503f8f0e1e4e4008792a07b0c3418782af04251d263f98748a0770a4c14580d2a07300cc01a8588a06f07141378212a06b1a2c284812b09a140ce32e86b2a06309b4108502f84d6084a816c38b00321d6c3fc86bea057157c814c7f10fe61ea2813c47f0949325e1868311012206dc1368212991f13b42728110991301b407680809907320c64485d30bb2323a644cc970baa3232641cc89190e175c64150258502408e39387f90e79000600480050002109c26283b1025e40863b4901f8fa61c2a80ec0c5019600e20ddc1b9037619ba80dc6430c9609a4757c44b01a53a6e75a8e9b098a3aba356c68d0d594066075901780da02023cdc7f90f351abe29586aea02b19c4357501386c20a7227dc45b0ec61fe43bf44f589f6199427a50118cfe144c350500f8cbe1aca806c26f0429402e34f859320131fbc3d9c7fd0f65401e2fe86b2a00b19b4332818d031e0b8a801c5c31fdd4006232847501a53ffe34f8ffd8d723fee3f68ff990021ffa7fbc67d0a161a827fac6690cca17342e3827303ed32866508cad0a063342650c5070a1a32827f9c67f0d413fc6246848f00713fbe0de826b03fd) (ReplayFast.packedGroup 6 0x4896034876b215641c43b3800f03d1488e04680e501a5488600f81d68f771eec2db521f80ba077290ec6e70ec9486e1b592198766485e8a0807aa227062c0799112a42b019c26687e7204204d2909c67303b94846021920f81ba01ea906c2690c7e10fc311520b820e4202904c555240f124429a52058bfa107a901c0bf017a1892900c17f057604b28ffc4910a9a14d28fec0db00920ffc04d50b3843a06ac85951fb830e0d7c0d251f9898604d28f9c04100f53f8e13491f29f973f8c21484331f953f8e7f184271f9d47de01a8103020a0f1c8fac5b90b7e19ba8f9c63f053947c633a86b2a3df02340ba51ed878e0f7a8f5c2c705a20de61bc83770cdd47a63b683b0a3cf022412c90eca3cb41e40f450e18576438438581e6a3c70f0c4e251e1891212d28bcc23f22f1477e83c81e69fcf3f9c0f551dd863e04628edc06f0326034a8ecc56b0349475e01e83ff23ab43fc8e9d0e3013147463c2845ea39f065409e51cd803e405a8e5c2690529457e037915e8c83190435951c984b61d9a8e3c30104b21c5439991c3002608228e2c5f50d65470e180817b02b147061a88353237f0aa418851bd8bee09228ddc34101a546e6133819722993abe0cb8eaea36f146c244905aa36b0d9c1d851b3897e04fa8b5c19300de45aa8d8c017076546be2259198a35b0ae40f642db85b60b5433750a984a216b431786129d5f09d47574fe7a1520eda7f2cfe7086e3f9288ec225223946a638086e7235146ae1ff8098a353046418f8096a34f00dc0ee51a58e1607ba364c12f203e1b228d1c7af0df61b643b6807b234300241d8519f8ce21aca812c2510b5a18bc81281e8a33b07a439487310eba1db43e0838f076a140c2ef519b899a04d28ccc2750c4d465e251811aa32b43e40ab519386da0f1a8c8c2f90695463e25f85a9078d090612086b2a31b06ec0ef518b80f6462683c9138a30f1b7403d51858ce20bc28c1c053202d460615c82eca2ff0d9c1d9517d88760f1a8bdc35d05d945e620a80a8a2ef09d48bac44901a545ce236864aa167093c8598206a2e309d41a9514f8066077a819c39d0bf240cc2cf514b85f20d5c1a5513f81d2104c054511d808e06ac04b86ed040d0dce88e807a86e30dcc1b8866ea277016412084170151447e0be87aea237014480b51178f5a157a887c0d9008e08ac8505107827e0b9e34b82e085bf0b7c33382e6a1cb07b485dd0a90765429e39c8753066d1bd603886f4867310dc19c50a1810a42820f0c06903c142560349094a14b03848a5509f8116446a811c251222d2006216913e8ff7094481146c180d61b02102c08904091fe606f845a8fe7022c88747eb811644ea2a5c4370a951fa603590ba8fcf10bc85247e3810a43923f0c073229d1f5e042911e8fab095c85346af8ce21aba03dc06500f501f6032807c83cf01a40f3409b810a026a103c089040d055e043815682b3021c0ac43b580d60ed21d9c06b0765025e042809687d7022c1f543b180d60ec21dcc06b07710ede03583b683d701a40f541ef80d207ba0f4c06903d107b603481ec826b019c09a412f80ce04ba098c067026104ce0338132825b019c09643e981160fa204cc08501310826044820887db022c1f647d380de427a3e6c7f30fcd1ed63f987b48d8b1fac36247238fd61c8a380c7eb0e011ebe3fc91068d7f1fe435f476f8ff21f323acc7f90edd1d2e3ac874a8e271d6438947ad8f5e1eb23c7c7af0f1d1df63d7877c8f931f843e447bd8fc21ef23bdc7e10ef51ede3f087b68d9b200436647c390021f0a3abc7570fad1f063ab87c08f331d5c3cc47858eae1e123b0c7570ec11e8e3d187d48f7f1e8c3df47258f461c923cfc7d30f3d1b0e3fd86c28ebb1fec3ae47218ff61c8232cc7e90cb11b363f1865880331b3400c46c98d920062362c6c500311b0e36180188d7f1afc00c513980d244e2846c0fd00ce423286ac07121a945be34686a6a06f024481b502f812240ba818c09120611ab633886ac8153023405445a18ce61682801c071200507de03881f687eb024c1fa41ff80e207fa0fdc07103f507e603881f883fb01c40fe421981220862108c0910421084e0488212842b024410a42178122085a25bc675096d04f6037813c828701bc0a1414580de05120a0c06f028104fe037813e8b3f19cc2cf45a78ce6169a2d1c6730b45169633985a4897b19d425e44b98cea12e225ac675096912ee33a84ba8d5319c435446ab8ce21aaa8b6c68d0e9d3fbe0388feea2d709d48605169830e41fe037907e82ab021c07d8154a2071054359508180de061c09e470980de061c384473f809e01bc84047358e7e1cd2870c17b00d20aec87043c780e60f1a879c55920d7124429d47558f461d52395c25d00d205ec881872b20d51cbe879872e8e571cac3f587508eef1d5c3bb51678dca1c563fc8714a2cb021406c822b008e025a8b1c035075945860388187059a04f28afc18701a5457601b83aca2b706d40ee41db836a076a8acc3c309f143f622490fca01b0244806515784de18a237bc4470ba102d637b80b4a2ab013c0369080a2a7014c80c515180a632228a7c0f50876034a8a6c0f5222710f4069510d8032444c37440818052008404047098e1204f282ec06f027e1c2600f905c8deb019405a80650dea1fac384910d0259452e318845ca293)) (q (ReplayFast.packedGroup 6 0x1aca486c0c701961564037890c9ea3204c06380cb0a4615640378f511fd649dc994890d91764c9c4864feb818e032c29185591ea202e40d288b98d4a204c291852909fe0bac42c885d10a622e47eed03510793f560638f5381720692751c0c70172069417593789c5701c4037806d004e006c7158ec5028e04847514f518196032403980710b52189c7c88f511e9216ac7a94f919f223f742d68fde9f2316bc2da8fec9e9b01cc0388feb1faa16bc7a648b980e601c445c88b7118622ec34185cf0abe180440bd2830f49204e27f80cb018e2084419881724ee204c35486670d1e15647c8832126f53e467c8832f102a4df60b2830ca6f7445c8254827a22e1aea40bc83310421a9427f937b102e0bac4098685104e1adc88bd1171011209e03980710c02173c413860f1051212e425831b10794dee18d880ea6f3202c42c812b10854dde0398071207f15fc2e6503588fe49fc81f9034a4ff045c93f5375a02e4dce01081f680f31b7c3b4807907614dc612881e08d831b040f4536f84324db6154830ca6d70634270813ea6d306a49b3c25f03d14d9625a8120a6c7116c8c3d1870f051dce21283f907d20e2c3af8772a6c3033c05f81a4a26309c4898535f817e02f4314535d81f6055a95ad05903ed1c7618082210e3a0564002801325691c7638e871b0e761bac1028007012d44460c1826122214ad612792b4a6b705e407e8134a6b30d74185535786fa19ba9aac25703dd4d4e02f83ad09660f8a9a8c10b09d205129a7c17f02691f561f7920884fb022c2f381ad03c207a43ea873104fa1d5c309534d888a0df41fa534b827e0ba29a4c06f027e00b4069534780e207e401780d2a68b1fbc3d98590a68719ec34e534189124cfe34b866ea2fb0f848be83e4a0b714a482d46558caa0ada99ec5750b214cee0c492a4a67317ac83786b6a66f19e434e53358afe167a999c77d0f714cc634b84f2a65f180c2bd85eaa65b17f40538246a3cb0e5c1d28038a2c7007c8b148959e4e3ce42f38f428fbb1ed43ee4875a3ca01ea439c873112a21d2995c093011e14e2994c68d0d514c9e0958ed490e70c6443953258cb24c8e3c784a4908321041794873862e21ca990c5250969225618f8894a2b31a4c8ac531f8a32494a98ec6170f461be298dc32f069d4c3e2ba85929083210433886b3063e4c3c18b8874a61f0074017930f0bf6077298cc08d005a00740479317824205d298ac093011e4c4215fc68b057d4c4e23f8505094d4c46245853aa61f0234048836104854c3640487ad0ac54c2e9098248a43710b490d530984924c1e00e802f03b91b463688804a60b024c047906aa60700f487f90e30fad4c0601680c102794bfe34786aaa5fb1f3440252fb84d606f40fc52f9a14641ec09652f784ca4bba97ac05b0151070e0e181c50cdd4bce33781c506214bc6044824f0df14bbe0da81f887db10b41b583b9226e0fb2976c5690ab14bae078836105294ba62da83b6a12f03f484b52e784ba060c3b3437789d20ddc1e345498aba1522972c0e7046202a2971c6810d714b8607892df8312034a96ec40b0d654b6e07892d98316034a96bc26304254b5613192d4a243086c89052d5845e06dc10852d39cfe011475547ff8ffe1fb2968c57520154b3e2ec8597259b402434f52bb80de4aea965c49124994b262ba8594a58f4a94069808f06214afe95f82f4a58b18dc961c6d30fe94afe3478189257d4b0672d814b1c854afe0d28521257b0bb435552bb80e613d2328c0f301ca3962161c427242e0eda15ec2bd0ca20b0a8c0c35d230142ce2f390b2a57300f41fd8098a56b088495a4f2b84aa3caa87cc0fb028e43e295bc05d02414ad604b86ed21b54ace2e181fea56302f40d252af82f203f40ac52ad84ce0a52955d10b08b94aa68718096a32f012c8cb52a78bce1852952c09104da034a37fc4a30dfe43fa951c0f901fa391237fc6ff02354a8620a80a90bee11ea94fc6c30db5425e0339096a1f305e40ac90f9025d4a760308038a537161494cc6950cdd1cd6127827f0e6a436a94bc24f035608741035295886a16ac1d952938c620a0a948c18d020e0512947c18f060e09b41a55031860e40c2946c5ed25170c84100830a853f0d4418291c0847f08fc07380a8852f0a7c05e8296a5130cf4154830aa50f28ac51685d914494a1693f85410f0e4a0e7fc86b695ff2de418f8afea50315cc2c9527f88fe1404253478b88fe1e2a839c57320e549f6280927b8a82431493cc5610f5a20223c5c501218a129c3c58804a4ef1a443545275892214da939c6050d7149c6245905aa4df09b41a9526d8a9e0fd2935c0e908f549a63da87c6a4cf03a40545265891612da931c7890f66164432984a4a4c3122c25d525f8ce61aca92ec35d0619496e0b28174a4b31a5c27e52578d2e0b8a927d24f0bdd49561d084bca03703c42b7818b2035494e24484b6a4a30e9c2d245ef8c0a17ba927c7c30ef149360b28536a497122c25a524984da0d42923c75d0f0149163f786a0a4871e9c3d487890fe2129c32786a0a483047c25d523f8b06160401c523d891614d291dc08b011217ba899c289226548e60d0819b01a548de292856ea46b09bc919c1b7042548c60458085245548be0458089244d48b63f887c6a457115420052298fe21a82913c5750be1430e13683072185) (ReplayFast.packedGroup 6 0x1082a03c6d7218950162f7860528071f2440386b8a80307542d253ff8fe243329fec7cd0f8d4fde30492e2a7cf061406953bd8b5e4182934d2690b254e8633c900aa6eb098c14e536b8fde1a72916d22d0bdd4d8e0de826b04314d061e785caa617141c4df52ed979e183c5ee52e984de1892973c6790cfe2d9a5dac50d0a022ed2970c2ef1bb5261e286850f130d4ace06f93628e3b094c38e51e782f6479a850c0d92141242e2ea890aa5431ac4985407981be01e23b9c3690ee54a4e0709292a50b01a497352818d064a122a4c4290a910b0e06f82c2a42b060490a50e184ba43828fbc44923ed48de21590a49003037c40047fb81ba1fea8fdc0f123f5026e023809aa46301a49d051f984ca4dd28ebc17d02b146ae33a9340a2f306048fc517381d24a828b8c43525d144c606d91aa9fef099c970493783164bb2490c5f522e5246e06d91d6840b096410247f388621fca3f5c42d0fd5152e0c1854a8fd3096c3f447e780d61f9a48cc1bf27cd244621293bc921f061c09f4903832644c2471c10726d5237e2e99280911709cc95948878652412a441c19722e121fe07491788faf035c3eb487b881e08e443cc563107602a241fc3f509160dbc25d483b8042008c416c21301a20fd2406c5b50d811eae0b285388ef7059429b866d0621158e05e80bf042600dc1fa44018802158c41f4779889609bc0694563863e158c41d808b010a1de444385f3110648bc3e387cb0fe21df42018381070e21e424584b5101a146c294887b1fee222a3bcc83b011602142fd85f7124a48bc3e387cb0fe21df42018381070e240c24584b5105a146c29489111fee24e22b1c92f0bee2212200c83f107610043bc853f10fe237c3bd87ab0346246c22a856291c311542af48df880221fc41d92310346246a3bcc83f0ef221fe200831b11d11de641f84011076068c48d92310ef23fe443f8165259614dc336830d0642243c862893690ff0c5c4694877a7e21b547fb485f910a17ec49144019076022c042831f063621dc2fd887f0f8e1f2c3f8877d2462100c2008381089e217c48c838711be068c4908901249613fc9fb891f0bb24cda46fc8e3246e237a42fc83b063e0c6c43b85fb10fe1f2c3be92310f92201c29f885f11e6181435b88e30d061534470487f8116022491785ef1251217e41d87cb0efa48c40d1885e90ef022c044889110ee17bc3e5877d2462068c43f491991ca068c48c53fb82ca4f029fcc1b503ed4fde2958919070e14a448053f5863e221a41dc31f107617f442853f385520b829f8c11726254fbe28d84b4a7db12d4332874ea7d709940fe53e98066007c0ee53e7858a07ea9f2c1b503f54f8e91686a0a7c3204c0f553df8d2a0b949eec66b0b994f6e06e86c0a7b319b417252bf86ba4afa9ebc3610c414f561b383b4a7a711149e8c26f0c451b0640986c0a6ab06b49aa53cf862e0c544bc52c9870e4b229e6c6870cfa1a0c68953cb8d2a15fc2e353c981da0a729e3c311045e325a9e2c69709da0b923f1c03d0fc54f0e0d4825d03cd4f062458536a77f161c01c50618cf2418435b53bd86d20fe41f453bb86220d52817c1bd205d4ee6026858f071941b6083906c852b0a542fb829c8c4303c414a938b0539187e30f80d10c414ede13281f8a76b0ffc02480db084e0d9c9da91b50eca42ac3ae87830716143c22d53b587fe012406d85050a120e2c923845aa68b1414284850b195d242e33d8573268a1a7a47fc90b11fe141c47d490b8a1a140c4855389a7121a7a410c82100e601bc280850d103a20c427a853f09494d9e2da93668e471ba439181d0a767197c32d84fca7631b5c35b53af83524dc29d6d0db0e764bc29d5c2b9251d4ea62528830916f0aec45b53a78302133409753a5863a0a029d1c17f0b9d4e8604481ad0d854e7e2cf939d8cd212ea9cdd2c30c694e6634984fc813708ac04d53978fea1a8a9cac1a903cd4e4e304832925c54e4633e86a0a71f06b40f0509384ae424a9c6c7ff21994e2e2fb86b2a6db05949b641b1862e235a0d7c1b1035e1b329c4c6cd0fd94e1e2bf85a0a70b1dc439445cf84ba449a2e5c5cf0cc6172a9c1cf5b04423dca9c0c6790d6d4dfe2fe80a70841486686886a2a12f1acc824c0cb00563d327eec36b07d13d4e0bc9096924f222445481cd124d3d362fa83f49027005c0039218894b031c7a98f4d09fe204c227807300da3f7441085230a520f7c40e8819070211fc82484a4a6f717cc2cf53798eba1b6a843c5730b2104960938125210d4a0e36c87630761487690e80989fbb3d347f685230a52217442188591fba214a7f6c69105d61aa27a8c5fb0d653d36409844f00e601b41f14ef7822e12aa0f2c0770db207943d748b5863622d2751d101050138f6039806f091213e2715c0cb018e1a3c2ac48139c56204c06580c70ab201bc039868f092213e2715ce2b102601cc03784f51c7a3a8c7784e418eba0e2a71ecef71016142442e4e2780e601bc0368e411c4e131471e4ef7902601bc03984f510b138ae4098e2b00de01cc27a8fb91f523b5426288589c57032c06392ff0ab124360f7870b026922e6013801b0241204e40980cb018e02e4039806f0a4614a42ac8e2b121a06947518ef71dc216bc45c490d9ea2204c29480c70196148c2ac8e2b0ce201cc93b9329121a3d347c88feb8c76))) (q (q (ReplayFast.packedGroup 6 0x1eb4a6e855f08aa2c6a825cae329b62bba575cb152a1a2bac5a8867f0d421fb47fc904b27021a04190860116860c3c186902f0cce172258acc0716922c54589c4552055282618f8a088f971f2ca4c4b0186a640f2404c44307e91f2e0b29033113e0ea429f94a9160e539419087cb0a1a2c4c82a831b063e20245808b0f0f5a2382a72c165299e0c3c04894e4a95354342f9937b29520e941cb866d055e0ac480e83f50a750ea60b283a90a7154d629f92caaa6714fca6e55318c0a09eca6b552f8fea1ef42db552d8afe548aa8ec6932a3954aea1e827303ed54a62878970aa4f0f0c1f146c583561b1439b90daaa4b15fc2d15523878650f2a90c5f3270d547e2f985a6aa3b0f0c2e6502ba0561a82a8dc17501ca02a2a8cc4552a2f181431a54a9aa1a325c2d052998ce615fc94c4b8ba9322e2a566c7cb15992ea6a548ba8aa2b2a842eb8aa4aa2732c428989caaa230abc185550f8c0a0d3aa86c66b0b06530aa85c12129e92b36566831d16f9533e06094ceaa13110c2ac4025811e0094a785507a9ce0c2aa82c029038e083c06955038a8240d2a7fc08f005e530a601c6790cfe19ec60154eb827e0b7a44fc3a129fd227644f889d29d5520e18e8ac49597520c5655501959e0c745bf54ff89164c549fd8165096a14eca6784430a361562a7bc06d00e602e406594f6a9fb286ca7cc31d13f92eb6a7c897f0a162eb2a7dcad9063a2e22a7cc5130a0e25f2a7bc47b07bd53d6a718189061953ce13180e7053153c6186830f0122539aa77c08f01220c3aa76c0b701820692a75d4e7007253a60b094c2a9cf0abc1588038a3df023c8f754e5a56240f2a71c17501ca0692a70c201061d536e302845529b5537e1b783f4a9bb18149c053ed863e2ce29cdc52927d94b8e9cd9336a51b15ec307928d25c5536e88b9380a7df12249f754d98be6467a256c665095a1d3a9a5c33d05524d2aa6bd2c521995356244851d0969534e30485d70c6953467fc8680a4bf17cc92f54cf819a065c81e54398bf250e2a66c5f9074e167aa5cc20129712c1e18f831b160d532e34882a906160c34817815d02c24d2a826c17510f20fbc911477d8a0241321d4c77b0efa17e41d44c078cf219fc6034b0d86362c32a64c5f5233d525e0e68a089717525c5c554c78d2a161c33754c5a05e0c2aa4fd4c30cce1744a4f902f04e20c3aa61c311061a53061368212a97f0c7c58554bd8bea47c2a5dc2a9235552e6190830ea8ff4feca3f54b787024b32a5ad0090d3952ce2f99334a9630aa41a3830aa95f122c030805d097552b6307882d20de4b8aa55c67105521a4433754a9863e2c9a14ac643052a1922a53d02b266d51ce2f5906f27015116a2284f2a59b4b3499e5323905a41bc3404ad7a8e62b5a3dcd3230f7152960e68a02a9471e8c3b54b85970a0c7456a54a18cce527e0fb85d0a08b045c2534bd98d6e41142af4b4d97b20c7c5a6549d863e2d2aa4cc31b29315256a4a8b808d03183c34086b6a48b0a8c3f29244a9370e1c9315499863e2c42a4bc31d15b5525618e8ad0a9275244589c31b063e2c4aa48cadd063a2e32a47c51112fd523632d865d0b8d522e2668e5ca91311cc324547fa81a17dc2fa947ea3f303b48fc54878f7e1daaa33d4670f7152161549289067a1a44175902f05c108b61c3822ca9070c745bd54818a821adaa3fc77d0ef5518e15186890d9943a6874864a8753518c1f781650ef614dc334866d192e0c342d2826d0752084c04f8029267551f6347874ea8f712449985479863e2e2aa3bcb4b28eb0c7c5eb4b09863e2c22a39c31d170d4c5e18e8ad2813f027c98b53338d260f0c2794bbb88da190a2cacbc30c1e2eea201c40326661652a2ec52b0e9d4d5e33d945c96472c8c18f8ba4a5931804323437b86f64d5a667c5030a1a333a416c57b0c1e17aa3e5c31b063e2c0a3bec82d107621e40b29316845b1f1c3e587b50efa4b241168402a8e31114069546f85520cf41864b0d863e2c32a36c31d15ad51ae0b285d10cca14da416c033006a20b2a34c4390add41163009044a8cf1e3c2555243a4861592a32d1e50b3d518e24c816b0a6d51863008644a8bf10e41fa545d8baa1a7a826c5412099336e674850119b5516e1c39026a8b30dd422083f4a8af19b4186545587ba01541f1540d82ca5032a29c68d0ba1514634985d0a89f024c7f884b5096e0dbc08e8038a89b26248088b66a897033c1a950298ac240a434e52298cf248a2a24c18f06a1304618b8c1098330c5c60c544785460adaa22c6690b8d1f6617b8d868f871f0c3ec54438d0a0ca435c5441806a008c09053898af619ec9c4543f838a06dc2d053e38cf64f8c99753ffa7fe20129a1c5d7268550f634985c6a87719a433184f2a8730e7499a50638c12175c83154378cae129aa1ac4450c4950ce3f7869ea8631fbc351542f8f8a1f6c31a4cc38d02182435b4cbb9976330aa16c68d0b8d32ee3048cba99d718143078ceaa85718143078cbca85318143078bcea84f00e41589425892a19baa11c30d06424e32a10c49502724962a0fc06103b950760709114a837008c0ee5419851e192a82bd0570955505e18a8b72a82b0a341255413a8260c5c18d8c0ea8272db418a8b7ca8230c545bc540f8c0633023ffc7ff0d41418630285d920c150368078536a8171814831540980c2) (ReplayFast.packedGroup 6 0x2d2c0b2830d06420c7c5d48bd78a0e143458e4ba98cf20c6ca038b0496cb2d145748b4b02ca0c341908b65159e2e6e283927a96cb05941868321063a540493e8b7c96a705945a6c30d03122f525a5cb4d16960716a7f8165192e530c188902f03892d361138675169a2d2c2448697169f05949794b4d82ca089c5ea94cf27f52d2e1138b45891654ea576c51b24a522b618f8a14911b4714a2c949e844f33d41148ba904522d3466a8227115a19b433086670cd60aa45768229169615d44468b5302ca54ec926853b0a7e533c2aa83e726462d145b2903d061e09bc100902f20de17445a791c528b12d964468889067e067c06948ad845222340b2830d0622325ca618321205e22b40e2c165062207141868341259615540cf9504915b2d4c93e8b32844f33545a6926905521984336822917be0c7c1148b6504522f5c2ba81652a76493429d853f299e15541f388ad044e2e6a456c8a9115a067c8e280d317b60cfca70906ea4d333541149268977717d45dd526997be51d42ba831f02ca0c4481794c3192e53fca72816528de2d9418881c504020c341a0819f2a0a0fbc29d87ab0cbe14fc8e2906f17b52f7e18f8bde99d70f0c1ee4cd5845233ac66a47cb82ca19b4154953b0f964932922c5f5084141be3028b1b20de17b28a7c47d24992c86590831f1745413618d8b60a0130c745904cf584520ea4676cb3d063e2f2210fc5d9043d33ae18e822928f13356a4c8ada845b1edc9cb4227870e08b42f88223044d087e10f87db0f661f14987822316612cde59b86a297ef093c9d64bbd81c218c412a9066976317545504ba996720c7c5e04b518cfe49125a6c22917512d0e34e8b37a0124c3a59ac5110a062732344c68b05461962114c3a904521a24589cb35063e2ee2344c2290d122c1e59b831f1779100e05a879f0a8d089e1138402900f0aa4a6293f28f9b00cca744749960e2e02344c2290ce20594344868f260a4b2c24892f30a7e15542ab90f305420aa415884a507ce1f34359813d168653240cf840f01a605d419f8113061e080491387c70f921d244038b13292e0ada589cb5f17862c6c5df47cda59619c424881650d1e4bcc15487cb8aae4c14958468982ca15d4114867107522c4ca4286b3169a54ec2ff847d0cd219b40cf94ff061a0c44a61832106820cfc100902f0052034c1f787ab0a7e112c22394530f961a245988bff19aa2f0c3e687c68f9733ac3e58cf4969b0594a9d866d2986122ca6494e48f9b0a8c34587cc8453410c1144b438d1e51641fa84f9004614746764229875208a459f83a9162652145fb953b0cca19b4245849902ca530c0148021061a0cfc1a083210622497409086ab209a13fc3d5853f16852cfe59f831f17952d0e93c86ba965b01748a74ae9942a0c7c51746bd8a02516a114cb1302ca54ec23e86690cda122ca7f8311061a530c01494e506820c848178201290a067ca6492a507de1eac29f8eaf088e514c11486bd0f860c7c5978ae9165a2d0434182a3100615cc3f247c3976249f45d246bd8d1218143079429063e2d0a344cb3120de1af2114c68904522d32344cbdd063e2d42114c57504520c7c5a38aef0d12180c15193fd166108a656e8bd30ba6180c10f87c31661087e2ba8637043e08a49348b30aa170c6ca7d54d5aa6e2e2240bc6830c0a205c2b04bf78d061a145fb5403a8062cc62ba85ec965b431459893f716592c4e33881652a162c4c34792cb0922155429d92f307ea0ac4011836f2a365354090550b82ca19c4a85868f260a4b2c248855725e60aa4958d2b116014bce97994c2aa170594a9c866d2986008424c848b2a152c4e589953b82ca493429d94cf2a112c4e2458b12aa73059429d924d07de533c2ac5537863e2c3a237c46308dd45d60399174aa670ea45c3550d82ca4c425c3d04716132c245c14b0d961a2e1a56bcb0d15ad411e18e904686f30de41e354e5804200cc676526f80ae0482575c2732569227e2cf806103ad0ea681983a88daf02fc2ac43a982ca227c1d494cf0dae2bac93746d7913e0ea436b81652a1a19cca72868f09221554337853b0562412aa72c165299e156406280d1088640f429d835d0cca1aa27fecffd0d41536e0858140a9570ef42e34fff87ce3ffa5ecc7a710062f62a54c52d22f95256249866ea9231814a6b548fa0ee1d925ecc6830a822f629f6c54119852c4e0b28b12a61b016c0ba4aeb82ca1b5c44f950d05522baca55526f97aa19b4158853b0886412e1fa802319db0484a8d4bd5862249bc1864b9784f618da58cc3a50b452c560e483810b4d2c4e3368aeb8932530c010950a8f97180c67646d78f9628b4575889f02ca40cc92f87cb075214fc58c946f143e143458a8b130dae2e745b384550cfe40aa36bc6790dae5372589d46f172e301c5894b1582ca54345ee86790dae2f5482a868127020c8458a8bce963314fca488ad7159653ec22a930d29b92bae44f87cb1742523c0b28b1915d620143f887cb28de3fcc5af4b198f965252575c89f24be1f2c5df8bbd075254cc5e147cba066227c92f81650f9651bc1d4853f15d64fb418f8b4b16322d4c5a78aed08aa4c3458dc6050d0a1ada58ac30f061a1804817866d0cce1744a2c853a95d7227c0b287cb075214fca37903324be282418f8a050a1a2c54575904b0cfe1a843f687f71ff2)) (q (ReplayFast.packedGroup 6 0x149e5948527164a2c0c57285d91665271e0e289c715ad2cce194834e938f524c10f831f29f525a64e385030a2225a24e3cb1d0a16259a498cc9f0a16271a0e2c1c51715223e20386b28337066c04f41c5813e24c40e24527965218145924341964e2ccc282897082bb05740efc1a3013d05761a081df02ba027c3368527096a12dc34d82a905e20abc08f839b05620be41ca901d07ea3ebc447862b08e63ec40b6817322d2109477f8e7d1da64abc06d83fb0e3e1e1422e488f8cea223a5e1c4f9239e13ca493c3e328aa405a2f8c5d50bb22f3a0aec15d0681149e1a08525013d08a610085f083bf0d0429382290cda199c15782a9096e047c95e81df05e23c4c493944f1753059429d422984522ea41a04bb584561f8a5d4c675238a17fa114c229171517fe04f848b02ca530c01b8ba882bb027c0b293fb061a530c18881a102ba153c01492a48453149c114866705524af2114d19f0bfe0d040e2822917ae467a5d4d3fb24da14ea2f8c3e70be12e9617b82de96cb02f405d8352961b0bdc1724ae78aea17aa293c09f0682149c5c543a9863e283a1a0c09f03460ea41a08661238a2b9a580c12b1da50d061d4866106821a6c04f888d1602223a1d4c3a916192d8e1e1851f07c10ea643e83a896bf099c1a94b53a5162cc2586c34102ca0c341908b0d168b542ca6a4b238d2a1722586cb0d16460c6ca364b0d961a2c8e2ec940b29252c8630292c5266d2c4e1c0890a8683027c1a08b1303462e2a580c2a905621984336809f05f20594926853b0aa2024c1f8814516020324a7382f1007602942b4856b1cfa4b747d88ed31dfe3e6c8989167255d2c4e04f866728b920fe41f8c4e960f0bb43544ae7856219b404f8165249a14ec2a7904a92db007409091ee9263199c29592bc913b0c6c5d54341813e22341a0488f8bfe1aca446c54d2595148634785210e9d0d061a083a982ca0ea2444c69128b90ea6a7294c286830ea41a08b8a82bb0574a67487d8bea027c0b2887d0052530a440c6830d0a2fe243ec165281a0c3418881a10a9e1544952483f86362e92414c7710f011ffe346945c8f530c7c50843a9813e068c1d4434182ca0c3419f8341044d0ea60e28229a9960d1c1a48227a9fe027c0b294c3034200a406983ef0a9e1eaa0e2c09f02ca066c5ea409f813e07141d48b12838b08a43d483a9038a0abc333866d044e027c0b292cb0a7614fc2aa883f023e2d8c3ff8b3e8f530ea4113809f10520ea404f8227167e08a4965853f0ffd08a65b281c5838a2d1411441c5845207141d4809f044e1ea40b2830d06422cfc33c887d063e501c595487d974649f45d7482b92da0c7c4c048298a1a2c823e5c51313851ea666785958a0e3272114c09f2a65089e1d4809f045233b204fc7a9160e1ea404f82b1055e19b4113859509fe12dc25a811f0f960c7c43e888119a91f2e113809f0cda165427f84b7023e12d43d482af072a22722cac595105222222cac5951111089e415831f0f96089c3d48b5290571ea451147cb8f96089c414c7a9013e0aa43368165249a14ec29f83e7063e2b9c59d867f20dd1f2e11385958f52027c1548b5f0cfe2f0c2ba82af0cd619843368165249a14ec29f83e720c24ce45df8601111a16523d4c09f05620abc33682290f52223c3e584ff096e12d408f89310a260e54414882b29cd24c649a893119a91f2e04f87a90f962c8c3d4822929392c8e04f87a9114a223c157866d02ca54ec926853b0aaa20fc08f8bb4911f1ea4113888f0a1a2c8a447c09f0f52089c3e5c66d249a14fc1548c0721911ea65d48889013e0abc333866d02ca4b2c29d85550f5220fc08f87cb111e2d8e27f8e3d289d223e0b2853b07ce4b2c29f831f2452223c5da47cb8cda4b2c2aa81650a7620fc08f83e70a7e4c142ba82af0f9651cc9918cf50c022d8c808880f17692d8e1548893192e2d8a3e5c8af17691ea60b2809f0cda14ec1f38ba9259615542ab853f260a1f2c44482a90562199c3d4905509fe144c286813d139613e499191e2a0ab0594336853b07ce067c18f85610f4e1e943e28ff9244e08041878321067e415444780d2a45319e4837ccf50d411ea644487a9207b143450f47a9813e0aa4444816517524b2c29f866d0a760f9c3d44cf58fde1fb43e28ff919ea489a3d4c5610f4e1ea43d287c50fe23fe4913944d19eb52e482a47cb8f96027a66ac3950071325e15882af0cd6199c08f803917bf0f142e34bd7a36e17fa444cba9044e027c157866d04524fec0b2853b0aaa20fc08f8bd7063e22245da4bd791522ed628d944e9753027c5b2c66d2a7520fe25d8175081a20fa504c585277d027e5b2809f14112d160e28b4496cb027c5114b53963e14444b54b4f8a2225423cac79509a12d2e2ec93ff29b9280e18d831f14052cbe18d8b04843f181410f47ff8cf243223e1c6790ffd027e04f81c50f8508b611685928f9b094c07090688f872d1404f8b4b15d2059418683110f861f3418f8bd68f9b54ec190847d063e1f3459790c5245220123e6c16528de15d45a889fe8f87059410082290f86141c5da8b9e8f870c8433c87c30d421fbc3f687c51ff2489c82a83e70a7e14e204fcb5316ca1a5c04f867509122d3a04fcb6516a61f340b2849125960c34a61853b0aae15541a38021005200dc1fa809f258d2d965a28ae916ca) (q (ReplayFast.packedGroup 6 0x2172031c85d101e018c48280cb00c6031c2ac883d0cca1ef446a481580e201bc7a782bb1de11ef640787bd11921f0c467880f0d36018c06580c70ab2232403788b3065e231c40a82f3264d22ce75a88b2919f032c03180c70ab223fa3dec0cb00c6031c2ac8665101e19dc34a86a10fda3fe492680cb00c6031c2ac86650a6a232432d8eb5119e330c3de4eb5862e20f2754d24d118d38ae9c5809e920b141c289881c919320f40318e2b122a24144644e2b90ba150441e88d7120b14fc47fc6652499235e18b88da91ab0c5c92688da91930c5c46444cf88fe133a468c5b52779232e03782bb1da9203e031885d101e22a444c8897894a1504457480f80c6203c44b885d09b6032c0638559122623fc4828027003620c4090852d022e3ad244bc6650056006c0148e2b0a6a467c44b840b25e5225e824807300da0f7c20394f6903320cc2a0881c901f19944358e2b20b61994065802b07ea14d22bdc2b905e5136e49d85411225018e347806309b622a43478665019600ac8db83170af6235a26dc0630d261a5c33280cb0056136c40791b7062e15ec467480f80c61a5c26d851b236e492c1c083a112161994065802b062e232c2bdc3f51751136e42e8893101e144c808851b257614fc86840638d1e19dc42e8063257614fc26d88a91172225a26dc06310ba136c2bd92bb0a7e19dc40c88b98a1a43222bdc85d09b6018c95d853f0cee144c86444db80c61a5c347866710ba02e448288b91062045c28781b11d524afc9be40638d1e136c03188a9259606c2031c83d09b61a4c2bd806309b6196c33292cb0a6a0c5c3ded09711a915ee18b92cb119d018e26d8317063e018c96588da80c7175c33b84ff0d421fb47fc87f50da61ef43f787c509b6018c8318cc3030615ec96588d0a5874b0c34f554180e601c479b84cd1e7d4a7e94f807aaa7f2cc40e482010489534e2fb828f0c894cbe34a949f0cd60ba22dbc27906c515ee304867b265e15ec2f694d329ae10bc2db81ad01c22fda48ec3a1266923fe25f88ff120a140448e536f84de070c9b7553d8b863ff203cc42700f14a4e12a92929f9714fc7e55205814e4812928c5f924a1026e06c809aa93b17eca4e553b81fe243a0f2c06903c9049603381248673098419c50bb8b6a42ec9b35539a1fe001c0f44f53810e3d4aa9bc28d050e034aa99c7b30b2d543e07990c0aa17082c187550584d24b6aa7fcea91c6a051c7695415813a5052a7dc0cd019e1892a74c08d0126107aa72c08f012614eaa70c13905c949a68f19268a9ab19943338110804b023c04880c10186470401254cf81c602a21ccc5810732167a38ec0d90e39532e335866305c5532638b86daa98b170433754b9832e0d42904c5350a7648240c880d2a93f1a542e64a31862e28c2a4ec58303a61682a1fd43f043131066208c6ca9330c541948b54a92f00e40b094f08927124c1bf549586362d6a9e6c69729292f5e9e68bd6a90b144c638548385a219baa3cc315158d50962a692749e1706247d981a49e13023c04883109cef024ca124e75832e0c32736ce6d1eae39dc1128f0a9cdb39b410e822b1ce939b673682211e1151d68f1933ea0d741ac29c9473887a1562a36c32316cd31260b18c48a67f124499f544fa1e614e2a26c31b2905472e0c6813ea10703348415131a6be472a44fc049226106e633581b9113d48860199220a84b0dbc01c4af7863e2bda85ec3192179501e07c812ea7ff0a3c12549958a1a26527e5c42f1f954ff61368218a7e70b941708193027d306660c831b28214efe13881f8a763542429d53ad84ea18a20adc15b030e0442620cc410646302a9cbc301128d441e88382dea7033e3c7dc86b51f794cde24c816325e64c16404853aa5e714d429b83f502c64072963c15f0a6d2fbe34a91e30cdd2f965f28beea58b00fc87f52bd8632296a882ca4714ba0c8c5384a499492441451952b196fa0c5c6074c5398a60c9c613528b85ca49b6085866e9f6702f405d83509f1b3e347d952698d2e50928f1c2ab23c544fe02d913ea4b30b1c337522989c6135c3374af7862e2bda8f1c2ad00712926194832f14913ff613981f8982f19e47fe427d84be09f2608c67927612e066088b8097df305c1978bee9f1b3edc35a8f8ca377405443ec69105d9089e113887c892b1a5c24a82ad0cdd459e7f88039023a12da5e7cbcf062a0c6c50c506f862e29725e7cbcf143529be18d8a6e973b0c6c5ce441d814e1072830d3310d2e415633682e0a097017c0904be586520c9c5f24cf58276496260ccc19171933763488cdc99db040c082866e910319e44404cdd855a0b8266ac18b0ab1327e0c48350992f0bdc1704847862e211a62dc317119d23264648541118d23c618d88f0989f01bc063835105bd312624c8536980f0bdca754bf98d3e433433e8bd78cf633725e7c31714912e2e18d8a6c96a72d5c1978b6896670c6c6224b25a7fe4e02572c33f237521f643e8c52844f089c28182270a22268a0cdc09f0346066a0e2c2630531066e0cd81c4938f2d4c93949ad888e0f8a498c9310a0614444e9419b8552066a113cc490a1626820cdc1650622530c0cd820f044d258666489f90a0a338a43ecc5b0a0a26b20e2c1c50a4f4714330887c838b057427f9271038a05744e38ad70a4e14444b9896112de259419485d92a1d) (ReplayFast.packedGroup 6 0x1874a8753bd8c3a19129dcc06f022647bc06948558ce6197432d86710cea1ac432f8853150e215454785d90baa2a3454483c309f2171c27981950896187406993a988ee192c07683e29bff13142618dfea6d31a5417453278786514298fcf411dae0aec7c952fd813a092a979c67505c20b940c9928b235604fa961c1c30425498e931936aa5770834188526b8bf61682934c317132d475693480389ceb112ca824bcd832239d25bac6730d66105c2fd92f495ab2b545ba82031799472e06e863316713a6e0da921e8f2b3a6c03b46bb8d061e5435d51a5809e533a8cdc05924cd439e33c92cca1cb4c7c28c90d180be12d285dc5f90b4d429e204805724cd426e08081050a6d425e048826f2a1d0dfe1f8837ea0ab199482a50858b5e09748725063834e084a406c43510193f8e1b08fe2a0b7035c03d504984de08627ecc65709a53f567298e491caa10d40d4836721752aae5558ab115823e462e98ab89e9f2ac451681cd14253d26961863895573d2455785d715553d262ea85d9156d1c8e023822b0e46026a778c2750c493b560fe81f9059e4162762c03d012d3ad607e812e9d5b03f40ab4ea983860842750c221049e09fa74dd10104fd3a562d786c09d230dac21683b29c4f00f487f4c5b8872537a39ac1ab043a1cd2627c089049e08748344b39849e0a0a593c7610ddd2c7e02981dd03ae17ec2cf4967830e069249dc1bd04d607da496d3f900a6245605e90169227061ca714907820e472a482c051024123fe2208375078d1f062d693690e621f042ee40118022005c0f048fb86de2022478d4a30c25157e21b842b0abd23b6033806905811ade2fb82448c1b18342a186b691af03fc0a048d58326050a468c54f28d214d2464c0dd1d4601ea463c42508b90f162c283c50b99230e33485370a760df440448bfa5fa1aea45bc8b712d614344b348bb964e54a459c48b78a26144458f434192d20d023cec54702ae1c5c3ce47dd8c6a1f742c845b7869e535c19085b6916b3fc425a47cd8852060c3e648b383060ccc45448af8b860f820d9c2ff0366429c86d48a981c210a483448a58aea1edc3e4953f0b25228ea1785ea9133018473b4897881249aa449c7a71006157c31686b690df01bca788107007121662da85ad1f5520ce12893da90631ecc3c48597056a12a2410d113087613ca40cc20b013d20560c2808f01e6426a3fec18921091ef603287fc8dff18f435946aba0b207ea340c157299243fa2d8c3f9277115ee0c084c3280d136e21991b48993024413580d2894b10b41b583b083630ff48ea41af807e1bfa065c1812335031e031885d00e601c403781af09fe06c425293910fda3fe426488af0a82431460883210c02031c44982e90cd6174445186811149031e264885d0196031c2ac81af0362129445784ff27221fb47fc86ab0af513262648063035e06c425284db09fe21749c887ed1ff21a6c063807300e201bc01382f705e64d2c46b8541218a3044190860105d219ac2e88c5a8993018c0d781b1094a136c42e869b0196031c2ac8071004e0bdc179934b11ae13fc9c887ed1ff219f4039807100de15048628c110642180417482a11f2201cc038806f1e923b142d884c90d991aae0d882b921cd16ce3af838c89b713fc42e93910fda3fe434d80cb018e156426d857b11aa14b226dc4ff09b6217406580c70ab201c401385b311864d2c46b45b3a7221fb47fc807300e201bc2a090c518223ea479f83210c02234416f85cb1175136e06580c70ab2136c45a885d27221fb47fc88f10af701c42a088c92189136e064807100de1ef462744a5835e06c444c869b0196031c2ac852d091622ca0d8c85910ba06c444b88a8836306c435581af00c62174039807100de205434582a30256136c25285410a52241c23f811724fe3a5474887870d9a15c42d985cd1259136e35588150256032c063855910ba01bc26d857b1da9205635580cb018e1564031885d102a136c45f8fd500e201bc410835d10320ba240ac85d094a150443741b1835e2174013801b024206c429484da83631aac06580c70ab2018c25288a9104215ec45f81b1018e01c4013934b10291b4634186d1218920860378821264e22fa410c8a900e201bc1728819855206c240ac31b11d91ef615482e48d57206442e41af8196031c2ac806310ba01bc03688c7035e1ef43558815103320c440c84a4902b1424a7f46ab8d56244a3dec06f00da1ef440e851329fd1ef6037806d0a0e53fc40c8fb8835f231c06580c70ab22174039807100de20cc41086790f7a41443f68ff9116e15048628e271fb23d3c7788e9b102a097426488d101f205fc0a3812d035e469246dd07103dd22de41088330f7a41443f78789118e032c06385591132499447d881d022e0c5c253847d1d511ef63de882190ba20cc45b88210a8214249d44821916e2174463926511f6143c41048b79066231c06580c70ab201bc46d88991226499447d881d022e3a6406380b900e220740d2811706ba0bac75688b71d41236e42e807300de15042528e271de23a6c0a388309067231c03188af122a217441985090e9e24ec9c887ef0f1249fc932890691ab0c5c9fd88da919f4934465c16528ad231e013801b118e0482464c8cb1e7d231e06580c70ab2122c0b6853691670c5c754480f886a06a485d47bd920a))))) (q (q (q (ReplayFast.packedGroup 6 0x376c6be8dd10a5a0c0425f90f8aa8318acabd84730ab6051c0208dd901be55042b7910b25b6109c0398dd4aaf7156c0a380410c56108c234910b1bb147066d9808d00ca457c0c3842326c211a40b78dd91afa470406f80fb2af5550603285691bba10a4aa086d900ed55066ee818101f2022438287af280e4e9c12c825704b655046ea8dd11bc211247fb557592560104147821b1a86035c954905aaadb386c70085b51b594c0e262849e925755b4147892b1a854a8603083ac925724acab69575045e4a84339930702b60a44144828f043618acabf930307fe55e63389580a607037c338867526061f5c37782f7256e55e2abfc0df0ce619c433a8061075a0fdc98187d70dde0bdc8259579aae61e140a3845d1ada108c8af492baada55d411792a102b619cc33a828f043655e44958061075a0fdc2368d4b1baf035c981492baada55d411792a11bae352c4958d4908da517a495c63f1aa208bc32e8d4f1a7e19cc983865b0512179cabf87e11a8e171c2d5892b08ce4742abfc65f030a062c29b4dd7851e056caba95790436035c6eb9302aaf319c433a82f7256e55cc6ec814d028e55e46ed4dd7aada0a3c6eb8d438ce20bdc6a14dd787ee55b4aba822f254219c4147957f1bae0ff4ac0c2f71ba5375e33882f71bad55fe338945f05ee3762a51c05b0ce619d4a51557d87f2231c2f387810ee20faa226d47f0899528e1b794a2aaeb0a3c3ec5571807e412c6aa556d851e08ec3ecc6710fb1231e1fc88c68363010c0d84a55944e0c5c52a53c384be20328aec6730cea00848ae530984be1bc28e8c673052217dc8999135011a4c220adc671051e0bdc0ad956d23a2035c0b98d42a3a3009c01693c32266056cab6867327d2361c0208291051e086c211862b02e606946a1855b08d2025c6ec91d10ddd4f0eab6867327d2361c020815b01fe35b4013802d0066196c33082890436033c7fb817305c637446a181f701ae025c6cf86e9057642e49e155538e36055a0adc027005a198432f82910512056cabe956d051e19c417b95730ce64fa46c395711bb655d46ec80df2aa555f6ab6828f0ce20bdcab9867327d2361cab88ddb2aea376406f806501ee00b41488289028e35b4083915f030e35f42118175046236cc8e0957ba3ce3742abac28f0ce20bdc6ef9575028e55e66b69577830e42d2abac67312a6163c1ea8dd2aaa755b4020842300ea00d400f86730cea17dc315957521fe1b8c3c2845d07ee554aabac4490c854b8633892e0aae719c417b8d5aaae355b4013802d0cc2197c1488289051e17dcab8846702b7056c069557189fe03dc01a801f004e00b4ab8856f25b6110cab9510b81be117c88590feaae719cc338867505ee37646ad841d01be05340d783ad1ba555c6330865f02b60692ab7d56f093d55b600f8291051e55b2ab7c6712ade50cc2818aa6aadf19c433a85010a0e2a3a6ffca87156235c62818a949ac335c46fe8d611bfe127a6d7cdaf0b5a16bc7014daf9b5e16ac6d2556da02e55aa86bd0d708b955ae33882f71a4d55a62049458aacf19c41778ddea54300dc01192a0a54f096c9535565802a0ec2ab1c311031e0c2a0dcc1b903b1513ea2780d2a94b286ca528a66aac3017caafc0ff024155761e4859eaab711542b244a788fe140c25354e98bf20e9ca74555987424fba92ac52524a946f60468091237925b6016931512d9513e06280c10126023ca2755578cce19ac2e35555807a42829c1d3831cf54f7633393dca37f391c2c78e52a27b024404791bea15b01ac06d90ac8fcf1f9c89e91d6aaa70eb41ef55518bf2167aaa7c5f7233d52d6a5a933caa9b08c41338311031e034aa00c5fb07565002aa5c6731ea155261c3933caa8f11248af45f18be22f142eb8bc6aa8b03e40c0812e90e719840178091003a023478492a110e5550e1ae8882930f037c06e8dc692ff44ac2e4485581f204c20f5c1a903d51e5e3b18796893f127c42a89870a22144c4bf94338cea2a125e0c16528dd261e4bf8bc10cea19c4547497f8ce2068c17b8dde893f127c338895a893f215427f86710cea127c4bd898712fa25fc2519542893f19d44a695452a8e127c251885528662762aa3c50d2a8a2154aa389e5093e128ca19554789fe128c42a9542aa8b215427f86730cea273c4e184a30a1a276caa1c54d0cb6197c27994690add50ce33c8831286554fe8a084a4aa5306a4a82c25103d153de36c90fea9af450403e54cf8ab611eaa64c7630eb513ee27d84a4a94710341d65469879237d2a31c57328c5487606d84a507f64872a2bc17f280d406e06f90a2997f06dc44c4cbd8ce619c433a8cbe978319c42878117178132a632d865f0316061c27b47cb89fe19cc3e585111952406c65e89e728a3175c4f54ca98a221434a1785d513b51f2e27f86730cea32cc80d89c50baa1f2c65349c59952144c4e2542f8a1a14444ee4cbd996617642ea8cbca3df044c8f74cbf997233242e98cbe997b14444f84cb38ce619d465e85d70bb232ca65ec6730cea32dc2ea8cbca0371ac480d53a99cea190a42ac8552751406e239901b228d4ee628889cea75319c433a894f1506144454d485589fe19cc42a93b90a22254c2ec85d512b24ea44aa53b989fe21543388a2d022e256a9d4c65b0cba0f0c2e3865f09e6112c27c81950d6218749d493b8a7b7) (ReplayFast.packedGroup 6 0x130c82e829d208218fc10d8e592b3a395422491791fee56cc7258e51030a06b415d88bb1c89418603682df030e406400e801f1cea418409f45b18b62566cac955d1aba2393aac5c62f2b15574613882c926e640628bcc44901d601b4048933b04de3944069915f04ba062c0c28e431cba0aec95191790e1a41c49ca95cea2f345e41e98e5aa2ef25b42d785ad1caa45dc73055cfa2a6391aae5c5a90c2639641358e4b04ca39341398e6100ce093497887a32b96185cae6c62f1cbd572e06880cd0d6a39742b585588c2709ac725808904ca39341398e6100ce0934070842b0c621bec37987570e2e184c30b85e70d6a395c72e85331c8a4a8cae4c30102b1571e0bf8067057624343b390b72172004c0f7490d801a003c486541d8c62507213ec43104f9571672195c385b23942390c72101d63872390c1ab0392170c72a8e5f0b52035405f804100f6486c36d86e11cae03c439087431c9a093c10e81d1050246fc319836f1cb210141fa526d821249b2ae0c3cb1cb541e683c807aa25344a42ac514b827a390a3cac24f043a1e548a590daa48f12fc2669246ab7f06040be8e4324163912adec7632b0e400c7f78e550b520edaaddc4ed1cb956e62158e58ab6f070c10c55b5860e4d8a847ce4f211e391aad9c06d01da034aad8c08904b21d9a230c0ad0162109c21284290856395472b8e5d1cc2024c47f8e7508c23932ad7d07903d956b605680b10ca203c42138425085210ac7268e551cae3974730846111fd4a761b8929cab57393cad4c2cd1c85569e3198e5eab4b065409f55a3876656862d78e5eab2303ac3288e1d29170104acf5247828a390a040c1b51c8e491c04054879c96391c7268243043a282a923c1c1037a392c0e480ed1c9a090c10e83cd1cbe168c8df8a0aa0bb0d8472745db830e41722d8c367084e25b42ed959d0b1e39340708633290e16bc72482732b220ec4a4584451cae231c92385b0a91703ac036915f01a6390c0c5948aab23163c02683670eca1d742d88e570eda1b8c3b587bf2b3e38742ed959d088a393431995910bb9567e06f807aab2316ac73085af1c9209cc038876d0dc642ac4b6842700d6038490895911c3a03ac069817703121d9c1298e50a90f521c1d9559d9c9e176c13493d79a724f5a2edd59b1cb60f6472983671cc21d142d592950c5a39343b591510f7e46fc2ed869b21d6393aacdc3af089e13fcaccc3dd2b2f015480c559581c218cc22f55939cb60f6472955918b52022c72b80891c9634e43a285af1cc239249e9938b205d563e10e8280ab1b0b34727558b8b5646fc94a9487a90e17721bcc66d0cca34e42d485ab06f23952ac4c93b2b0f0b24727538f81124e3aac2c5b5086a42ac85c83b3002e4d9aac1c0e12785316e2028c5aaaf7062c72e50a98a66395a812c0ab0b5a424c3988757204a179cabd8e56a04b25b48548435085610dc72a8e591cba01cc81281ad1c9609b488950258c5e16b4128902503d242e43a09581863a0a0aabfc26d04360852a60c25100d2078483381a7035a086ca608e4aa61316b443a9308aaf705dc852844f0ca2110403985ad254a392c849908b0db2516420295799ca648441e88e1ca14b55e48528e50aaf3060c0bd93a51cb9429672c87451caa0dd403985ad016205dc4b682511a7255e4722817902fa390c72e84ed0a5e23fc09f8143003e0ae45f781ed0e62230c3c283f7214955e62998e5d0302390c836d06d1c9d4b7672c85a904a221d43788427085610a472a8e6108c2397243ac003001e21d2230c5a90316111c03985c31c9209444b684612226034c72c80eb1c3a55d496e8e56aaeb022c21286f0a5bb0f0c0758447126e4b741f244619cbe170c72482510b5209bc7258089035a424c0f087310f0a062c22383c30ab2156c2b58e590c6610942308e572ad70fdca2c53cf82fe390c2768906a5bb0db44048d3925b9449e72192c1224d4e962998e44a5272d9472751d19cbe1d163a292930e8a095431880e127491d162d582550c62038421387410e7a1d14855876f0f0a4a541db8617214a117c1b2836b0a820fdc72b88091cb9461e21384351cb23984757934d08e2480a5b2c1772102041c0a18e4502f639441ae8b65257d432e07b90809873185c2a4879f0fa130c62888513194d309e613850f1861304e4c98319063a2da2600cc0118c60c8c61c4be397c62fac1978c1297c70ca41938be29883137c26a866e89cb1394275905897cb2f946204d439b22362c1ff8d3c91770814865935a916f22dc45d4b95a3c6495a578c13b0d2e13da4c9c31b063e0c5c578492ba79e264c18d89768523037c8c388c682b70a3c148956b0ce619c414785f702b60bbc49592e107b2454c1ed91550fb2350cabc95671bb210842c783ff14ed24ae147867102b60bbc3848d6d1256356c036849f098a130c6ea8ddd031647420adc671051e0bdc49586730cea0a3c2fb8d5b22a2361c0ad8ddb07b20f6c8aa8d432af2377c6ec84210b1e0ffc63989b7022e2e520adc92b1ab601b40ad849f097e243c32d86611ada0b8c26284c3031237546ee91d1888e4742495c15b125555061b39294a1f3112487c51c18ce6456a87cd53d0b8600dc1e3492b8cea2412148c671051e0bdcaba8231011a24ac338867505220a2414781732ae636cc8e08d6d2a820694ab7816f0312)) (q (ReplayFast.packedGroup 6 0x1c86ad1824d004e00b4019818d01a6574410c8e4b04b239440fc8721211d5746016824d004e568c01a801f006634e4a73849903f253162dd94c4ab470934013802d00660634724825f04a2095c7308e4d1c96568c10991330c49568e72482571c960934019821904be39842228e57089239541b5844b1cba095c725825d1ca202cc07b82f9060e39148eb87192156568a836c18102fa060c7218e4520da3942acec18d027d4a9e09f8e428eaf16b412f81e90e621e143ab92a6ab3710ac21a84311cb2395472b80930fc155ee12c8e4aaa7b10ac1308766a90710d42da83b2a613113c1ef50e1855a042ca4150c1ab2a397a842c18d20cf0d6c1a94fe784d243023e0c73121161db436c83b3001201f219cd1611c9d06fe044821d20cd06360c68e59037e10a4abd41bf831a39641bc8339037e39240bb87c1030a062470e8e451ca2021c12e86f086f3037c7f143398b5206fc72480cf019a397c2d686291cc106367f18e5f037e39240c381850312390c7228e510576063419c90e1203e001c36f807c831b06fc724818d030e390c0c58e5d031239447f383791ca93f9e15d85af099a421400b8fe6a547097c984418d815a062c72e84331caa063436c807f06f30f3c1bc418da1161c5405981bf1c924a8c2d4909303d207b472581a70026063472182bb031239420c6c177019a0634722948784324dc617c8158a5470624728957b015a02cc0df8e4902ee14fc2178e5711fe0f3c893818d24e942be06e8fe3810238723e8c255290d0ce60c381851c86423472241bf830e02040df41c1ab0e39420dfc1bf1cc2390c70e81c106711d5680f86df00fd06fe72180cd037e07dca9e82b91caa393c0c2818b031239149518e5d1ca21d5406541bf8176008480b8e1d2af606d47238041037a392c04481bf02ee02ec0c281891c8a0c4c7288e4f060209643e88fe31cb2037c809c4290f791f467258e471c9a090c10e8a008eab1c1c38790af0eda1d540d381b5037a391c7258205043608749758e4c8eab07e4a9e85a91caa10ccac54339831239440c58e5d030a3914066901303f207dc3e885a905723984846843704c21c349b887550f46037419c5013831239440c28e45037e06f48098e4aa72f1c5c0ac47d1819a07e4a9e8e5503ee0ae42d4817703163974219958d1c8613343e8501386264e5a3e8c1330e1e1db4ac54379830e4b020e0ce5f030e4b0472795930c0203348098e4906f2390c16681f703fa1f440e084e12879564e21a842b1caa56261e78e58a02716b480981871c85404e12f8177030a062c0c48e451cba394404382bb03da4254396873101ba1d4c3ab8339867239321bcc18b1cba10dc72781232582019cac480df1cb2397c1bc90130f9e42acac583cf1ca9562e26683b6ab13062472882610316397421b81851c8a021c0bb86fb0eae397c809c1891ca209840c58e5d0d6a10dc05d80cd06f2185c315862f202639321bcc0cf019a34e42d485ab03f2246476a8e55038231041bc55479276022472554878c5e0a0a9f0c3c91ca54dc607e808702ee033437a5177857207da812c07312da034c952827104ce392c7248e4d011206b48bb80dd204a4dc2953c25f0846111c21d84410c2e397472c8e5701be55d42a2845ea37f170c830c449078d3f560c98144987325b461c8e511faa56247254c3984a6098461c4fd5849e096c61cce4d1cc203d421f912a977b16bc9f048bb82fe56c23e8c1f7006605023d0c0f122bd1c26212836907d516c613984490c4502060408e550f82397c4b6806d0b62396cacd8e5907ae394c1b38e4f22a640648df8021003e458472184c50e121e840fc8ffd04ca3984ac58e4c8f4307d4a92911309ea2a52384d0190042397c0408e550b62396cacd8e5907ae454c8df87c1127647e40fd9525290d020604087c12b1a1c222a4c2732a8d020672f87c100da03ac0408e5d031625b422380d304e639848958e4d0c5e132472591531c8e090c1e8821d0c922842040ce4318721f442d487c12ba2394473086b502fe16c472d84c3117602043d0854881031f0497d8e4b1872398421b95d11ca21ad472f87a3010210ec2208e591cae18b495340818f461d543e092fb1c96022461c8e61086e574472886b504c205fc0338e5f12da03ac040912b03f6393415c862f222218541018bbd233930e63e080812a791f4673084370f82574472886b504c2390c0bf8e5f0b62396c26188bb0fa210ec72c862d18711f4621b87c12ba2394435a82611cbe25b4075912b1c9a18bc30b87d10f3e15262a4919c91771f04066808103f20f0c54e47c19c92397c07588bb1cc241847269151202e391c02a91bf0f8218b47ea919d87a23962830d0611caa397c3179153079a45e672391bf0f8122ee7248e5f117639348308e5522f2392c8a983cd07a2391c8df82431cb20874a4386330b4e17cc50850619cbe16c472d959b1cb20f5c72983670b5e0944075901722a600ec72391bf035246722d8ce5f07b6454c72c83d31c8e16c472a48bb9cbe22ec1ed8e5907a6567472a48bb84d239244b680eb2b2622ec1b0835f05be551c83048bbab260ae472d806d1cbe25b473a8e5d04d203ac14e90410c7e086c72c959d1caa11248bc8ff72b66457c7258e51030a390c0d68e45098622eaac9ce5b00da397c4b68e751cba09a407587091c86) (q (ReplayFast.packedGroup 6 0x3982098c0691c8603dc25f84d9258204c245ec5c51c9a0b7401a818d1a720f1c2d491f503da398439886310f0a44a219dc271067521a63d18e5100d2390c16e80f7006a009c0168135025a12fc04083c71c3a16a496083cb079e393c7298e591cbe3fdc021837908c2393438586331c921ef42e182c90c9222f23d1c0691c860b7407b8035004e05fc9a7812d097e0f1c2d480811c3a4b041e583cf1ca6396472f846100860de42e2870b1c9a392431985c30f7a1924434470b90ea42522e2c0691c86019c16e80f7006a1714134826504ce098c7308e491ca2392c0bf8089187a1d9c1bc8e59079e397c2d6935520e20f443868e1d25824802308c70b26a91716013802d031a1ce219dc0691c8600cc69c818102f239747228531021a17140fc4163805a06340b18e4d06763924308875181e244aa39bd59b1cc2170c0fc461984ca00cc8bb461182c6393419d8e4904ca01a4721817f0112019c16e80330846111c2208449016a1be472e8e571cc21d4c3d185e722221ad415c86190b5207fa19dc0691c8605fc044806705ba0aec19d8423088e112405a8e5d1cc21d4c888433b80d2390c15d81ad02c639340bf808900ce0b7407b8035004e00b40c68c3d0e6e1d443b382090676184473082690e7303c406941638e72058c7224c3da13242e409a918f26a91ce60348e4302fe03dc0ac80691c8605fc044806705ba1c6438d86dd213202d41898e490e7209cc730842b1cb20f24abc4903a422387239cc42300d2390c01a8027005a00cc0c680d30e72170c730842b0ca11ce60ff83c7057212fc9ad43138e3242e40d682fd8576079a034c035020e01a4730831305fa3954aa995d485fb0bf40348e6104e6392439c826f1c9606b416e95a103d11ce617e80691cc2041c72282751ca209bc72583010e7203dc397d3970e510c4e17e80691cc209cc724826f1c9606b413a8e51020e391416e85a92b921cbc0f4406985fa01a4726826304ca392c72489030e520c4c2d490928627240c39482fd00d239341328e4904c6392c0d6831326ce3952189c2fd00d239341328e49020e39141338e5104c6392c18081090626034401a83c7191e397472f86b50b5a30f2481c1071c8a0bf40348e4d04ce39441318e4b06021ce407b939680d30bf4068810b021200d40198d3900d239244818e550b8a0f1c09c81fa920701a472490af1206387472781071c8a042408582dd00660b3494981fa92070bf405e91cc80d342bc0348e5d086e240c7f14b65a15e16d49d795ce92071ce42eed2a31cbd01a685782dd003e00cc034842b086a563472c8e550b520f241e88e531c3a397c317921122f21b843a187bf050244842ee4069a15e3f8c39c8069020e391404382dd0ece0bf406880351206561472a490389da0f1c2d486f08e730bf406880bd020e391416e8027005a02ac058817d02f639747288eaf010209c47308e1d1c921ce44068e548e73063429ed0251cbd0bf6013802d031a240c72482fd01a614f47308b651cae03cc3d08e4d0e72429472f4739805a009c0c682fd01a6194429e8e610f423934318842b01aa1ce472889031c92041c7228087298214f473089032b4639227a6c081101a38725b2c3e7020e042c29d453d85fa1ce4728810b021200d469c93ad0c4a16a48fa8e550a7a395c7a686b28a7b00b4013818d05fa034c06a89031c920b7421680810d82387217ec10702160bf472a8447088214f217ec9031c92521c5b28e4b084601a40838e45010e0b7407b957b1cc2112c72e817d016a1c6c17e91d6aaf706b421181071c8a0b749b385b50e624e3c3b6817d2af639741b584431cad521e083810b06f2396421e84390a792d9639c8e51290e393c1658b64a90f108c4818e4900d2041c722808705ba02d438d80f70066521aabdc42307651ce639c871b020e39141908109006655ecae4c17b01ee5722aead27520c1554e27690608e731ce43ba81071c8a05ec4818e4900d2021c085810905ba009c016818d1a7202d421180d32aa63974aea8427084a395472b84ed23ea23faaeac739020e39140bd808705ba240c72480690eea02d40168027031a108cae9c65101a5554e21486508eeb009c016818d01aa0de4069843f1cb11ce60838e4502f60c8408480f7004e00b4019818d1cc21ce406a837901a6396421d84391caa395caa987750fd655eeabd8e4a8a9712fc276854b1cb9568e2d68e5eab1b04240838437086a10c472e8e551cae323c47f47399cc2041c722817b0642240c7248069010e042416e80f7006655ec72581ad06021ce410485e71cae422401a8027005a0634211842b07ea11bc72c473981ee1ce438d8158aaf70c3410c4903ab1a240a2e2c5bd0b8a19ba9b7c2f904314a4e69c94c51cc210d42d4808725261b1a810c03303f1240e01981f685bb568c126803303ee568c16e8e6104c20702390d02102690b76ad1824d01ee00cc39084490896111472a8e5d1cae240c0ff82b905ba390c26680cb2043408425242dd8066568c126890303fe34e4083810b05ba0b64728936f2af5240e39084491caa111472b836b08963974ad180b301ee00d400f8027005a34e42d483b30eca1c5c48182f929ce475ca62810f1c89240e39085a9088a395c2258e5d08923954ad1824d01ee00cc0c682191c960964728835512060ae4ae8d2151c85) (ReplayFast.packedGroup 6 0x58c16e80f7006611d437a817f1ca200cc61e4611889624da23ac1611cba0444722835b811642a21aac1611cba009c01691131cb1058e013802d031a03541bc80d3087a39620b0c03302c239241aa827122ee0584724835504e201a47218181021a395426681111c8a0b7407b8163216e0224ada8e4a82c700cc0b1435582c239240198e5106aa0d6c8578e4d04ca058e0b183b98b5207e21adce51021a395407b80691c860d54065909902c239240c084cd00ce0b7485b95b11c9609ac0a9435582c2392430c8e4d215e0ae40348e430302043429f81111c8a043c01981fb03ee4e64ae5416180d2390c0b082bb077239420b0c3551c9a043472a81611cc216d41ad80691c86060426682dd01ee058c48690b687730d54726810d1caa058473085b506b6063415c90671c9d0d6e0868e5500d2390c07b826304ce392c72882bb0c22032a0b0c3551c9a01a47218181021a395426681111c8a0b7407b818d04d21dd40a990b705720aec728835f02c20d2a0a9c1111c8a00cc04481531c9500462da801086ab42bc0348e430302043472a84cd05ba0c4ead0801082a705ac10c4011a44a00441dc4111821a39540348e4300ce0b74043817906b6393439790af0b5204448848e5c822311d4728802d06b6009c397811100d2054ca6a810d1caa0c4c2168e57230e1732189c4751ca20d6c7268313031a42bc0348e4302f2021c03382dd01ee1bcc38b873905724dc41aa4739810e044472480691c8605e41ad8e4d215e1cbc2d482dd212911d61ad84751c990d6e1ad8e61004e00b40c682690eea1ce41ad8e6100d2390c0bc8087021a395403382dd0846111422586fb1cae39743b687e88e5f0d6c73080691c8605e4043810d1caa019c16e8e4d215e1f9c37d876d0e5e11142258e571cba1fa61b584cd07611cbe0c6835b1cc20c4c01680270e5d1f9e189835b1cc2009c016818d08461cbe9af80d288eb0c4c85780330e5e11d459c936f1c951cbe0868e55004e00b40c68423084e574a189c35b1cc2044472480691c8605e416e80f704ea09bc7288e4b06020c4c0ac435b822239240348e4302f2043472a82dd0b6a10d41ad872f1c9a42bc84482bb11163942397c35b021a39540888e4900d2390c0bc80f704c6099c7258e5106020aec39787e886b7043472a81111c9216d40348e4301ee009c016818d191e2d9406a8379215e058c0698e591c9a0aec21e84391ca2393c72e8e5706b646443f34b65821a395421a81111c9216d40348e4302f2021c03382dd0df21bec838876d211242947268b6526ce387400b8007077204ac84850a580d2390c0888e492112393c15d8e51191e4212844c10d1caa10d40348e4302f20b7404380670df61db437c9071022239242da81ee991f043472a8435022239242da80691c8605e4043806705ba0ae40b186f90df641c43b681efa36207ba0b1c10d1caa01a472180f7004e00b40c680d506f2034c72c843d0872397490a8e56822300cc0b18111215e4edc726411182a6058c0888c8f04d609c472584751ca1323e0b190208223043472a8069006610d4730827303fe0ab424c8110987b561c0fb4b3980d2390c043817901ee0b74033908888eb01a4721808702f203dc16e806721d9058e034810d02a6058c13985bb006a007c013802d006634e424c8bef03ed058ea6a95570b8e19a4088413188763962086c0811c3a04c42d4810d057201a472182dd02c6392415d8e511c9e11d40558179024e39141ae928f1c9606b40f4908b117b1b6403f447580d2390c08681631c92393c15d8e5108ea04c42d482b905ba063444588bd20ce393245ec0811c3a11d409885a905ba42bc378c8750de1222e133826d1c9a392c857938e82c711d4098810d057201a472180670066170c86a893b03ee398472f8e4d1c9609c431790af1ca205fc0b192f106461d0c59c447588ea222c728447588ea387405881310b52043415c80691c8600cc15d8e4903ee184c8ce488b88ea38742118027005a063407580d304ea39841e895b888eb108c098810d057201a47218035003e009c0168033031a34e423a92c12b26393c730888b0b7e16e472482bb1ca209d41ae80d30696509cad6447588ea02b403f4475816201a472180f7004e1b64382812f097e11d42308e5888eb108c07b80b100d2390c36c8705025e12fc086818d079e396c72f84c31cba21a472688bd08ea156245ec6e10e861b6484580ad084604c40868027005a063406988bd1c92170c13884c91cc2394472587d10646058a45ec1310b5204340348e43004e063415d90931ca24a94725486980d2390c013802d031a46e407a8e5122560aec72447a380860a4485447558eaa04ba098c10d057201a47218e4f0262392415d91811ca117161838e4a826300cc0fd410d80d2390c03382dd01ee04342118447088210ec2248e5d1cae3964730818101160de437d90b70f0a130c72d83cb1ca6397c31688c6821b01a4086901f0dbe020470e81311c921714726870d25820f2c39bd2111ca51c36857807e8b8b00cc0c685c504ca1cda098c0811c3a043480f86df0e1a41c416e833b0262393405685c482630b74098807a8677483c098c00703cd04360348e43006a063469c87a31ca221a405580b1030205e472e8e45010204340878e1d0676392409883c7117a47d4328853d8a7a)))) (q (q (ReplayFast.packedGroup 6 0x1c403793dd026a1a5406482e482c307ac0a9c04120f1032606493d6826b393c08881350192421209ac0811c3a01c472480731caa01bc0b0818d1ca209740f686c1084e393c72c8361216904463798e6112da020470e818d060e058c72485cb04be044489a80d31c9604d413390931ca21cb4845879f0db201fc0a98e43258205fc15d95930e15058e18386f31cc225b40408e1d00d20634895842307823954aab83791cb210e421e8c391cae39740b187df1c8e1bd409e816082c7020470e836b252a1da43a9808b04ca34e415c84750d8e058416c81630c410de60408e1d12da01a469c83790dea391c3ef81b50d2a4a7472982ff00861c1e3b686e32b3d0c1e4b680811c3a06341838e490772099497b8e470df61bd472a87e107da396237dc0811c3a01a419c81608df341640fc46f581023874020842300d2063490d807b1cae1b6422187631cba0edcac595ab248d0c1e3798e6112da020470e818d04be044489a80d31c9604d413390931ca21cb4845879f0db20c1c72a84350d810c1e0408e1d00fe01ec02181531ca60f2c960411184be25b40408e1d031a034421181110d8239543f084470882396472e8e570c5a55d43ab817d030606b47228e511c960c1c96a81a91c8d04460408e1d00d206340b081110ed641c48d6813c8de725b40408e1d031a04341348e5901a60de42118449088a112c72a8e571cba4464045876b215641c4379921b0082391c97b8e49250a424c7288e4b25aa0c1c18193c68de706344b6810d1cb2020470e84451cae112472a91190eda1b8c3b590712156022c2258e5d08460de413486f31c921704acf80811c3a01a469c8005008601047298e470fbe06d494e82b905ae5742379c0811c3a06349428bbd1ca20ae41a9c35f06a5186602a90168bd356ec721454b80720db41ba8e53118e395a265c44504d256ca263c0692b390bfe213917e837f39842228e57089639741b5808b034e01ac1bc842300d206340f181b5037a391c725824f043a152c0df86f90ece2fdc319873b21564a5c1d883b30bd2491c26584c7099a1eec72182ff2b85152e23a95be89cb393431990af089211047308e5703f206d40de8e472166392a23ac181030657121f6c1331cba10a41bc92f71c8e01041f684490882398472b8e5f0c5a01ec14886e31ca61e1422f855d2b810fb6078818d268d04ce0c6844702660994078934682670fb42238d391c9a11d41e384bf09da139472192c10e1a1b6438281fb03f20ae4138813302fe394223ac379006e0d941b683751ca6395c21292fb1ffa392c73086312af90fb622383cb09b2394c1e388ff008600c472b8e5f077239343198290877306343a8435b80820d5606a807a85bb01a40c684bf098a390c16c814484db09448578069031a1b7485c807f06764b0415c813c83df113c85792dc83db390c0bf9126838304fc09e84d709c649620b1ce5106ae43ea0b0c1611c8625b48578e4d06f239640c68075026a1f8472a80d502c647640d290b51cba13d4266881d2001058e857905d1c9905868578e4d06f239640c692c120ba42d209ace1d215e39341bc8e59015a01a40c6826904ca098c7308e491c9616b484987310eda04d472a929522e21f041b384bf1ca604fc1ea92c0826b38748578e4d04ca39241348e610b5a098c72590930e5a1e7c1338e51026a054e034818d0a9604fa09ad0af1c9a0de472c818d1c86393c1b08135216a4b0209ad0af1c9a099472482671ca20aec1348e610b5a098c725909321161b64396901f015604b4002807c8223063406a83791cb225b48578e4d1fce39843f080d31caa10e494a836b1cad043607a8fe680d3043472a81111c8a01a4219842d21523972034c10d1caa0704724802d004e01a473081611cba39d472680811c3a5684419406980d2058472e810d1caa0704724816305ba3d32034c153038239240b08e5d022239140348e4305ba03dc2998e57011604d40f68e6104ea39440bf912483db04d40888e4502c239742998e5702a60704724810d1caa01a472182dd0b6a571c1f68e510bce09b4725413581a2054c0b08e5d00d2390c07b80ab06f242bc72c8e4d10d209a413181351cc2392c383877106a9054e0e08e4902c239740868e5502a60de485781631cb23934068886904d2098c7308e4b0b6a4d549c2835482a7043472a80691c86131472d84bf038239240b08e5d004e00b40a9817f1ca202042b486111c3a39840f691131cb2560c72692db06be4d820f6c0d1126d054e23a81c11c92054c15c81ed1ca2043472a95a1038239240888e4500d2390c03382dd00664e3c0f08e4b03520c1c818928f1c8e4b5410d835720d239320a9c10d1caa07040a98e4883db043472a80691c86070472482bb02a707b40a995a100d2390c16e80670ece42e485581c11c9204340f78e5483db058472e81111c8a0d6c0e08e4900d2390c03382dd0ece42e40f68e6104de44e472541ed821a395416e85b503d907060b08e5d038209ac72582731cc2022416e82651c9a42bc0348e4300ce09c4728817f0df61ddc1aac1111c8a043472a85330fd6395a0e0c355021a39540348e4301ee00cc81085a9076e1da480f81f705724d3c0e0435586aa058472e81111c8a043472a80691c860b7401986190252020470e85331cae0ee440046199fc601a472181611cba) (ReplayFast.packedGroup 6 0x1e0c0f08e590852157486041e181e600120a2ce4d0022392412884c7097e051436c8763211656840f4801707690516034818d027a020470e8e4d0022392426384bf000a035405c80b700d234e415c8697028a3974273835b00f6391c02181eb03764a74729414584a2020470e800508661944acf833b001247a439840c9800a0354189401180d20ce2002c0111caa07fc002844720da3972002c1ff028a39640088e5500e6001472480c9010238740c6826b1c8605fc0bc81811ca2391472e92a5011e3abc7258e610c62078409392c10ff615a48a141e18022395406480051c9207fc1358e4302fe39440c681791c8a023c03981811cba3abc73081451cb218c49528e4b03c2094485782090db21b84845874321260a04ac785a90436391c82f83c684d7078426342098102387438680c883c3082472881ff03c2004472a8073010238740c6826b1c8605e40c08e451cba023c757853c84d7051472c81e1002239540028e490192020470e84e109da396c72e855d04da1e0c860420983fe004472a817f030617a20ffc2091c9602440f080111caa01cc06480051c9209440408e1d215e01940c681ff0ece022c72b844101a609bc730826b0b5221d2135c0051c92568c431420983c203240028e4904a2020470e90af00ca02243b381ff8102387406480051c92051472c86dd03de394c0088e55079609b20f7c0432b3d05160f080111caa01cc06480051c9209440408e1d215e01940c6843b03de25b4069826f1c9602240ff87670dba05120ffc1ef00223954039843b031a25b406982751ca2060c0bd8e5d279e39120f7ce610022395421d81e101920014724825101023874857818d079e09b42ee8e5f0e821f3c31785ad204a1f4430b832b1ca107ae034818d027a0b1c72741e18022395403980c9000a392412880811c3a42bc0c6842303c207ac0f692c11ca24a9472581ef1cb207fc73083c91ca6010c87f86d91cbe422c2d6909283df07bc72e80c9000a392412890af010238740f081eb03da39440088e5500e610ac2128e611cae024c75741ff83de397406480051c92094485780811c3a07840f581ed1ca2004472a807312da3aba0f7c0c9000a392412890af010238740f081eb03da39440088e5500e606342148437085e39647308e5704ea42720f5c0111caa07ac72e84292b1107ae0088e5509b256240408e1d0162004472a80c9000a39242128e5703de23fa0f0c0111caa01cc0408e1d019200147248069031a04f409f82b909da39742148437085e39647308e57213a09bc725913921161b640a2d21127c10046034818d028a02c40084127857201a40c68127229505160408e1d019242bc0028e4904a205120dfc069031a12fc09492a6802300448d9801100de078421681bf1cad078606480051c9209448578312837f06fc72c818d213a03240028e4904a2020470e90af101a398472f826f0b5e392c849873121161db436c83b50012483a008c0c9000a392412880811c3a42bc00885a90d82427c2198e571cba14cc0ba40119c8603240028e4904a2020470e90af00ca07ac73085b5086a004443181e1212a1ebc003812b29ed07ae0df8e59019200147248251010238748578279031a397c2d78863213e408c72b8e5d03d6392c849908b0db201fc90892c107aa394a0f5d09727a600ac4908808837f03240028e4904a2020470e90af084e0516ad086c0818701943d787670f7a468c36c90b9000e01fc09581e6800b00141398e61019207ac72c8631085609ac725808904e2394412680c300e242bc0408e1d00d206340df8e47036a474472a81ff1cba04cc2d483c303ea0514721817f0c2507fe0408e1d00ca01a40c190130f5e00ec3bf854a83d7001406482731cc2573412682731cc209ac72582711ca207ac85780811c3a01a40c681ff04121b6439e807f0506393c1ab90b522c24b02104c089215e020470e80650e661d643b787af0c2a060c0bd83311cba39141048533002e1fcc72b41ff849a09cc730826b1c9609c472881eb0102387421a8431086e395472b8e5d0792394c90886d9238e4e920f5c0811c3a42bc044806500d2179c72b8c5b1ca6010c03d86d90dc21d0cae682810436080c72791611c8605fc3d78435086e395472e94590ad611b404f8a58837f02240328041043a06ac03d86d90dc21ccc3a1929721b607ac13f83250c0e1eba002c071031a001472c909d1cae07fc0df8e5483ff001472c8071031a10ec0ff41bf800a3964038818d037e397421e81ff92da034a0dfc0051cb201c472f80c9010238740c6896d01a610fc73085ab04aa41b484f400580e2032413c80811c3a063472f896d01a60a142728e550e8a39840df844b088a07fc72e8e57057211d4ad584cd0e4212940028706850b397c14283c11ca90a162d48423010238740648633215e06343a28e61088a395c88c876b21561d0c3c195950ab606941ab91cb050a392c10d902e83d7093cac740c99c9a032472f41d180860a420b1c93b0fbe092209ac36b101d04c60d480412b3e074439286e08193020470e8069031a25b406485a9026a39241dc92f70df6391c02081311caa16ac730807b088a112c36c8e571cba1d8c2528e4f099a56a4923413184ca020470e83ed026104d6064896d031a16b42d78e611caa0446134917481930444430811100e6)) (q (ReplayFast.packedGroup 6 0x1e56156928a8eef007c99b477581ba486a012c01d00491dbe33c8bd68eaf0e849cd47518556531a3a2c05d209d1cf60bc8eb48e77088476247398cca4f6239bc1830d6a4c7239ac11f023a2822399c27103f91cc61c3850d24c51cbe29f93fa8e171504413432386461c2a040c0810d651cb6095871a8e4b09cc9fc472187ca464c1f1471f8a5249c238dc32f054e1b42275c57f207e13ac2e3470d8a1e1582275c27309d51c2e15382be8e0f1a4c1e194448df7405443e874e8df310fc00746f58a162c02379d00f0a691bae3758d0f0c1e3452375c6050c12342a36fcd131a32180c68b46cb8d2613e2363d10702791b062ab92c68cab11cc2964651994a14444ec46178c12063230ad3a90c95184e07881a48c0f13e407f8bc28bd30b8c17282710df117761a68f8e8b9f0c6c4af45c5884e11722d2c04907162c9c04c45638a264142198c06b0661152e03485c88a7b141c9c8453183b207742fb90f489d7112c31244e5862e2962263c31714a511d695e8a1288c34d4c1ef441d88964eb21f6c39d21750ee63028b30876b0c0439a43798b1e01f49bc838e835f03ec0d7435bab3e109c941435580ba01640ba433ba42e129219cc5f723e10cc6aa084350d950cae341927929010c963d987470caa164a189d46f25120cf408392fb05d10c1e2fb941885bb0e1c2c842cf8afe2c62148c58517bd0a161e1903e850317f4125426d8bee192a0f6d34503da14442898c9a84d7024c038827328e108dea1789c48413024c22192d883db4d140f68cd283ff11ac21041eda68a143c65141e783ce278c4e4850113ad07aea7f81eb1d26053471141eb8296052471041e783ce2cd44e041e78a1a4c2a0f2c9b1136a14344de41e18cca19b417141bf84aa443a0dec28f06c506362e985730fb904ce15480b8825b17ec2d241278e02046a065c31717410326281945a81870c645b840b9a49a2ea45e69508815f065c2ac40818bfa027a03bc5fd083901a6335866305c1004621481830f5d003e13a92de801310a406d83fb02ae1c7c38d87770dd60fa40048098801b1024933802328bd001602d8e768007000c00280f11c9a094c728824f1c96095473082511c9202cc0088e43001a395400786d92b7a12fc16e84cd1cb6184472e400f800a03c4726800304a639441288e492b22423a006c00304a639441278e4b04aa39841288e492b0e400a001c011000a035405c80811c3a000c0068e5500d2194423084290856003c72e8e611c9213640f68e4f2a863942034c003057201a472481ff085239740068e5501620044721800501aa02e40408e1d08c241f426c92c080d30014328800f801a39540408e1d085210ac72e8e610b8604ca006c005084e1942001c00d1c92000c72782c922f500360018e4f06ba020470e818d001a391c0d4800501aa02f400180690db2422c0f382b9001e1ccc0f08e4d0f2a392c0f480111c8601dc94781e502f23912007c00d1c8e06a403486d92116079c7278003000a03540408e1d00ca049c3d7835d001d01a60068e4701023874020812c801b001405c80811c3a01a40068651015e1b640f78e5301861cc485c876d019202240458e4b197e395a064c0811c3a0014008865103de394c96080d500ca1d9c0df83cb1caa4684acf40c3800a004472180811c3a003432880af0db207bc72980c32582079c093812b01920f2c72a40c381023874003959e815f000c0408e1d0022390c0068e4f06ba001406a80651a72422c00787af024e05e40f391391c8a069c7259031046e1aca007c089010e003c7258e452756079a006c003001a0d74727400d83c2393400180111c86001405e80811c3a063403b800d02f206047228e5d0ca202bc36c908b01863954ac18e6111060ae41a891390b89030e00280111c8619440c08e5d02f2391405f80b9016e020470e80691a7214c40618e532b4e1e8a061c06106da00e40d381bb03d213ac2d49192815f001406a808100fe3872006c00d000901de0088e43000a03540408e1d0112021c0578e4b1c8a4eac83e400d81aa020470e806520c9000e002826b000a03540408e1d00ca00447218e5102fe00343b390b90f5e1b640018e4905760cea001c0030102387403b80411c8e06d400280bd03ed01de0088e431ca205fc0408e1d00ca001406a800d0f5e1b64136400d800600447218e51001a392415d8844801b551c001ce51018639240f582091ca601a40448e4b037a022c72b80050172226472380871c8a003400182b90022390c0bf80d50102387403b92c104da1b6438283cb1caa032c2998e5c84db020470e812d86aa001203bc12d20f601da104c005041209ae0788e4c841307ac0458e570112392c0028651000a035410486e10dc61d0c3c28e5f0c66117414083f70436158a104c081120507ae0088e4302fe001406a80811c3a01943d786d903c207ac39b8e4c83ff194400241eb8022390c0bf80811c3a001406a80b9016e01a469c8e4f058a0b3c0f58e4700821ef20f5c1b5253907860788004818700447218e5102fe001406a80811c3a030c2e741458dbe428a061c2b90022390c728817f000a03540408e1d258219440788e4d028a394c1e58e550186000c00791df241d051602181ef0f7a1b64007908b03cd004600280f1098e051472a84ed1cba138472d80811c3a39340088e4904da) (q (ReplayFast.packedGroup 6 0x4fca7eec5410a0e3042496c92d1f61146628c91e08da304ac3684f4d83923d327eac1c3042d185646586149f0f0ce404f4f4d87024b3a797c18702853ca612282491dd3039c14e4cc98376507a36ad27f0daa14f200dc01b19911de600d877899c7006c6714c518036314224cc01b093107b600d81ec8e8b006c3a24b0180362c02509c01b1425257e00d895e8e6b006c39a46f980361be230ac01b0c29082600d82089413006c5044ee180364272002c01b0009226600d8898821b006c086400f8036003a5cac01b17293b7600d954c97df006c5f74ec5803648fa75ac01b289d22d600d88b49d5f006c9ed4ea98036425a751c01b2a0d1f2e00d87ca9d43006ca9b4e938036543a40ac01b1029208600d88209ceb006c73a4e778036525a3cfc01b0f3d39c600d8e769cc3006ca3a4ae580362b9272fc01b22cd397600d91e288df006c2374e5b8036539a72cc01b29e1395e00d91e49cab006c99d4e53803644d2727c01b25b5392e00d92a49c8b006c7fb4e43803644ca591c01b2445235600d92389197006c889489780363aba435c01b2299219e00d903a81a7006c06948618036400201cc01b0071217600d8ff090a7006c7fa484ba7160572423c90705c5210e803819a907b14e424b945e90731dcc31a480b859623523dcc65305b91dee2fe919e8e730acc3f2464f870e1cc4326864f0f721642376d49b26d5081628882048cef17f40538248840b526ca1840c791962ea2039c66d175101c600d877b249a083424c4047808e08940d580970dda0812037c35f0c4101b6078937480c707cc591402b81fe04fa014d26d027d006e42581a30036410c063402786ce0e2a00dce4b018e392c01480270036391409040299c9600a4031883d108e0bca014c85d10d6031c014880b0a2600ac28d8853109601cc038806f06be0b7c421867f202222e43f7853f0f12018c41e84fd08fa4112015c84b00de01b41b081ea805300a4227884b00de01b4013801b005621ac405867703d604840d188968cef20f4405884b09fe390c42981a3022e490c42e402b805220f4179802b0ada018c423402b9c961ce40634029907a21ac425807300da00ac00d802910720f8c1ef83071c86219c429867703ba0a041d6467789fe393c3c787f70d424d0c33b937710c1211e729884690730c7c41c4e4f89fe0e04255811710151ce634b884b00e601c403784f90cda393c39c4e53909601c403782a9067a0ba2728d25f03b1393e1ae82e89c9b15ac1f14e4b8346212a724d08b0db2483a723c5fb23e120ce2168832912f225c0634281814e0a02055c0ab21fd391628d88969c87146c29280c69c7b12cc8254e278ae654ba711c6030c6938861c0924a9c3b15cc2e985909a73017c98643098cde0c247544aeb8cd6199c33685cd15d6555a68ac5f9074e4e7a689c10f2a35343e3018c01980218d2685c583036a1682683c3fb0fad33ce358864299c7023c9f34cd987fe01241b382ff29920e32669c435076d1c262f3870899933fc425d41eda79a47520f3c1ed03cd2afe3018abe997f32fc76e842f1dc132fe219842d1dd1314633784998932125c01c492d9f7a18c47bb41db8a1a2a32082c053202e02f49778105036a076c2dd8b1e83b731444968053202e02f40ed92ee98a3014c80b80bd25de04140da85bd163d30f6628831b174d2456281850d1525076e0da93cb03b9041602981b503ba041402980b7202d04162ce810504e64fe40da805300da257c1cb82731879041602981b5125a041448a81f8820b1a5408283d9079a014c9e58cbf0b8e076c2fe86690b0a12dc1d64105925a332408282ad036a014c80b80bd19a64bba664c053202e014c0da806d016e3322669d29903b933268f281dc997f32fc029915a997f4f2c1e69334853703c41af829a997b062c2b74ca180b2077212bcca119e6338c2808cc8840f339c66c85411a0906b60d68257040d1d560a58754996701ec3f0803f0005326e334943b191f516429a4c3d80e200e40fc81f709324a6261cc44507e91de60488778985b021c88f4c1381ba3a8c9084c0187f217aa5f1cff31ff6510a5efc055075921667df88591e812f5e0018ea504423a9a5dec42b28392dc67f4862f1f0d2d966898d190ba6341a59ccccd0a1e33da59ace711e5e08847944a458112093c3b346eb947629142868a368dbf1bac36f4b31900244dc2524b018bf62c04a4e91e4964f0e1ca3382dc9633199c33585c89603167c91f81d50b4d284ea4e946493b307841388738876b03741da49c582f605e476c49c1a8da2de24dac66b0bd1257e33582ad28c924362889484920733cc2878cc8918f097412c8f26912f018c71e488b97c6300243ec1091fa921d633586670cda070c9b190490b9121a65d783171859218e18d8a288df303cc37c4313855a0c4a17ec25d05f9209e3419480903b0364750407f81ba01fa407c18b23b11dde01987768337162c0cd415d8b160572406c52524e11c760bd871c900310b47ee470987f21c223fec42723691fce11894f285231a4c14845b18b8616c2265c09309951fae10d8c128fd332cc65e47e781ae389a3f0c03d20b51f7613387fc878b1a4c1e247d18872225a3e7c44525d115ee0a4857a89b7130426d44c980e21322012c03100491dbe34d876e8f7717dc9ff47a3891243923cfc4912411) (ReplayFast.packedGroup 6 0x9f49e0896d02da3ff2057c69b05ee3fd413e82910cea0a5405786490972099c31044b98d363fd413e829105ee0a5405786950a9616f4aab85c705c619a43d08907032a14949d840af8d2a25b42398467015e211c2ac81f309160654a6582e30b8e0ab41de83cf20f50a567fa84b901a202fc233829489731a6c7fa827d05220bdc4b68915097207d461588d516323fd4324896d21120d42615c9151fea09f434d829105ee12e40fa896d0f2a2c660c793c089731a544b685c90b962c64334858705ca241c0c9813f01fe12e4324909921b912e69a083c90971245634d8ff504fa0a4417b869512da152c0fa88d50b7a555c2e382e3120e1cd448945bd8d360bdc2a5827d12da0ef42de86950d363fd414882f71229301e33a885d17dd2e961d183e500a212f248ac67520620b8c0c380288a971a542a542918912146c17b93330522187483342918912146c99983c30d960a4483848f1a12e113c239844d182240ac5544875820a0f7a3cac46708ee034a2cad0af0c91113648a844c89931654653444d9506141c54242d7862a2db213ecff5099209f48098cd50f2a09f429f83c3089a19b415482d72aae1b2c30084ff182230622ddc5f7194111361e1879504fa404c34a8ff510ea11342e385bb03ea1a5434d896d05ee0b8c24888f1215d16ee0fa896d0276139c26e80d3215e03b4a93444d84fa25b43ca81f51fea21d42dd8649089a404c34a869b05ee0b8c478d089297121d63ca81f504fa1a547fa869b12da11dc069813b032e437a3cac27d20261a6c3ca80af108f15640ca8ba48f2b3fd434a869b12da0f0c2e5949f27ba18742ab80d308ee2c34226c3c312da04e426e9455141109f680986951fea1a6c226852d04fa119c30d83c120761e842e344d387ca4554210427d889a425c809869b03ce1a843f687930a5a0bdc7dc827d1f6210a46ed85a912da1e5426982a910ea0b5c1698f5d1da63e3c044825902fe211c87c83e328aa3e9c8aa8e5d1cfa0d948564847a7023062269cff50f4207cc6ed869512da134c87c945518a1134e34a8ddb1fea1e84337847d12da171c32483af1c8a134a3d0c5bd0b760f8ca2a8c890c911e56809869b089a14b417b81e71bb63fd434a87a10b921e5430e8fe30552327c16f8187180d1e8634a86690cd60b9448385368de30d1c83244d3a12e1a5417193810246134c54e427d9fea113484b90130d36079c35087f70f5a14b417b8fb908ee11b422786950c5625b43d0827d0de207d49b180d31eba211c87c8fa711e20b5c1698ed31f1e133454e8a63064e159461548f18d36079c29682f71bb619bc802883c908f3ef42e394591f5e179c60a8a288de311dc23686950b5225b42e4949f1e7a187431f83d128b2034c7bb8e351f5e05dc06e8251085e1bc213ec5a90cd61614a2f8faf085e09f49b185bd0b763d747d38fbd04b6179c4788e9084fb1a542d482e105ca3cf4483819322d63bfc86e92491f7a05f47bb827d1eb91e8634a87a103ea211c832c34901a51e8615482e105ca0d1c8ed444d9fea1134264c0d1017e119c30d8294889b0f0c34a84c9089a19b416b84fc889b13240f98ff5089a41942dd81f507864214852849103ea1a544b684fd0f4242bea6290a98d62192a852c4ff0c021a6c17b8ff512da11dc069813b24ae0c84851cc17183142161e1896d266613d432f813b03da42940695065899207d47fa83c30d2a25b4a1e8669210a33d406984770f421922264c3c327ba527ca1d84ff20c911361e184c908ce186c22644c9899213fc15483c30d2a1a6c17b9065214642a416c849109f942a60fa82a90d2a25b492b813b09ae034ca6284770d62192c0ad8806a14707d41e1869512da50f4334908519ea0b6406984770c92390c40350658d360bdc34a85cb05c2180419090a289930aa41e1896d266613d4a1d865f0276419416c830b03e613240f690a588ee515284bc679212d427618d8a20a0273fd4809861d0c364272851cc17213f28bc18d8a70a13b25b446a50999c86530a809cff508e61924679901303ea188284bc67d1539404e7fa869b05ee11cc3248cf30d2a1724034901300dd42562ac9091832214ea423c2a9108d32861228ca1048d423e9b083f4a107056c84150898692390c04f50858cd216f427e507d863628ba833c675091241f417b9066a0fb170c2dd86cb05ae4cfa833c96d20ce065c1a892650e6a52ea148c1f3052212244b6813920f741b401c50718b962c649e2506da1a212da833c69505c20b7c27693dca0cb19a4274949ea0bb1d1425d497d80c20f7a4bdc97d12f6142c5cf497d8a0614444be46518ca2272e281850b139540ee30d83c10b953fd67fa85d920761a6c94383171782296282dc3e71751413e225826901a540ee7fa85d9201f1a6c8078a6ca06319b472e902587464902668d02519a2142c4f050258a26141c4ea5023872a4c82810c50b0a06270a809c69504ce09a42a550038a4a400c1ca924a908f211c186500f86364a1a801c5250cea122c7fe8751023e397a800c96d0cea4fbc57683a3072a1cd47304ffd8cea122c3a884bb07460e6c1ca87770071224e2a093130f12224a7fdc11d00713fd67fa869b14a60c5c9434ff794a60c54533401b823a006a7facbc10d364a1c7f9c31b14cd3fc662f927318c53f9e34a85c9293e0f043124fe38f2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12e42bf83a10b4613ac34a867307be0f041de88470b922d1c33682ad14b9211e05784b9074220ac1ef83bd0afe168c4b681f3295e301a25cc4d3015e2cfc1d284b9202e0f3442344b9815e19cc269857f105613ac4b68b3f074a0e5c72e869b0a5a0f8c1e084b90d2a17245a3c69529f63bc40149368897302bc3398b3f074a25b42bf83971cba1a5425c4b3f815e134c41584eb0afe1a5434d85a30a5a0f9458cc053202e041490185c889d715fc34a896d078640fc0f988751cae13aca10487590ea168a52ec67312da4172502c4e903c127f6154816a90cf15fc34a8d0b00c6112481f4847a4064f2a415c0af1056134ca1c883b81e611ea415c43b087e4f2a23cca4d063228121d5c01f075611e41cc867312da167c334866320b91f0e034819305c91e86286850318f91c464b68e571d8a167a36bc96d02d62c04360c0350eed1ad6532831b144518f65a3831f17a516ee09c82e88b4316845428513129916862868b4e8b2b160c0fc80688ac72dfc2a5c31516dd13f6132824489a7497c05744b983e63142172c66b05c911e64b685a70b420eac76242e58cc60b920dec96d29a60c1c37c81bc85cb0b941718d0b277d0f1681c8cec85a740849dc8c9c852b0c6c5c24277872a397a057c0af052a09dc5338ff505a611cc1e2938b208d09de0578ff505a611cc23c82950baa25541e2884b09fe142c2b7854d04ed0f1667990a902b644c2169c0af05a62a7c1e2829308f24db41908b9b0f8654d454a42d3815e0a4c1e284790baa2ec44aa85630fda3fe49b683210f8654d41694479852a02bc234cff70baa29521e2c39f0baa2ec42898954873f254c2898a9e868b0d1454f854115290d165d8854104ed0cf61a28bb1067a40aa1a2ca9f20561434543433d8baa2ec42868a88852b068c19e8295015e18041cf844b088a481c1a2439fa2ae4a2219ecff5052a534c04f429385262aca14acff5052a11cc19e4345868a2ec41498fdd04ed0d165598a951fba2a7a14acff5067a0a547fa863b0c7e11b40b581991d5216ec123803702de517c835433d860e05aa169cbb10526431413b42959fea534c0b542938baa2aea13bc5d5152d085e24886c082d308dc2ea81519862254a057c0af034602bc7fa81510a960c1c04f41519fea05442368ff502a217d4057864b0c860a4c30d8291068a1bfc330816902764da42e184fc82d302bc7fa830702a217d4321861b0c960a4c14894bd068a076434d827682a302bc0cc8ff5015e05442338477042e17dc148415182a205a41e1900128821ddc825890507bd05a60a8869b02d214b414a916321b20f9214ad04b120a0f920b4c1511fea1a544b681690ab2186c1e087350b8d05a67fa80af02a21a544b6848b213648f409f94590e6a47c42e3949f0c7a0b4c35a41519fea05442368168852325b443393bd01a505a67fa81510bea02bc4b690e90c96190c149861b01a606740578ff502a217d4874864b052625b4321861b01a60a440b4946e852302bc7fa81510bea192c149869b09720c1c32181d90c3643a44b680d3068a09dc1e184fc84ef1a544b6852d124e0ef487c84d3073e397414a82e9026e00e20a8c0af0d2a3fd40a8827705520cf4a3792890b2a11e42348291205e0ba448383c528be47fa2cac27702a202bc7fa854b8a96027a148c96d29a618740ce80d284ef3fd405781510a96066410bc96d0522119c34a879510ce3abc0fa82770b92161c10b454b92da534c0cc8eae89fb12442ab8cf482a302bc0d1815082d71b5c18b831f140105462ca8ff5015e0c1c34a815109fa51bc944816b205e33ac42344fd9fea02bc27e81510b2a0f941e09155060e25b407590170042085c0ba81990a96338a27ec1510b2a0f720a8c5951fea02bc25c869b12da14b41e1849107be054426e85550aae219c32486b501d6225a0a8c69b097214b42488695078613f4091859507be455403a84ff1fea02bc18385a90c56481c80c802310760fd4211861b2076190c16c82cd02a11b5e50c831913f9054636b81d908021c442c781510cf22cfa388cf0d1e223c5478c8f0f1cd6060c13083672159054635087f70e22054441546d79f3a39e47cb8fa11eb23e247cc808500d6096406d87368b2b02bc0d185948b7b297418b8a2e8b2b16542de86d707865664a9346d78dae249c1e08cd48daf02ec36b45bd8b2a16f41e1947a8b7b165425c80af12da16f41e087a1068a0d0c48ac19f01a5211ea37816926951e8625c85950b7a0f043d0945922c6243c34a82e90cda14d23d0cff5015e51644b690f90c92219c0af85388b7b0f8c5ef849706de14d22cac69b097214b424883cb22c63fd4057896d0b7a43dc2aa855710ce1ad4169835d27bd0b4e16985948d6b4cbc1b182c50b2916f67fa80af0d3612e42968491097e0f641e583070d2a16a427e920706de0fd41d6861b207600ec16c82cd15d23e342de87a10d6a3eb41618e3a8f433e2c1618e308b7b38dc1618fa88a97219c1a181f50c3a09da14ac587052912e64b68ffc852b07cc031900d038d09f634a827c85230d141a1879484fb0b8417181f5026e4d22057c69b1fea09f4148896d015e186c14a854b032e09f47fa80af0d360a4414a896d0c36152c0ca82f70d2a12e416f82e321f225b48188ffd072a434c1ef454ba006156225ccff504fa02bc31d91f0852b) (ReplayFast.packedGroup 6 0x7e45d88511022e043c2b8861f0fba08dc24a876f0d421fbc3c487c5097207240f685ed04020e7494489190b4d12e635087ef0f121d1ca1b82b6892b147c7de831383460bda11bc2370fb9043e26980630bd207e45d881170a2202bc087876f092a17ec42383210625125635087ef0f12167c1cec38109550c4e9b6816a821f02bc0878673267d08de89786050f8507e654485d7151907b60fc85e883af2a342818a98821f02bc4b682ab055224644af406383d6134c057896d0d2a15fc08780630bf6167482f8b1916c607b402c8e5d03ae07cc16441ed83d602bc08780630b3a134c34a857f16322d8c2fd81ed13fa08dc164c57f0d2a19cc81f85c907822d1a11bc0af00c617ec4fe82c9205e2cfa0f6c1eb015e043c031859d09a61a542bf8b1916c617ec91092b70ce607b494c8fe303ea08dc92d81752892241c0f0423783d602bc08780630b3a134c34a857f16322d8c05780630bf61a542bf8673046e3f8a0f6c0af00c617ec4fe40638d2a043c057933500c219cc4b683971cba15fc2698063293a31420cec3171499018e99a80610afe1a5433981d71a16018c433903f07862d1a087c0af0afe1a540f586730d3625b4a92926b021e0bdc16783971cba07b41ae819d00524da411bd02f14b907b62bf86950ce625b41e181ed03e640fa087c0af2a4a15fc93584d30ce625b4167839717de397411b8e57021e530c0b542e5971628aa11bc69503e6018c7f3827505c107ae26984b9176207ac289951483d702bc0f58237062604141d0955905ca1652189c0af046e0e840f585a30cd2436425d423783d60c4c02984d3097208dc057901722a202f405f80ef0c4e12541ce83d90b3616ec2eb8b711542115453c459b92da07ac1898053015e12541cb859b0ce6398224ac1eb0626014c80b80bd22a2455408284d3097208dc0578847064221bc48c943f048e05aa0fcc31b03f10c4e18981eb09a612e424a83d907ae02bc1d28237202e03b430f8fbd125a44ba2f4ca270bae28aa0f5c4d3097202bc0f584ff046e0e842f4955922fa00dc64445e98b4619a425a423783b6175c11b41db83b62a920fcca5514d907ae05781eb074217a40fc82e524c1165605784d309720e8442383210b2a167c25d86650cda0ba4483830d1231165605783a127390b9602e80af0972134c4b6884706420b942cf85fb20be43bc72e8b3e85cb19ac3318b4f1d8907e626984b903f21a6c17b92fb25120b920fcc5e9015e134c25c81eb074255642ca81f9015e12e426983a12ab220ac3889055097520ae26984b90e2254ec16f41f9836a32245ca81f88b2b55442ca8d148bd302bc26984b903d60e842d186690cd6198c25d95590b2a17a4388953b05d117a62d185810cd219cc4158ed507be03441e345958cc619ac33486730bd203fc09f80cd032616525d8c9550bae256252ac5d714d116ee5528a2b12b2301c54642e589ca175c52a41eb85ca07ac25c80af12da16ec5d8809f10de52740ea83971ced2ec6269871090df0aa4057896d013e17eca4e81d50b3e3224437866305d116ee26984b90fba0b94057896d17620e941cb859b0b3a397460b87110d2e07ac057896d02d616ec5094c17982e2a145418a9128563f7260bca550bae2a945158959180f1b5454c4bb189a612e438884b905ca07ac34d80af12da24642cf866b0cc61604174816b03aa2ec476247dd8fba2af25cac0d109d647b25a7c0ff05d11c46190884685cb0b94189c69b05ee02bc25c8b4f172a0e9404f85fb293a49ac388866306252e562d385fb013d2d3e0578a058ce61acc48cc5fb02d5211e4238c17225e18143eec5d715691f0e2eb8aba85cb12e40578495074a1f0c04f85fb293a49ac388866905ca04e409947c383d612e40578495072e25b41d28e5d123219cc0b585fb24d619a433187c30fba437492482448fbb0d0cadb87dd04892466057806905c20b7c9358697120e0c340b54495815e169c2fd8bde83d712e405786730d3625b40f58b4f036a07e406889190b36395c24a8c2a9233281425c891925f62d3c0da81f901a24efc97b81eb07ca0f7c25c80af19120f1c26a84d9180e323a272c4e51455281625c8b4f036a4efc34d80af03d631f425c8b4f036a07e406893bf03d60f941ef84b9015e19cc4b68c89078e1a5c50284e10bd22e5415481d502d5322601a802320be17ec3884b4f969e02bc25c92fb0d360bdc944816b0bf6527427ec4fd03f12d3e05784b9169e4efca4e8bdf813e05aa5a7c0af097207ac97d869b12da2f7c1d283971cba2d3c63ec96d074a0e5c72e81f91cae0344615813924ad30ae296872097bf0f941ef85a30a5a1384a6541eb89724bec26981eb12320b245ef92f725de13ac603d32d167d2f7e16484b912324bec26980af07da13ac0fc8b4fa93a2cfa0f5c4d3097202bc5a7839d09d607e42c181b5169e134c25c83d512da02bc1d283971cba0e7497d926b24ce2f7c7368c07277e0b64019904b03d62502603c30b06c645147c74bdf84ca2f4e07a8298969f12e426980af0d3625b441581b503f202f4068847b0bf255444af858105ca2d3c5d8c13929512d3e05784b9036a4efc97d896d1d8a075459fc30b02d52976944816a908f2aec2eb8ac290570fb42d1858303f213ae05e80d108f512e626980af0d2a15fc25c83a10b462c6405784d31056)) (q (ReplayFast.packedGroup 6 0x2dfc5bd80c916f9129e15a8a61094e298a410c82118ad09762ba874d0cfe0a8c5a888ed04ba298a43ec6051642502ca6e87cd8f9a18d21c7c38f28862f7241ec2a716d1165609a867f0d3a1fbc3e287890e8e269c24d8b830546045c15b85951fee072482283812596124410b888d02ca2ea4329822910125104a714833968615d4a5a882b83920e0411445638f8a04d45a18575296a526c0e48381172208a40ae85629043313443b8b82903326041918b72818b034406241b181ae06c2038d32b00e1193e286864e8e77035c39d480f8cd214da14dc26705351f2e079880e8f3b0b5443e477780d6468a3b7c065253d0de602083788e5309545de46d7811a3b72062c0c510411b560be879c8bd3010c19d41af829a06ba004c17d00111776a778e768b4f03945ba425992da1f2a0d9c2590365168618a89768b3b0c7c570454d82ba17b2114c6770452481225ccbcb16c22f1c24a8b8287574b44514439d873a2c0c18c8c0e873b0c7418a8af28733017c1d6425d890e097215fc12b1fb20afa0fcc605172d07b64458ff0826b04d41ce81ed293a17ec2a685e9073212e419e867f03f20eac4ac44b98bd2018c2eb8a3f0cfe2a245d883ab822e144425c8b150b390e664b683a107320eac00d80388b3b168419e81f90b3a25622d0c0630bae28fc5d88a890b3b19fc28890568a9b0e740f685fb12da15322c3cba7062e30920f6c86f073a04d44b681ed0afb280ca7e41ed8bf607b42a6c57f28724cd450983970eed134e3378ced1a250a5614a94bf17090e761ce81a3026a134c80744fd93560c6c4c244d3873a04d434d85d9250e0c6c0d18a66890b14941aa86f4873f41345f5439d826a0e7419e839d090902be04f80ae873b04d434d8aab0cfe04d434d9287062e0e7c4ac8aa50a260e7454c86d5151a13f452c439d8cfe018c3038a8d073a2aba1cfc69b026a4a1c18b867f0bb22a7c4a9839f14a6134c54a86d5150e13f627e93fa89a717644a990110fda3fe418b8a53155a134c55944fd8a7e4322057c0af0b39134e965853f163512162ec806314790e4e289895285831814413425d8e9a04ac15f82c1035209740f487290d8615f424286cc86ff16141de8393092e0dfa1a6c51f069912563028be2891f26c42858c6e88d334142ea8d10889b24bc9178924871f4bb451443558282235c24784b6869b12442a69332868b40f4511401980321d841c74285aa5a0a14136c27304d90cf60318a42855f181467e4293878652742bf952b050909b621f8624845f0e84a8f416784a2232209ac469067211a409a846d02ce056c8e2416784da11a209ac4690bee04d40ad86b2826b11a4136846900c61a6c269847308d225b41498b01006a119c1fa80630d360bbc15781350b4211a44b68b010c02018c233847708d225b460193ad02ce1a843f68ff909fa306209ac96d08d2119c1498b0106aa00d41fa80630d360bbc23982af293a07ec2d081350dae0ac41174135aa3e0f241ea8fa71f5e3ef479e81351e250abea4e867308e617dc03185a90afe52cca90955d07ae0f5457588530cde1a4c157863f298a11347d38faf1c6a3ddc4198f3c855f17dc0318494852711a4031869b09a6119c239844f08d225b4157834d1c86018c6018293067a085c1a2434d88e60abc0b483550c02119c23485f722ae4eb41a6951119410d5623485f70c890abe23482af02b61902157c46908ce11dc4b682af0c02187406982170ede14fc478434d8b4e428a157c4730bee018c157844d0786161a157c62b0bee11cc031869b05de20ac41e821b055e169c1a685dd1ee238c47ca83d504aa304c7c442af907a119c23b84730bee086c315896d06aa14c40ee8235006e0abc0da83ad2ac64d040698f771c6a3e6c1268c1286ab00841aa8ca11032338a415c21b00c6091449d93410b960f0c1e483d1089a20aa41ec3d1020a172a117ce43045e558a0b3c035003e3a8c72c820b02ce034a415cfbd1eee3e6c71a825518251faea3f85388e6f198457545dd80c6169c2ee4587a87a172c2c3893b1941190e2ea89ce8993333c2644469a4be11a4031896d17be11cc2928ba5197a068c2f681650fd511a639b886f105611a4321883d12a6144480444698e6e11a2437c1a317bd219ea2c8c5b07c1211e660851113e520f62ea8a890a222552415ca670baa29a239bc73717be11cc2929265101a06840b68525124e4364a2c83e5096214ea3f5cbd50cda408c72d47df813e17b23eed0bd15fd1f0e3e18319062e2b123e1cadf063e2d52303c6930786146c244860715d91dbe3ca815f107a4b1a39bd25f17be11cc39b81a3034213fc34d8927078625a418e82268e6f2f7c0d1871182d6190e0ae8b868c4f2ffc2868bf285930b245b9831915a517b64c987eb28f22b222ddc4370e6d169e031910500c629222d1c387188d0a1634982848b3b2b6418c8b768b370ca49394595856a415a27eca490d71125632287df0929134e17981bc892b190c1e485ca873b045c28886a109721fbc2c787891ded0b2618b831f15f108de505831f144907ae07f95a4821f4bec27e40af863e0c5c04f8afc80c702bc0f58063021e08dc92a83a10a4a4c8424690d922f908de05784d300c607ac08782370bf649541d093212a4a19b485f82c8846f2474057410faab202ba031c1eb09a602bc34d80630bd2) (q (ReplayFast.packedGroup 6 0x50ac65d474981de11ea388cccb281e331a0f6c34103da089a234c46916c9175e2e989f888d311a42eb85d919f91c36288848e8e0f14444f242af8c060aba37cd3b10a6d1bb659c89fa8d8b240c4fc460787fa2cc22e7c7e10dc21d0c141881d1e55168637c83628b3b0fcc069459b9e7a052c75f45958b2a16b42d78fac8b2b3cdc2d58f428a9b3c1c73782251e4d1466141910121fd141e06e825104fe1d0436e90b92a71000e01f803d000512e67508242894f174c2b98b268193122c064836f0a75125694d8a0917dd12163dc8830873f15d4966882b261d0afe18b8c0c857b46f472192fd01a50a4e9178ae7244e096c362427b98e2141c63740c989164c149e0401b80360af400d80c90a2220fc13d801b14520c6c06484ff091212d41c0801b0c0e5564632890b18bd09ee064850b0036218c62c401b84f6006c149427b81921444285801b026a09ec15f801b29290afe09a80c90036142c288827b057e556424242bf819204d400d850b0a22144c13d82bf092a14641c0831b073e439c5b344958a16121618d8b5c871f0e0408984bc857f2fec5fa860727de2c4c5fe427b97d22f9c30393ef18060e041d092cd17d5006e00d82be83db09ec0eb401b819214440f6801b159907b60f682bf8036097615f825c83db0e3caac80c90036142c0f6831b063a2b3a0f6c38f0192142c00d955903d90e3e33f8135071e1a7c3f68ff90fde1ecc24284950a320e0499e831b1796181ca21860f1789125606484ff0a1612541c7448580361f7a1c7c0c90a26142c00d81350e9219fc34f87ef0f6607b428c8381267a2e1a0f6cb7f063e2c1200dc67f019213fc09a81ed0d3e1fb47fc838f003612144bd8989110e510c29f86010c1e1c1c4c14485863607b200dc67f026a1a7c3f68ff9063620442428981003626142cd8988890b04d427f8484871f03240f68315071e144425384b906362db225cc31b111a25ea253c5130a220e8e18d8ba0871f032428581ed09fe0e8c1c79559094e0c6c44d44a787424954990811f0cd222d40e9812c871f55641c743a38192142c33f813503da1a7c3f787b309fe0e8c2538339092a1464303838106364cf45e5942926362dca253c135019207b41d1850b0cfe1a7c3f68ff90fde1f143d984ff092a14643d1860707020e54012831b267a396c5e5928d1789125633f813506362ebc242ce2125990e8e289867f0d3e1fbc3d984ff071e122425a838106364cf45dc438f86362eb20f6c1ed125607b4064869b071e2684113850d111a26921c7c1ed12f20a8c33f80c9026a0e8c723838f134d0e8e4d28507134655649f794b7134d07b6064851107464ac4064850b03da556453141ed8746125433f8135090a0ce434f838f0fda3fe40f64495854620f20f6c1ed18c112161d180c90a262e021d1c0c90a22298406485130a1619fc09a8a651436298c15195590d3e0e3c62b85190746318a1c7c69f0fde15d496687e50702165215ec863135103260648a2906360af2191c31f14510af60648a6a8527262c18d8974845f51342ce8b56819308bc064831b142d08be51980c9845e032415e8292857f0c742e742bd892a0c6c4c44293845e12e412ec965063e25e2064c22f019213f2117c25d090a03245a2825d045e032409a867f0d3a1fb43c9874d1ff20c6c1c78bdd0afe221c5f1853f0c020af41498bb2857b0ca4191812b057e2ddc15e83af03c651aa12ec25d094e12e450d831f160621dc2f6888d160912e6aa5822e85030a040368676894f08bc3398f510fbd097612e80c90dda121624a907c84bb0324117825d026a19fc34e87ed1ff21fd43698849109a286c18f887d14e109765c4831f1c8e2c3a117c0c9045e097418d84b884bb08bc12e81350d360bd42b184850b42129c2a645a18cfe0c6c2d046ed863628aa242c67f0d3a1fbc3d9933d07020c6c28c84851441165623e93208ac70c6c4a1425d845e032409a867f0d3a1fdc3d687ef0f8a0972253c67f0d3a1fbc3e2831b1066289212ec13506361f7c35a8a2b144a20ccaad8a1c845f032409a867f0d3a1fbc3d984a70fea1b4c3e287ed129229b44268a67143615d4987933d1066073c4108a5f1a1e0972064d25f0191075608f811d1d89006e1178b01074252740ea801a89a34dfc73880768193158c06486ed0b2a4c5c4c08ba3026a19fc34e87ed0f261d342688baf0e1a23c45dc470d826a19fc34e87f70f5a1c4438644d19302206423f812b09a214fca3f87aa8e2354d4a0b46ed86721c422cac31b0191158e38880c90b2a0c6c2b188f1026a19fc34e87ef0f8a20cc18a88e711da2e843768b9291db04d433f95352051239e5b686ed16d5168650f86ed143916562b181350cfe1a743f787b3267a0e049f74563819204d433f869d0fda1d343f785950636158c473815d0b41239e34e87f50d3617dc47686552716056c96488a48ac7158c5cf45a18b420c8c50c459586721532064c1350cfe1a743f787b3094e032448c8595189a246433f869d18c63fdc9f783a391ce1fb47fc87ef0f8a181c1ca83a318ba396c94649198cfe1a743f787b3094e1f142ba930f267a07241c08229104123c628f88eda5c24e2a410d33d070219fc9f78a610dda297a253cb09294a4c3a064c5f70cfe03244d391f1104103262fb81350d3a1fbc3e287890f664c3c41991f1094e) (ReplayFast.packedGroup 6 0x28440e68a2a8af3252c1c3894c855b0ab4a70450d8a3614322bbccdd29d5156648386f88aa719a43368fe28a1b41b413b44d397b6174c5e8448599320e1c666445389161be213dc7a104f5100e15484948757162ca5243a9a85228a21a8c0cd019e18a20f0c35103c109de13b88b4871f045400d40a5814a50220ddc1bb00710d1687187e085671434a894115826a0454437869b05e6377c8034285845a1d120c7c18f0a6d079634d88b7063e0d1208ac12d0392045427f83a903ca068c142864d0d3e1fbc192838f2a650a1680586790cfe12145ff41e58752045414281a303ca04b40e483ab0aea0aca1d5d3a108050ea61d5812c822b04b40e486a30fde1ecc1d483250226165c1c09261022908b601b941a822b04b40e4828503461a8c3f783a9064a1ecc9878453045a165c2bb85791376012c08a811711ee23d48164453825a072435187ef0f664c3c159c45305650ea609681c90751079634d890d03c912a643e887718410a4e82d8292850b162c14283498cea4e2c2434285825a07240d18285219a1fbc3d9930f0691121e0ec812c890b402c116867f0a262642201d00b045a19fc31343ab83924b9c1d543a9966e28a21cbc3870951030e57b80c287131424449427d855a09f21c1c2610b7501be133806e851f1a0c385420781ce1b5a096c135051e04b40d18207150241bc7c38aa915860e0c289895c87071a8c3fb87ad2ab5081e0d1812d050a081a159ccf10c9e331a103c12d00d22aca096c28f10de086c1ab8069025a068c10382b3068e13941d490cd0fea1b4ca8c8a56868f0c5c52842b3986a0acc86687f50da60c5c1a342b3862e3072103c1a3025a0a3c437821b06ae01a4201820707520be486687f50da61fbc3e287b30cf2086c2428575259a4c3c1c08383072e0e244ac8aa510ca0acc28993ef0fca2a642a0848720560fe41494485a19a1fdc3d68abd154654349fd853f11f6238422bc4ff2495081e86687ed1ff2081c64384851909081e86687f70f5a1fb47fc8457040e121639794dc840f43343fb87ad19ce27ac10385130ac1115e67f8ce513d2144c39788e0880704b443781a3051e086c1ab84030752114e86687f50da61fbc0f88a8508a643343f781f11515114ea8c8a8c880743343f68ff90fde1e2403481510806321c4db8c8518e65374822853f229d100e0a890cd0fee1eb43f68ff90fea1b4c3f787c50f1219e424284d30aa649cc30294912a32537491d863504a6245c4ed818308a6115c9f884028aa7054467382070ac1134e67f955b19c912166538cb72a3232d2103c53f2596081a096c86f067204b4269828f034619e424244d3825a0a3c03484c6825b21bc2fb812c890b0c5c39843a9a19a1fb47fc87f50da619e453e8a7b10a2213c9399491169618143e641f18f6607c2147c28f145d0e965e6855886932a8c53d864f15150a3e09a8349219a1fbc3fa87b30f8a1b4c14781a314524cf4987804d074a126c1d48b990c0a20e457343a9a19a1fbc3d9933d0f8a15d43fa86d3072e28aa1d2d0cd0fde1ecc3fa86d3074a2872147c86f069243343fa828f14510e96aa483a52a322e82147c5f7051e518445243a5977e193c5d343978c0a30021a4c06914490d1e617951918650b3ea8c8a28852f027c3ee429594161764508428595222aa43278a8083e30e1c24241ed8786147c3654137870e165a096c165281a1acc29f86612845043e0fe827106c501a6034890300d2242c03482cf2a4a247434d9521075204d414b82f71ef2043c27f828503d9043e34d82f70d2a15fc7dd83cb293e07cc1cb4069aa9601a448e87de80d324741d4869b00d20e8492a955926420bdc33286690cda4bcc096902f021e54ec0f089d9193d043e0b6831080d3552c48e85ed24be01a427f891d075204d434d8025026e1a5c17b88070692043a09bc93103ae089c1a095310ca1043e1a388610ade154c46a4069a4be24741d486730d360a5449785fb03e204b433586630b06043c17b8919124e01a49f98137124907c64978295123a1a6c92f83a9074a4c649358ec524d6198c2fd867305ee2464087870d00d204dc269410f83e2043a497c92f052b24741d481350ce63d4415494930d461fb47fc87ef0f8a2b5c9468294925f24742f6492d862a2dea48cc2f71231249e0878697123201a40c98925a7fa134e86e8244872f4c641cb86731cba134c72b41d58cd2075425d491daa9621ba48cc66913690a16a968285059e480c80b48ad862e0c7c4b1470da6c649aca4e93fd00d116de2ac94730896191a247c48f0e1a140c4d943a98ce63d4492f8135003624643d483a90b6e22b248cca29145e16dc515490b87425492061c0c315a116de34d860505e616da481c5fb270d23c60c880d28e0f08ac73d450d8a1a1c1a0f8d2fb03e23ca2142c2852a4d23b61c38b2a88df11bc1f14589a1b20f8a017c02f00621622473d15522a2091a0d6d139216206b244dc95908aa252a43ec51313290af62fb82bc8e6329345288731149521de2888996909b28ec22a8a348e931d24640483f99b632e23a4c50118fd0f761ee83e108721d2241eccaf070e3202419c9ad0e411ee63dc8d00906332e42878ce89057388c7ff93e2904317d4236839b084120760eb8960903327d44fc860513f520469a891f48f7330dc1018b3c8e9b0344a2547118e22)))) (q (q (ReplayFast.packedGroup 6 0x166c0bc87290c223d0a081c0bb017a02fc5918e6f01e63cec1ff80b71c9e3cb40758e2902061f5c372875906090b562778f3c8207038c33586670cda02f46cf821b0442040a072c0f31e7612fc0728f3505aa03ac714901b0db21d8c38287590ffa3cdc2768ebf0e7a3be4182c53312223ce216ac0eb097e039479a80f31e7638a416a8f3700860d9c1ad42d589b213b42cd40e5897e03cc79d80e5016602c42138f37079613b479e8ebf079a3d04071866b0cce19b40798f3b01aa02fc05d80bd016e367c7148b231c9e39bc796803d0c661d5446480fd0436088477c810386123c9a072c4bf01c603cc79d80e505aa3cf426c84dd1e6e3afc08183d91c5201e480f85690e7a3be4182819f1e15040e1ec80e31c52051c74f81031c790b5607280e309fe139c71483710b36053416a91691d3d139e27f80e30cce19b427383cd09f1139e07186670cda0b5408484ed17850dc60728e29097e038c05f80bb017a2c8c73787e70db21c141b88ebf0e7a3be4182819f28910dc607182d50212473a072c4bf017e02f405b8f3301ca39bc0758e4f1c523cb412983711e7a139c0bd817f1df23afc2768f3709de1f9c36c8763094a224a277c14d02da3a7a273ce29007a021406a87bc86e33ccc05b80bf017a393c796825301ca39bc0758e29007a021406a84dd1d7e05fc3de40e3921a03ac71480e31e7a24bc0798f3b01760dc479a84e70b3605349da8e9f1e6e13b401544e792be02dc05f892f017a393c79680eb09ce38a21b8c95f016e02fc49780bd1c9e3cb40758e2906e2139e47b8dd686e3257c05b80bf125e02f472780eb1c52038c79e80f31e7602ec6cf859b029a3a7c01580ff09de139c1b8874512c9257e49780f31e760fdc4af49619b3e1aca481c3cd1e6d03b61fb83fb11f63ce2071c0f31e7603540718f3701ca39bc48180ed1e5a258479a83ff00923d0431985c50f021b9c0e8496187b2240e0728e6f01e63cec0718f37084e24bc05f80bd016e38a47278f2d12c2240a4b4c4bf0ff925967968f07124e438c04d496187ee24bc0728e6f01e63cec4afc3fb1e720ffc47d8f349233224c77c41d181aa0262071c92f01e63cec1e584d91e6a3d0448c8e6f01c6039c7148f2d242218cc37081d10f7e3ce447f85e18b5204d42f0491992be246239bc42b0e6d257e49783cb1e6a03cc79d83ff1b3e3d0426c863307a638a448181d108563ce47a188ff0a5e47d2497c0f31e760fa605f80bb017a3cfc21480eb164603c47148e6f1e5a0fa4481c0f31e7603547a087e10c664aaa1f4c90307d23cdc05d80bd017e03cc79d8f3f164639bc2ae8f3d07fe0f2c79a43e9817602f405f80f31e763cfc5918e6f07d23ce449780bb017a02fc5918e6f01e23cb447b80bb017a02fc5918e6f01d638a41a287d687d303cc79d80f11e5a02ec05e80bf164639bc0758e2908520dac1fd895f1a0e1b943ac83e892bf02f447b49039e7e03944818e6e925f0fdc1ff94df1e69249e714948b1e0d249661c8f429207240c0758e28920703cc79d84291232240c3c1891d8dba1f8248cc0f11e59245e1e68e28921b0394737490381e6240c79d490b87963cf2481d5951e8123de10d822b04423c1c9198f2691eb375c04d821b04423c1c45ad2351e4d229636e9210912714cc79c488b89ba3afa43fcd650d6521f630f8fbe8ef70c5c51542e79cba0b9a29ecaaf153e2a5429e87a51ff221f229ecaaf153e2a543bd853d10fb0b04556453d95622a5454f88050fe214f23bdcaaf153e2a542a0877b14ee2384284895290ef2f941c7888a90bb150488b8826909f21fc359484ba04a3fea269c4d317911f0633d8e2726ad0bc634d8063022a0bc2003c4350b6a1f049b38017000e535c1d947498112472239bc62d08b91cd60ec8f4f1b2d1bb60cb8e4a8c3b072409644a9826a5242001c00321fd100e4048536865f0cbc2548c270805186e15986ec89631d2463c448d8866213a201c9fb065e267a1d5d45926f61604a2f83de858b09cc76a94c5058a1cda1a4c25127290866270814083e704d4018c38f0d2a0ce401841e1863629aa018c031297a19d42c581d9025a17b456b884b09fe524c25e8679296d00c62c5838f297a00c425883ab0cea047c08e82bd179d00c6a5e838f0b161a6c0188349096a1234244866d023a047c33a82f70aa607cc0fa8e5f203a02dc0608f0926920782018c11d023e52f41c786750b1612bc10c83ab0ea200c439a94ab007100c601888768757047433a885c843319d41c7811f023a12bc15e94bd0b161a6c42e8218857b44f4201421985ee186c30e86750b1621dc01b822d043221f405d8fb3057a1bfc7af8f171ef23e4c1d58ae9043a0c9c500487d823e19d431590170dfe38e47cf8f5f1e2e3de4021824f043a232243bc4af10ee1494a764877823e19d439a8bee90bb04b4142d3070509214604f8214865714042a0832a840725c4101899e909f03741288e9490731c143b184cd086655949d3482b8a0a142454248079d4a38b40a38eca8fcb034489147cd86f6517a3d0c6130e630334386472f947604ac549470d81e20a72385c06500d638ca2a9c6650aa51bde22586f68daf3cdc2198f3e8d97018c1a7464f874207542cf46298cd2500442e41e193b20782156c6970559189e47f923c8b771a743fa86d31055160e3048d028aff) (ReplayFast.packedGroup 6 0x3d042b680171cde006471487e1002e39bc00c8e29007a035c0048f3b00521b6436d87630dce4a5404c8f4307ee10fc23d401980123cec1ed801921b23a7a00cc0091e760f5c0898f3d02923afc79a80171cde05d49058907097e12441e893311e6e14cc3038f38802f002479d8017082a258200bc1731d3e006471481471d7e053479e801700123cecabb80c11e7e0f3c0c3808d1e820074086835f1e8616549a091491e6500760048f3b02e63a7c00c8e29029a3cf41e78f3707aa3cd41b38f41028e3afc00b80c10dae05bc77c80e3030e00fc04380fb011a3cb406e876f0f7a204c1268e930b29006600b816f1df2021c0b98e9f01f6002479d8029009e0f5c8d283db07a23cd425e8f3d1e823cdc251814900d60d9c75f801912263cb40de847b012210fc3178f42802f05cc74f80091e7615b479e814d22aa38a2004c0171e6e109c0358009005205cc0b78e9f1df200747148147029a3afc79e818700da069407180bb261103060c380c081c7061c0be8f3f018343dc26e810b0ab102ee1ab8e2901be367c359805b005244ec20b8f0725ea08fc11c8f2d189e3c9a036c00902e63a7c00e8e29029a3cf406f816f1df2005c79b842700d600a46cf85691e7e1acc0be806d1e6a016c89d8417047e02a44938f2d04721b745228f2680db00240b78ef902e63a7c00e8e29029a3cf42b48f3f02fa156c0a38ebf030e00fc00b80fb010e3cdc1b380df084e01ec3de92b30ede1b8c12683f910261e145918f3908be11143058f42803b4554004401780124554004801702e63a7a00bce29002e3cd406f8147029a3afc79e84e1121e00d47a0801d11fe418479c8f4307f224444148736803b38a40a38ebf030e053479e84e1028602ec4878f4100c6367c2a98009011a113c01483c104fa47d47228f430c9218b493b8ac0802f00240b98e9f029a242a004c0171e6a00740818e290b360f2c7378009030a3be40c58f3f003a3afc07e81891e660c1406081d100ce036c0428d9f1e82038c0cc91e70dfe01b47934103802e3cd402ac0290c31002600e8ebf060a005c79a8e6f00aa002479e859b1c523d041e681031e66099c1a941039e6e13144b681d100ce036c042817f02063cfc73a8f430b2a54f48558cd282073cdc06d80850aba038c2658f3907f613ea071cf430b2a18b41c14009802e3cd4182801d1d7e019c73780db1b3e0f6471481471d3e017c0378f3301c6184c0b685691df21acc79f80fd085200248f38f391e4e0dbc13182331cb20852071c1a3060a007475f8d9f002e3cd41ec8e29028e3a7c0378f3302fe019c73780db02da1acc77c80fd01c63cfc21491e71e4e098c119885081c7036c042802907963cdc21391e71e4e098c3bc82091e863ce41308727257101566cf806f05bd007602a80e3003a38a2071c187027e007c081401d81c601547378305030e04fc016814300523d04031801d1e720d6c2ca85cb15721abc8fd8576803b0fec00e40e380aa54ec74f80171e6a0f2c1564055830e005c79a805520fe3a7c07184e1055b3cf40a6891681c739bc0c38055060a04f401681d101b63cdc035818720fe3a7c022920b1df204f407b8035003e00cc1568f3302f6479c79382631cb2038a156c187027a00b41af874d1c8901561828d9f00de25b473780171e6a0c141848e9f008a0ab425f81870d8e0aac1b8836d01760b9c79e8055029a38a21b8cf4112da00a479b921d1e7239c402a8e29058616541adc269088a457a184c0171e6a017c15683051b3e25b41848037042209dc825430980be01bc17343059cde00a400b8f350c3238a401e8f2d060a3c1c8b290e32b3d0c167378029002e3cd430c8e29007a3cb406d80610fc21b6c373873b012e3c9c10d90ee842303fc71e409183b64054362405183b61b12024c0db21ae026200ec03d2b3e1b6c37380db0131005e73783ff0702113c6cf8017003a0144037804880a30744714806507fe036c6cf806f00a2086c8fe86ef0f0a1fe422e855b0c561e84143821b23fa1b9479981d11b3e06647508091118e08cc35940919e66036c04280290f5e00440bf817b1e7e3afc77c84430f3e241a028cd9f00de3ccc0e88e2900ca0ffc06d80850052227c37286ef0eb21e1422e862b0532093413182690f5e00447938f4302f63cfc384891880933ccc0478091012653bc77c8f2708360c04462401d802e38a47968e6f003a0ffc37487830fae026c91b821b04423c1c45a8f42803b247471440179cde0ffc0248103003a007c02980511e0e3a7c7a0858f04223cb404d87230dd2005c2d9421187fe012410883051e6e1d7c1e9839109463cf2182c6e9113d08461ff8049075e0d9c66c838d0b2a1d6c73a87631e7e1ff426684bf121e3afa0e8c42b08523d0c73a8f3e820700a480b4019a2a24b947838f27009a163c0d5801881db0ffc2d240e5a2aa39ba071c0850422412410d8f43012e098439340bfa1c647f2014c0f31e7600a41f440bb8212138448740b787a63cda014c0e501c619ac33380bf0176367c0758e29016e00a449b859a816f02dc79a80bf017a02ec5918e6f01d638a40798f3b01da1f9c36d86e7007a074205bc0bf017a02ec5918e6f01d638a40798f3b1236040c77c80bb017a02fc5918e6f01e63cec1ff808501d638a403280b71c9e3cb407280e30cd6199c6cf80291d7e)) (q (ReplayFast.packedGroup 6 0x243c08381be8423005c74f8009097e1384aa28ebe83e738a47838009176a3cb2015c1f3079600aa0f9c01724a600a420692f500b60dbc1d685fb12c100ae79b805b081a00a497a836f097e0f641ea851b1c523cec1d6949d000a03dc0158ebf09ba312203cc4bf01260024014808507960f641ea8f371c521c2c79d8f4101be1f9c21386d90ec60ec41db80150b2a00ac2228ebf09ba3cfc8af800f049a0044799402b801201e480f873d274e00ac77c4019802e3a7c07d801883d7005c74f8ef91c5203ec00487e700331b6436d87150dce055c014817d02f63cfc79984431caa391400c41bf87fe3cd406d80171d3e3be407d8045001200a430c8e290fc643fc0d8c6db20ee47720c2c0171d3e03ec21984c10da904be26d948f232d04464b6802908be56543168f2d02223d0a081c06312b5038e09a89c8803b1b643ac8800802f005c00e405587ae38a2023c3d51e790066793873b1e59005e86c801902da3be402380171d7d011e0238e28809f05e400487050e2a1ebc84692af049a0cb415c82f906963cca023c17900121f9c36c87151d5900ae2998f3e8033367c015804f111e0062013c7e701ae474a00cc02b009e10e4014847b01c639bc0238f35003200240b6805521b2405479e8ef9001238a41f087e703ce1b6425f927509da1c14013405587b60eac02a40e38056013c21c80e280ab15e44a9404f808e3cd4014804f0fa638a40218f390012015473787e701ae0ff48e94055809e015479e80ff21ee05c429c4055805200ac02787d3008e13fc1f0843b00aa39bc071c05722e6258202ac029009e1f4c0238e291e6a3ce400481b0809f3afc79c804f00aa3cf2027c02b00120f6c1e78e291e6e013c01583cf1e6e12fc2668f3f018310f466a405580aa12fc27f8019202a079a02acebf1e7200ac004805507a23cdc2528769203e1cf407140559e7238a40238f35001206c400e4047805600241ea83d707923cf47148f37008e3afc2628c5b1e72013e02784a51cde1da480f81710181011e00c9560805700640238f3500be557c4b68ebf005601542c4407f8896034a02acf3b008e3cd4097807f00aa3cfc2238103097e335203fc0090856109c22881d11e863cdc79683cd1c5201fc36d86e711ea0072097c02b1e82405409a8aa68207015479f818b008e3cd479d800900520f342238e2912da037c069824d1ea6038e0b68ef880db1d8c38283b1002a04ba02ac01900aa3afc07f804700d9015679d842900563cf42ae81031c52038c02a410380563cf426181231e76157429f80471e6a00241e684f513990156004805481c7130c0c0879b0a8d015606f88bc808f011c015838100ea0f92015cf3b00563cd41ec8e29001205cc0b68e6f1df21f9c36c87151c7a084407b8ebf02f2055a015c02b008f4364714402b801205cc48d8e6e804f1cf475f40199e82009c79e80471e76002492583a100aa038c1e6810300320f04015855d19aa3cfa015c9db13c617640f98cd080333d0479e80090e4220cc00c80cf1e7e00ac2618ebe82071ab4419862681c73d040138f3d00123cdc0719015026a275a071c4c1098a3cfc0f58ebe80ab009c97f804701c6492c1d08f411e76002402a83e32a4e040ca2c8f3907f6007202ac02700aa492a081c9b7137a17544dc40e3a4e2009e0238f3b093600a425984af1e6a146c07183f7004e446c71440fd81fa51444f640fd8baa175a013c0091b3e037c021901b0db61b8c3ae8785004e0e2c1c88f3706ca0da479c8f41012623fc39b858f1e863c1c8fb85bf0e89038e2598f35008e3cec24d800901fa3cdc1b38103030a38a402180e320350616014911a820712cc79a83ff003903f629484b31e6a3d0407e83f928b23ce207ec009026a26f2071ce410db5011e071924b008e12bc28d80fd2479011e023945f02063cf41ed8e290012126c0718f35008e00a421c8f41079e3cdc1b383791e0e017423d83ab234d040e22b80e398b6038a07ed09128e5038e023802907923cdc79c836b1e8212cc79e849b001204d4071847b087a10fc79f8f4309824a543cb851681c7367c7f58f41202a172c2ca80c5826a2ae2060c73d1df1011e023924b082247c2037c4c5009f54fc3f3404787ee126c00483db096638a479a8043079e3cdc01387610dc61f9c00ec1731cdd00664e8864313ad002600c8e29003a3cf40a68e9f02da0064714801d0b36002479e814d1d3e005ea12953a8013367c01480091e76005c73780191c5200742cd81871e7a053474f80471e5a013ca9d91690d2e03fc0d2816d06ae3be40378f3320aa1c740628f2710763aa48db8f43256e06fc783406f803238a400e8f3d029a3a7c014859b030e05b40d2916900123cec1a18ee120d501b68258f34809f035c315847308ce06941ab86b306c618ec72585ce808f002479d8d9f0c82367c023806f00123cec2b580191c5200742cd8f3d029a3a7c8b4905505aa14da023c0191c5200742cd8f3d029a3a7ca9d91690d2e03fc0c380171cde035c0048f3b005247ec0b68f3320aa3be40628e5310763c9c8db8047256e3c1a00ec0171cde0064714803d00123cec01483cf07aa25b400e862b08ce013c31f800f1e5a3ccc12988c9043608ac7288f06809f3cd479b8f41002e39bc00c8e291e8655043b686e30fc100760048f3b07aa3cd41e78f3706ce) (q (ReplayFast.packedGroup 6 0x3cec0018f391e6e10b400b8e9f0012367c0b78ef902f2013c79683d71c5200fc06e8047098a43fc03686d8809f016c427400187ee005c74f80f900063ce479b836b00d6022c004802907f60fe47378f3525ea05bc77c8179009e037c0708e291e5a0f64118823b1e7a3c9c78384c5000206ac364404f82f2005c74f80f9232a05e400b8e9f01f2000c79c8f37085a01ac0458009280e4e9c2628f3f1e7a062c1ec8e29007e43fc05d804f0db1005607d8ef8800b25b401486330c5a3cb48278f428007005c74f80051e6a012c00a80291b3e000c7378079087210242b683cf08f63cdc1ed8f411fd63d0caa08e290012535a03cc0051e6a024c00480291e76024403c8e2900ca037c80d86d90e2a009c05b8f37088223fc7a080db1d7e038c069820919c605dc0c48f3f1df24be47998429185a0cb40ac40e38012024c79d809100f202dc79b844111fe3d0406d8ebf000a3cd4714901b0dc21d0c36e80df00ca09340718f2d0c660a0c18e8c1281c7033401481d104ce394c79988bb1e4d036e0c381432652040a05bc009000a3cd403c8e2920361b8c3c286d90ec61b7406f80650122000c737801505fe02dc75f890f120e061c00f8ef9010e036c0be8f3f088624da06dc427012600a43b3824d01a611147a187490c16095479385c51e5a0fdc97240b7884e02440138009000a3cd403c8e2920361b6438286dd01be019401493a71e7e14cc1048ef9049a021c0bc8766804f005c0138e9e8123001479a800901221b6480d80791c51024625f80051e6a00543b187050ffa3cdc26c82111e7d01e60728003802a000c015c3db0015000e0158095000a3cd400a80091c52035c00184d91e7e084480f8144800738a425f80051e6a005400b8e9f00123cdc00186d90ec61c148da80b10dae501c445402b802a00ac00583db012607aa015c0051e6a005c74f8009120e3afc07c85331e7e002c0158f370dae0062015c3cf002900669d384cd0e1e1db48da4005800a39bc00583d5002900161b78015002e3a7c004802b081a016c00c8e29007e0f5479d80df21fe1b6c83b8005075a126c08d802781f203ec75f89071df10016014840d25ea5274002802708863122013c40d29bd00661ec8015802a006401383cd1e69009e0138ef900f23cfc0be80171d3e03ec79e8009232e1bf4022c71502ad006603c8f3f1e7a3cdc26086d7002a005c74f80271df203ec004812f1e6a0f5c79d855d0da9005603c8f3f004e3be400c8e6f1e7a0f9c0148d9f1c52005402280dd1e763cb421c84092ad23cdc0c28641299d01e603c80191cde103c4b0407991f63cd429780171d3e009c77c80fb1e7a00246cf91970dfa1c5436088c302ae05e40bd8ebf1e660b6c84040459c52037c00a4027803205bc737401987ce01140138f3f003238a2022cf3d002e3a7c004800b07ae3cd47a084a3202a12f407140279c52035c00acf39002a38a479e8f3b002e3a7c004803f21fe1b64382857b1d7e061c37187850aba10a41f181111e81005600b8e9f1c5200fc004802721fe1b643b18c5b1e7a005479a40279b3e223a00ac4db28b23cda005c009002a03b403081191c52002c79687e30436049a005c119016e086c714801501da018400b8e9f012203ec77c808f01f23afc00580f700f23cec06d8045001200a401387e707f61b7479c8e710a6606dc79f8f2708520d6c14d8f431e66060c3a44119802a03b4030901881db0054acb8079023202de71480090fc5024605b809107c6005c74f8045001203b40488e292ad6009a093c22121de3c9a08cc21b012a00a40f981c50a99024600a83cd1e76005405b8f3d01da005c74f804500123cdc08c83f70122046c381879911f63cfc260855d0a29024679d8079016e03b400a836f02320fdc0488f41024e18b449241279e763cdc21380db002e3a7c022800908be1e0c8d487808123126c79e855b08aa024208ccf3b1e6e109c05b8f3d01da036c00b8e9f008a0024014809900921ba437790ab0e021e1408d845b0aba140479f83b704123d04319859504d23cb2076c0b71e76036c00b8e9f008a002479c83fb01321ba4380811b002a002400b8e9f008a3cec79e8f3907f6009c71480db01321bbc3c2842508b6140490e8902816f02dc7148f3b01b6005c74f8045012a002400181b10fc502de1ec80159e763cd444f86e90e0242ac004891b1c52005c74f8045024e3cf400a84a101da046405b889f0dd21d7c85586e507fe021403581bf06ce1ff417f838d0d7e1a1c0e585d3054a41ca076c0171d3e03e407d8ebf1df2238c48389691e6d005644f86e90e02036c02280ed002a046a093c89f0dd21c0406d84a3232e005407640799e76036c00b8e9f008a002403c8f3d042a3cd4251889f01da1ba400a8126842b18ac79d80171d3e011410a8f3907f610940244215842a01e479e862b1e76005c74f8045001208cc79f855d0852442c48b4233842a245c00cc093001200643f3421580f218ac79d80171d3e011479b842700920fdc1fd8f3906de202479d8f37084e3cf4315800900523cfc2ae910b0c3238a20dfc427042901e603c80b70c563cec00b8e9f008a109c0df8f35042b0ffc02441bf87b201e679d80171d3e01140048e2912363cd43f380270db20fec79c809300f20f2c79b81bf1e7e006629980191df106fe00488391d7e) (ReplayFast.packedGroup 6 0x27c06141278912143208dc6b3018e059492d887b061d04667df8091225900168978005157d043e70e87b30fb61ec47fc860927ee185c6619393116618da081d3eb021d03b6245853b08160322072c0d7255232ca06fc63f04d22f4a034c60510b900c604f8474802300442948943006214947c384ff0a4a14a400889f900d2037c4de851b13c6275c4fa88e10f4a3fe416089fa81bf0044294894301be27b4aa580e481bf14a428d8525073601a400880df13ad039618f897081bf278c4fa857513f227ec40c868305824ce440183e70f8a54349028203077101a600885290a7e250c9fd8031862e267a013c60110b900460188027002201a44c7851b01be27ac1d0852524c212bc09940698022009c27f851b13aa19f406f89eb026a1a743f78747074220bc4a182a303aa01a40e4831f056e25bc08980e480d3494403440df8062037c5e08011004e13f206fc011004e045427e4031804e00444ce4027826a009c2f991f0804f009c292803081b7036c4a1403192863e1c06d4027871e009c236839b0a4a4dfc04f80de804f009c28d80ed128624ac18d89a3006226ba076c4ff0d461fbc3d985251f0e250c30e930f133500c65cd832126d9009e292801113c2009c4ed88250be6193a013c525026a00444f0802700622772013c52513be04d428d89cd0cfa13fc34e87ef0f8a009c1f389432a1a49a2013c82d13c90046292810313ca149408189df026a13fc28d89cd27221fb47fc87ef0f8a19f4411881f004e53743028b2124e6113c214853f04a6038491e801107ce1dfc9f18ae70bd6116c4ee89db0ae20fdc1d0945901da21d4a4f411192860c7c04f89628207257427f8679020604d434e87ed1ff2044408c82c127da26eca1c89ee82330e8428d84ff1366274c2fc94390b762742088c4ff026a146c08881191036274c33c869d0fda3fe430687ef0f8a1ecc9878027077253745909273043e11640d582fb0a8a2fda08cc4ff0cf204d434e87ed1ff20b044ab411189fe19e409a869d0fda3fe428d89cf058227a2081c4ff08aa146c09a94a7004e15044e940ed8a4a146c27f89cd104a26344ed9391074201a43f781c90e8e250ca23831f022625ac072c4bb03a618a2071c61d261d037e456894281b70c5c4cc40cb8c0a28a205ecae50de2006a05dc0bb085e10dc7e840bb9f9e10c47ef40b7858e050205ac2b91c7239fc7af8009000102ae34b8c968143083ca5840918b2a216200fc01f0a4d01e650b89ff039a28f2039cf4f1b0d01be35986610615007e00f85f50d66197c5d4401f80e617d429983ef003e1acc330815b179a0c341888e4b014211c4037401f80e60fc41f78533012617d4019801f056217745e683111c96390c050824b24be4fa2039d47f0bea1bca037c5f5048e092c922820d113101ae0b2860507722b9c10083e700ab01cc188404f8aaa4b2a025c5090a82205a023d4cd074e53a40ea402b84160cfc1874029945204d496640278c0a4b8a00ec5f109a5006606e929700820dca00bd4830b6a236c3b54005800a44ba00ac0150746312a00accaf002a032c61094331c550056655835700c60ae447e8901195a32c486684a90c0a1fd459286cb0da6060c12986350852038405a875301960cda005c52d03ce3852004d1890fc1001630486051569000e05e826912fd000600283f7002a3cd400083c91e76000c79c83fb1cde0db402d8009001638a400b8e9f007e037c87f86db20ee05bc77c80fb0236126c2d383ac800b00240058e29002e3a7c01f8001002a3cd41e48f3b01be43fc371878500063ce42128f4100323cf422d845d0aba3cfc0c58004802b005c74f800b1c5200fc00480150db601f200ac0171d3e006479e84a30012002c71480031e720da401f875d20ee0e2c1fe8e6f02de00548cb4019801638a400080031e7200241e783cb1e763cd480d86d90eb22442005c001079a007479e800b1e76000c79c80171d3e3cd402584a30ee5002e1e8800180063ce400b8e9f00123cdc21680010032002c01383d71e6a0f6c79e84bd094646d44df87651e824bfc83b89c9232e018c86540279c52005c74f803f0032000c79c8f370012535c252400b801639bc79d80010052037c013402980063ce400c8f37094a1db4371800b1cde000400b8e9f00124b14013c73f1c51006625f8001030e005c74f8009003238a401f8029121e009c483810b1df21be42b4856d1e7e3cec0be80df0d0100a679b8f3d09823cfc00c84bf0002061c6cf8e4d0286241c2a986f8803312fc2ed80019e6e3afc00c8001098a3cf400ed155005639ba000c0011d7e000c79c8f37094a005c74f80f900063ce41b5842d001200a43b287690ee2407c1f58855274e1cf4a2b82b91e7e3be4799808f112e430c44a40199d7e3cdc0018f39002e3a7c0048e29007e006402a84a4803338a40008ebf1e6e12fc26684c51e7e3cf400b8e9f007e000c79c8f370012006479d80df003a43fa00cc5690181000600b8e9f1d7e03e40018f391e6e10b400480011e76011c79a83fd1cde013c71480191e7e062c2b5806b097e51ca036c135156101ae02591b500ab1da43b6901f0dc602aca03404f802e3a7c07c80031e7210b4004816f07b63be479e8179098a465c03686fc808f3afc0008f3b1e6e011c737805500063ce400483d500de3cf2023cebf0002))))) (q (q (q (ReplayFast.packedGroup 6 0x396c95d402f805e19d4aac93ef0d2e1224664402faab207cc34b84890cea4004050802f0cdd02869f7839509124094576811d0d2e19d401c9059091240949f7839515da047401c9001024e146caac81f703e61a5c33a80a126622bc41df83cd03860bdc64b811921ba390c1038aab016904660b982428143049c0fb81f30d2e2c348db93ef091240941ca8aed023a00e480081272ab207dc0f986970cea04ec27681c30d2e0bdc64b8119062202840b88249048617dc9e4886b26a5046686e86b715560462093caed200255640f991ab005e146c8db8697091219d409381c3042e230c64d81710aaa12e208cc61f023107de28e86970e9d07ce1559315024d07762c08492839b045c0ab419d84e6188a0b5cd5b0d6501fe0c5807e829f027c528412995ca0c32076cac50e5a2b7205cc12b0e362dca05bd4db016e19ba022c15701da011405c81a3105502e605c84b7095a12f205cd053202a03b408f8157008a14241ae81a302da07745118277006e39641a34045808a1d5c80a80b901da055c8298a170256011425f83611e5e068c7688a2302ae285c0958a1f145e3bcc195925f021f18bc08d40b9821e067407684bf0e9e199433381a30171043e076815720a6011418f80fb0256552c4ff40fb822e4fc43c88713029d02a611e919e808b40540b5815701da12fc829867106ae0d741b08f2f033e068c02280a9025604a43978a1701f6043c0b7919f04720c3c518410f81da12fc829901502ae068c1ab867106ba0d8479780a90e5e04ac3dd811b1482012c52340fb946a2114033821b0ce2454c120810f01f6387c74080dd04a641a421184512a9e11ec747410fa2a607347538f7d02da3a6c90f8efd1e6206dc3958f5681f703ec126825104a64fe47a240fb81b24284834803b007a108c228853108f638fa054c21b1db23b4412980a91d7a454c71282412aaa399a054c25302ae443c733915502e605bc35982391c4a3adc1da8806808b12fc797815703b207cc75e8ed91da2094c8878e6722aa05cc0b780a91c4a043c75b803b01ba03ec4e2807b008a1b620f9c12b03ab075450b416b8ce240cc803816b108608da087c1d91d323a74095807881db51f4076810f20662a52087d47d01da2884338884303e503b6a3e8a2101da2a5418f954b140d03b6a3e8a75144203b45419053147219c40fb831f140e043c9c58a9883ef45b454b410f870e174c0878a9c81db51f451086710d6603b40f9c317149d07ae16e8653072d0776a77884083b745548c1824a83af4fa495b41d5863e27fa0e9c53d1565043e18f885710b6043a0e8c509051d036e06d869b03ce19440e981d1091e13fc09a90cd0fde1ecc0ea881d24be11cc169856f071e552429f938d164a0c8430081a326da52241ce828902b618820ead0cd0fda3fe43fa86d30d36079c27f860529ba18d429f844f0add036e27f924b074207540e880c902ca21a428580da83ab13fc925839524ca074406481010702017c24593150cea074c09a838f267a397424a87b70fea2fe20e9c1d109fe24c492583a103aa074c4fb850b19c1075666b850b13d1074e932924b019204041ca838100be122c98a8675026a0e3c8668e5d092a1fbc3d9816514520c5c8438c3a83a313fc0e884ff24e2194433c869b03ce04d40d190cd044e1fbc3fa87b30f8a1b4c0e982d3073e0c741a041d38d36079c0d1822724be552c0eb81f906810746938893081fb03f44f889e70bb22ae20e6ced1028e38ba00bc25f002d07168dd86a680ab059402a41bf945204d498741b185964afc4054185a41649d20bec0630d3d03b60b280ec82af255c4a1831b12920c5c4a3831f128206144a881b11fda2514151817d12a619c4421894b0aea055c4a685792086253c23f868b0a024c920abc17d12a60ce48b7815712a906c60be895312b606ae5e0838e830b250c18d81a3129105f64a1831f2a9625020abc11b0ba60fdc2b9852912ae055c4a8895d0916492c468838129be164491e87b10a7e53420abc11b07ee226c3018e21031903b6076924a828b1e3c344411b830a28ac5618145155e055c560811b05720c6c08a8a6c82372abc08d81131456290c19e812f0fde0c6c192861d14d9055e51581570356290a0abc157151a122c5618145155e28ac0c2831f14221dec52c831b14da055c5468abd0aea1a1415c950d249a059446183e70886516429f88090056189499c803703ee514c897415794562b0c0c281450236044c0ab831f0d0a0a8c557877b14b229f45528865070e256428784ab0f1a1e443c787c90e96511c0e78abd0aea196423e848109060a4a0a2ca2b2a961ea208dc1b115320514521817d12b2055c55284e514560a8c33a8ac30da20c8408d414582fa051493041ab9fda2e2a0a2c17d09ca06ac7238a2b028a01840ee81b725122e2a0a2c18505ca04b40a241b195da05f20d5c157015d06160ab84e502fa19d4040417d94562e2c0be8a43178213920bec17d1582055c5528a8d03b619fc0c28a99117214fc96584e4830b0ae408a8aaf0cfe1a843f78789204e0e0409a847f14560a8c18f8a110bf64cd455e9389156d05f61728fed14862b0c0ab8a8d14562a944ac950320862a620bdc5d90c6902de08480b682f31a0c1c44159986220c20abc1a305c905167f68ac0828301047248348825f018c86640c3aa96) (ReplayFast.packedGroup 6 0x86c0b08fad1fb6026401b803506fa084c06681c0813310dc219800d1d1600f4056807b0db61b9c21183f507ee02620b0cc5b04360034a2c837711fe101c27881ff013e3f5205dcfe5079e02ea081c12f0206056670b83cf1c0504be33286930d2a4a4429b4103843640bc08186690b91040e10d924d1fa90406219843702023b8c0818ef4820301d4217853f02023b9c1e78cbe820301d4219821b020204bc06f8ecc825f086c0d5410180ea086c08083cf241a3b440978ecb27a618ac0ac412f843606f2080c075015a02cc10d85a90b86040401f81031d8601ec36c908b212604bc1378eca825f424c0f490631d95040e1e780748203086c1e78e99214e399c0808ed1044208ac76592351d79040610d80de81fb09bc96140db965a4ada03ac31d085e10cc2148437015a02cc10d853f00ea3bac7728eef1dbe036c74b810101fa010c1e58eda82030dd40498d73043623fc1e584df09aa146c291810119da1d1475d926f02423994010822504563b2496b8ece82033b6c77680931ae640dc9a6880f1d9204d408087451d7642ec2c781650f71036e21484371dde10cc76f842f1dca3bb46b980ad0166086c29f803f01b603f447f83cb1882148c9a6880f02060fb42cc816f0841036e21484371dde10cc76f842f1dca02b4059853f01b600fc10d812f01fb16a42e18ec120f203f2097c66b1dda23fc1e5852328b25544081caab02de491206dc66d0a6d01d62178433085210dc10d853f00ea3ec47f48fe11fa60dd406d84e909e204bc0818eb0825f024c70680ff0e8a3c8c097866f058e0612097c21b206e203c7b7822502e23a3a081c4291c1a10dc7f480ad0a7e00fc097866f206e203c7b781072416458415c918b1e95036e21984291fa610bc7f083751c1a10dc7f48fb1015a23fc08191bf0b5216fc2dc8fc51e96383448380b71e0a0ae439581611ede48d47914075886610a405684230a7e036c0f98fa51f9607dc03a880b120e3f0c7818f2f05720b348ab8f470e563d9a03acfcb085210cc6fd84230a7e01d4905880f245204241a8813c80eb37ec15c82cd058e455c7a392291ece4d3403a83df081a002474341f7812637ec03a85a903ee135c1018f47219e0ae41639421092a05844be8f1c8407135c16241f79bf6241c40781f71e8e0b342e080b683ef078ca4f8f2e83e71384483853f0a6e042c48740db885e10cc2148437084614fc7db8fd701b6138448385370cca19a4a6d82cd0b9106f6110821d1cce02f475e41ab83563b1c91a800d1d7208ac73141ab8436088410e8e631d7202f602c8214812b025473682211ec6492c90886d90e2a02f45eb80ff256d02f66dc935d017a3bea0acc3751872403400f811a8277086c7e68f8102763a2411582211e3e48d47b4413b84360032097c2c702124202081c2cb03261e7440840fd83d2424c0d48ec9246a3aea06dc4e111fe0f1c702803523d60862063c62b0bc102f69058907058e4cfa054c2cd2415022e07e805102d23e440ac40898112011427f86a90cc61a3c7f69329037a02a41b1811b064205b40ab80bd0ba6074c2fd859f0c3e0f5404540bd947e2aec54b8aa102561b442a086570d7502a604480a926521aa4331868f008a06f4935811b02da074c29485d302ae2aec54b8a891542289c08b81788117022c7bd86331f6d022e316862f1ee902260458089265206f4002887c8117020c02283d91f3e3fb4354868f1e5e3b5c03393290436040c8a990d922aa0f6c0008f171d564b4c73f83d31f6a06a407c8fab23fa0d9c886408981124ca47f681030d521a3c797835f263e28fa044ce3926523fb408180010d521a3c10d83571ef228fc54b850702563cbc76b4087887a23c2034c45500d1020e04380c701060d5c00d8135011248bc3e387f10f6a04bc351933d09fe036c1c091e11212144441a4087810e02264318082810f031c04183570036021c10f81f2810f020c043925f0405021e0fb8083818e020c04380c70cf221c2043c69f026a031a042c0db0d45020e09d87ef0f8a089c119844d010608440d580c68107031c0418087011602140448207003e059420086b31a7650343308d7f1af2110c9be8879017a08d4a0a4233a4be229caa593f4844f04ec11387ef046608ec06381151246552c119423b818e04543e2808b011217bcaa5892884671fbc11987c50112022c2f78891063e22c2119c3231109089e09d8bc10fde089c108c7c5245e0842113c2331452089c339831f10be1aca119c21f11620c5c5e088dc844f248c494821f818e022c044922d025d04ee10f88eb0116022409d87ef0f8a23cc2f788e88277031c09d801b018d087e063801b24be239406388e9245e1f1c3f8813b825e23ca063c13b1156031c09d831b11dd085620492668423431c469420fa782062c2294207919a0c5c4504203863622820fcc1971d6907de18d88a683e70c6c45841c3a8be125c29b40c7818e21b40b6c52b0089031e063813b8ce2100435940c7915604ec499891f127a021c045809f02ca2f04015819f11821a14063893927161fac3308d7f179a110c75a40c782ca24f4043808b010a0224315860502da501447c8321014e031c18787cf1cd105b604580850112493c915413b862e2362093c21b013e0c7c08cc3191431032628d926527de46dc0b680c8816b43d412540a18072)) (q (ReplayFast.packedGroup 6 0xc33986750d6207641169213075a104c05a40f58ce64c1c07a8dde821b0944ad7920e81eb000c6de811b0c5e378407886710ce64a1c338813514dd03c600185a081a3010c0208d8a80f336ec1118d96800721cc0014073899220fa005c6710cea079a002c6710cea002a001c67121d6000c09a8dde8007000c0cc8138800719c4078867300e63d3c0ad800301a60a740ad867102ae0014339865d0cb6198433a86b106c20d7c6ef8aab250e2a3c1e081170b9a05ac0b9953b05c6058a039c67102ae03c433986750d6201cc0ad8003053a0d846ef8d87250e2a3c9f480788007056c32e865b0ce20344132828700060bdc07a40738ce6076403983610fb1033e03182f280ef1734555406f8ce229fa002c06f02160012037c06f06c20014067806f0ce6197433886750d62377c4b6806300e6056c1469287151e0f0ca918157022e05aca20819904d6043403b90d908c101ce339867103b201ca067c0cf024a01ba067c0050cba033c8fc951c819f04ec21180cf000a0f0c03785a9097e197432d86710d620bcc0ab8dd51a4e0edc3b2871706be374409e8d6d2766051c37b816b02e6058a09ed20b027a41fc6be80f702ea470c1188db2827701bc43981991d41042e32e951c80f34adc08b816a80df01bc085807902b61ac4002865d04ce3ba40b1951c80df042c03c815b0fca001433882ef1ba21974358801b17ca01bc49d92e9264d01e609c867105de19cc0ec8d87294a01e45af8ae90652374209cd0830e61042e32d86610ce2042c1338265192d042e386815b208103d632d86610ce2099c131826905c20c2c5f286df1bd9035633a81e4800b042c33986711556001408580d481cf19cc338873481ab19c430f86df1c3501263388aaa800b042c09a861f1c36012400281350c3e386c33980d501ea33e206ac135040219d430f8e1b0e2209e4358838f010a1fbc3d987c5156a4cf4aa49227070203541f387f3083d01260858675026a187c70d871112da09e43398dbb0092039c5148cf91a1a342418f8679219a3d245a087ef089e07c464586771e9a4dfa073c67301ce03d61578cfa81cf19d43888135071e02143f787b32a92035409a85e5071e02143f787b30b26072499e83810f8a08a40cd86cf063e2b5206acc9109523232024c0490c06046a024c1351b7619cc5148139071e02143f787b303e2085c06a80490faa324c3048c9481ab0e3c09a8a29063e0ae46dd8265035a36b2024c0d30092039c6a7404984b6034cad980d501ea34d488e8e0f007a237c21580488273160c67f412f9e9e3552085c10b025e19c40ad867303b21f6417b8f4f01e2196c33092ad05c2006a097c15b024a042c32d8661025e0d7c170412f82b60a2c97541258ce219cc0ec82f31b0e3d3c08a823682174bdc13281fd02b60494031810a824b056c33986711e9e1f641b08d86821709949758dde821318143e38805138d036606c822b04fd02ee05d831b057d041ea80831f165d040e13d84b08203306c18b8b8e81fb51641ee40df808a1bea066c31b14c102ee4968b6a810b0214031817d0cf6433405d802f0c7a02ec06687a3005e122403190cd03da04e433a82bd0fb9033605d802f00c6433405e80bb005e018c35190cd0a26049c4b940bb8176018c866817d0cf61a8c1a68846810b018c04240bd824e2cea05dc0630d464334159408381060cc205bc0830eed02c604187bc815b020c45440a98106049204ac08325090236041911480eb020c361405981061eba01ac0830ecd00360068dda805b318c2d18c54803f007c112822b1b61007e6c182211b09003624f8d5a8013086c03a8101006a037c04a84330a7e10bc01683cf00b2002433282d1241614da004c4330a7e10bc01683cf0436016400f800d011a002405482cd101e080c05b40098a7e10cc217802d079e016410d801f001a023400485cd016202dc9148109015902c687080ad86a20702004c4330a7e10bc01683cf0436007c0068b3518b602b4407920b057202ec05880091ea902ee7398e830086462a058c53f086610bc016934d07ee0f3c10d801f18b602b401e82211ec2474c908408d9a8e36dc1108dc2803f0f3c81b826f201a084c81780371872007c04693d280b3086c7b98059246a00343838f0e811b04bc2e640599ee6086c7ad9383043a02f4787402d805a0f3c7d1402d879e3dfc02c802d01ee042408581071e02023416884e31e5d02366fc821b0cde40dc7b282211d0a03a489f916b1f8e3f048e188a50e3101661e78f7f01620164483853880b30f3c7bf8df909ae138c04c8f65044208747428f1b011a01640dd40b1879e086c48784d709c602c47b2903707aa124a058c0231bf2086c110821d1d0a3c6c89f81dd23190256217821b012a381c7c280b11d1a02647b6821d1e42440c8cd40b1843608ac1108f21246a3db204cc1871d51025605880991b92376c32e821b001a316c6a6822b012a48d46c94099886610bc09d809928b211b430f4099a8b2101c10d800d0b7e02ec33680fd013102eea2c85b90b7e19bc08584e908da53ec09f4099837239b201ac437086601d429f842f0176056401a888f28b100d603a8101006a086c29f8437086610bc05d800d02b23f6c7458f6b04423e0c07a86410532223c275851f120e070a01ac4370866056429f8423086e10cc21780bb0206) (q (ReplayFast.packedGroup 6 0x11bc06b81770136370c6c280410676486c25f82570ba601ca04dc0d70136363469e842d007a02c43ba833b04aa094c2d484c11b3236248d78d948137010490786db0dce026c6a387750b5216ac3118d5081b301d4002800301b20fdc20284131b1e371407a8d4881b301d4002800b0792006404b896d000619cc33a80d901d2528c02d8df91b1e37141d68041241e0d9436c8763252a382c21f80d081b301d4002800b0792006404b80d7000603646c78dc51a9247cc871916480eb002c1e48019012e01d469780d98272205469c40978cba196c13985c7009101d603a813b12da025c07480d191aa11ea04bc3c91a5a001469080031a4a002c33986711a36459437490ab01b63a4203ac3c91a5a0dac09d80051a42000c692801900160fdc2098d1b01361ba485592951d2234dc2d4819c80bf34842c78d2a80af0f3c00c826d00ad007e001801f1a8234f410e8d3e80af0f3c00580338ce6197432d86710b8e2aaa00ec0490015006600586730cba196c33880768017001400180d100160f3c1ea804d1bea34d46e68e01241e1b643b18019097e4f548da85a9086610d470c91af1c3500660058d35000a0f5402680031b9a483c36c876301a219c433a80190ace14b200cc3cf1c020f546fa83671c3210cc1d983b10b5213346bb8097032616a4330801d04e20b649058fef2775002e32f81251c2a34d4002800b003200ca01cc0030002361ca948dbc8067000c6e68d9707c2380406e804100f61b643b18e9118b6382200cc00b1a6a03440028003079237346cb804d01ba01ec36c86db21161b9ca948dad007236ec00c85b10066386c2f38e088073365c0018dcd1caa03a48b28d4e8067000c6e688672ad20fdc04d8d4e801734d4068800500061ac42d4800b079251a46e6804d01ba01ec36d875d006623fc1e38e0900460d9401c887f09460e2c1fb83fd1a9e03a493381891c96091201cc675288100ce002800b0792013469a8d970006373406e807b0dc21d0c36d86e728d216a403280d10cba198435884bf12da0eec24f887f01b203a402b805f006638246d6836904a205040d48075057203dcab3803906ae2b940e3957f04fd03666cb80031b9a19cc33886b10496353c2be8f4f090e0fdc04d405f8006373406e80331b5a09440a082b92ace0d5c13f80d90436429c6a740338cbe4efc0199364801734d400280030d6237346cb83e11c020374020800b097e127c19d887f1c12017c09c400b87c216a4068800b08d645749df9199003904ee32f8125887210f429a40d19a6a049406885a90006197432d813b079e0f542e68e01291a37d46e6827306ce03748f986d90ec60ecc74884331c12386404988ca827700146cb4125800a365c69a813b1c020104068813b0b52000c32e865b1b9a37ac2e6948d01ba094c139807b024a03cc36c8e190ec608247488e08824b060c092413b81a2001469a8e1528d20f0c0058d970082000c6e680dd00f61b6c37386b1027604f443f9165035e353c0b78d80827b15aca9d8e19098635da09dc6b1093e21fc0b98d970006373433986750d62092c6a7822b013623b458e4125886602c2086c00301ba035c6e181730982127c6ac40d181a2187c00280031a6a37346cb8deb1c32386c06e804104a6060c21b80b081eb0d1404d40d78006037406b8d4081a3197ca72843d000a000c07a804d1bea34d46e68d9701ba03cc2b5847b07ee01ec36c86db0eb21b9c3ae809b1a9e1f447048369071603441e788011c0103463588e15094605cc43f404d81a234ac0268d2081eb00140018d351b9a365c06e8041119615ac275807b07ee104c36d8d4f0dce026a002c125000900766d7956c800b03d4002801d12da19cc32e865b0ce22aaca4685cd027a10fc0fa82f7033e066406940f98b5e2ae2024c6730091036e2d48aaa812f10fc8cc401d803a001407a80030ce619d41e78d331b9237c406e804324221b6c37380f91ac6036c10d809702e6353207cc0430ce619c455585a9078603e46ba814702ad03e60018dc902b23cbc6d582b90219007600280f50ce61984338867509fe0f840ab801d1a5604ec68e84a3093e052425f93450a16347c483880b08d6068c65c8d29061a314c242401d8ce619d40eb8157029a052c33886750cbe357c6a9815901e606c46ab801d03ce241c2b58536803b061c07c86730cc219c433a83c3011600743f48ab908d616b46418d67062e0e1c04c830b186d03e603182590786050a003c003000e3562002c0030ce619d43588005079e51a469a8dcd1c2a010c06e80f910fe3a6c6d68251241e1b843a192b701b603fc10d8d7704fe052c2b140f9800a0f3c70a8d35000f05340ab400581ea000c3588d3507c237346fa8e0100860d9c003887f000a35dc0ac80f90db6483a0acc0030ce61ac40da82cd127604fe65081d881f3000c6e680dd1c02197432d85cd1b5a4f0c70d80f91b76462c91882b9219503e621f93d0800f000c6e680dd0ce619d474d80db1b5a4adc10d920f01ee1b6c91886e71b76025c11a8d4e800b000c6e680dd1c02051c96286d90e0a20e470c8567000e0ae442a84bf0009001e700813d000e4f946d64007828e000c6e680dd258a1b6441c8e190e0a03e400392011c3646bc6f5413d8cba196ca4687250b9904ee339867503ad04e6339867506de10141d6412580c2) (ReplayFast.packedGroup 6 0x11b423980030ce619c433a806d1ad63724261807302060e1c6518063071d01b60268005000e196c32f84f724221b843df80c711fe14d202fc65b0cbe13dc33a84730ce2079c7094007800a000c35880390c8a0f24239847700ae0134315805d000e372c6f98de901ba094c90886e10e860a0c1ab896680bb0b2c980916a800f00143158039009a11dc23980030792119c0038de31b7e0374908818712da1b840d289150e860d5c1268282800f00143158039009a015c23b847300061ac432281230306017402180071b92037412988c9001202c2003c00500061ac401c864508e611dc02b804d0c5619843388675000e37340c380990c36069498c93591b760cbc1ab85490ff636b2003c04d0086001400186b100721914236847308ee015c33086710cea25b402f81870132152430d8007034a4d646d88d9d065e05cc06b918a80bf010c0c1862b01ba094c90880b10dc21efc06386730ce219d430d81690a8620f42f1405d8792000c33086710cea37046f8896d030e02642a481a50c364d646da8da306ae0cbc3fd4057800a00e402b805d030e03cc23981a480bb000c33a86b1263203c4322405b81ba146202bc65b0cbe016c02b84f680b700e40028041000a00e433886750caa376a026c039000a196c32f804d00b634cc27b804080b700e400286710cea1954026805780720f3c9d9404d800600e400286710cea1ac40268d330caa1384696847708ce191469a896d2aee061c749829104e604d407c8d22809b000c69280050ce219d43588041097e127c68e80ff24de4adc68d824b1a4208ac23988b6808319c433a847303cd00ee0018183012a00d41298d9c80730014010c00321510066281849e800b00640028003009a16a401c80211a4a36c46ce89872126422c36c80030ce619d48f9807b1b0a00ec01f93e902423562010c039009a16a400c8005000619cc358805703b24fa410d8ca10042069c020898700ba36a412895052172422c3a086d904fe0d5c02d405d8006261c358867303b232840d3802104364fa408d85a90cea18cc02e835700be01ec01f812110fd017e36c86e121161d0ca82827f049e366a02ec6710d62000c33981d91942069c01093e90b52016c36c908b2a0a0bdc000405b8cea01ec01f81212ae5010608d800500bd00e601c90f1000a06dc909806100ba00ec33981d90436046c020805f00b603946a5405b8c6637d40f786db0dce47f46a740418006371c6928d411b8202fc0f74039809a16a400c8005000619cc32e865b0ce219d4358811b00ae371c6928d851b3a01040d485cd0072373410d824b0216522c09883bd0db217642c7908b151e2a6c6e081e900b60f2c05983ad1b920fdc28092b280af046c002805700bf34c43198d3480af006408d800500ae36a43198dac80af013408d8057008216a4724952880af00146c886331b2d00e602685a900320014001865d0cb617242e6811b00ae00e43198d311b5236444c381532a5100e63388673023615f400186b11b0a3d3c24385d90f9e106401c83cb1b91015e32e865b003201342e48601000616a40028d351b9a383c6d68d9701ce261ca9490b915d20d3c59284290129013600286710ce62aac70780031b9a046c318861f1c35006600280030ce619c435881e300322aac97d8dcd1c1e013402b8d97048a3d3c5088a0d141618c43e04057800619cc35881b5027d0136339821b03b201e200cc0191a6a006402b804d000a19cc2be81d90b5252343008e0f1c02039c6cb8427025a010457483f705863f74959405780ae006400285c31c1e386c318811a809b006469a80191c02015c00c85a9000a000c3588e0f07be01341258d97294601049078e092282446202bc0190006373200ec17f0069006608d8003003234940028dc70b5218b46e785c31b860f7c1f1801d000601346c2948b0ce2109c33a86d90ec60edc25f82f7034614b200ec0031b7a00662d480050032046c31786331c22170c6fd83df003a013603091c0803b000c4c386730ce21ac46c8804124363814a518d4b049608ac14a8f4e80330014698800b8c66046a002c0050016015c00c83e1003a34cc02f8038803b015c005801907c20014001801d1b9236146e0858f007319cc338867515562ac454383c31ae1007602b800b00320f84002804d0ce619c433a80dd00f61b64845806d003a2aac2d483c303ce11ac01c8ab1151e29fc1c38d8b2a52368a01cc67100c604b41778038803b01b40028019009a0374005807b0dc21efc02b83e10ce619d400e85a9115e0f0c08d862f1b3237dc2c782d30bbd01b600280571b26002c00c8df10b1e19cc338806c8033015c00c8c5b1c0e015c00c8d33000637240028d9300820f246fe87750b52007200cc00b0792006404b896d000601d406c809b01ea232c0868dca8137000c358800501ee44fc122800b0792015c07486730cea026c8b180d900ea006404b896d0cba196c33881250082036c09c80d11ac2457c04c84650b8e022a068c43d01a104e633a904a824b0f2433a8d8d2ae2036a07bc0d900ea001400583c901ae03d407b8d8d1a7a00f406d40f78082483c36d86e701b645946a340db8ce619c406d877481eb001400580030ce619c46e18d850082036c90d409b81b201d4002800b0792006404b805712da000c33986710cea0fdc23584630826)))) (q (q (ReplayFast.packedGroup 6 0x60431880e10a6a0f3404683f701f9002e00383af276652340058e171aea384c70a800d899a16ac54b400b875e4ecc33886750a5a00141ec800f000e000c6f08d6d1bba37646ef8dd31b7a09540c080e10105001e00286730d62001c02981d9242600260db88e6800f002c00280030ce619c4358800707b60f648aa824b08423d3c6a1806e800f0024006849f097e001c338867503ce003e3388312801b002c00280030ce619c43588d931e9e45541254009800a436435880030012092c00586730ce204ba005c00501d6002c00280030d62076c574400b800e001407580030ce619c4358800d0016076c8aa861905ee121c21083db1c29003600680070c02003c86687f50da6004c27f800d000a454c001865b0ce219d4358865f03ce035465484f304960914224826f1645004e27f80050ce6196c33886750cbe15bc227847307a213cc40e817b05a5003e27f80050ce6196c33a865f05e2054416990750add0036300853f001a04d4592400d80061ac4002915301d6062c3bc82450cea00340079155003d003e4b98511165100360068005001e43646b1400f80061ac4002915301d6062c3bc8245089614fc339865d0ce215a449b8eb5017a09cc1ed90e924325474234400d80061ac4002915301d6062c3bc8245089614fc339865d0ce247bc03f8273002600340078569126e02f41ed90e9243254745554013800e1804339867518222c9400c849f05e2142c4e1400f80061ac41228675001a37246c98db9043a25cc594811715b9003633a89cb093d002e0038671019d00268aa8004800f00140018dbd000e377c00483db2152002c6ec40099bb6377c00280030ce6196c33886750cbe079c25f800d120a03fc27c915907a242a404540079bbe000c6de80091bb218cc003811a8013001c00286730cba196c33883d11bbe01dc0028ddf12da0f5c6e983db1bb604141398d8710c2163c65486730ce219d46ff400788e60082002c00f000e00e400986610ce200140558040800b000c0038dbf002636841288d2901ba001431586730cea0d5c14187410dba483c8f9803f1b12075c6ae40078cc200241868039000a196c0098007000619c4358865f0c96191449094e50a76219c26e82e9006a0bcc0784039807600e2004c0070a6600240478007000a000c358864b0c8a11dc13780868013002432e865b00261734338803d1a5a348c0268d34807b00f400280090cba196c00985cd000e017c20e80430cc2000c3588245167d010e00186730cea018411681d90a62029c950403d800a000c854800703220014004865d0cb6004c2e6803d011e000c3388477010e09340218dc31b9a3674026c5af0189010e0028473000e51cc25f8009002603740268da51b4617a46d3403d807e010c01e8d5f02e23512026c0dd000a18ac0b3920f0dc21d0cac0403b800a11cc0608006806b19cc33888768027001400186b10c8a001c00282730d6225b430a40098006004c0038447000a196c33086710cea1ac43258645228e11dc1e7800900b234cc68f8d2900ae348c17482bb0dd5004e0038447000a000c3588035007211dc23983cf0792191401d80590026378c6e08d6f01ba052c4b693a31b4609cc30a4013806a00e41e783c90076000c0268d6b0296001c223800508ee11cc358864500b236fc021807d0db21c1484580571b3a480400982fc809b010c0038447000a00e423b847300061ac4322805901ba013403d405984ea07e2026c6e1006a00e41e783c90076013402bc00500061ac487e8644809b010c00284730c56196c330867105d201346d68d691b42052c129805b18260d5c10d8056809b198432d82e90e86037402180050c5609440b3828306ae01340a591851ad9013606e804d1aee4e8c6f5404d8e86001431580dd04a20a0c1ab821b0cc2196c17484730ce2013402bc09f026a2f92026c67100830bbc6e8403b800a000c358864508ee001c3158df11b92484406e896d0dc2225c3a18de704a60a0c1ab87ca806b001400190a90013001c2768195000a000c35884730b6d001e02b804d0072001431580030ce219d43588477000e0f3c1ea86450012372c6f980dd24221b843a180352766195201ac0031b9601746f4825305060d5cabb400980061ac432283d5079e13fc23b862b0ce219d432a84bf2766048c02e80091b82370c6df83670866060c1d8876521561c5c01a80d7013205cc0b78db11ab235ec1808154806b060c03280032b6200ec6d882cd127500260048433006a378c8da9141242100d621980dd0306094c05b400981ba01946f78de52422060c12986dd1826002401a4007800a00e432f865b000e13cc020800f000e00e4002846d00ae013403280030ce619d47098dc91bce37f406e8253030610cc02c86d907c238548b1848d00f602dc6d5803f099a412c8b08d5280bf000c00286b10c89003e01c800508ce11dc00186b112da003c32240078072001400380030d62191413a865f12da063c3ca40078cb6197c00384f70072001423986710cea017c0f38de680bf196c32f800709ee001401c83c908e619c433a805f03ce37c202fc00500720134003805f0306196c32f84f708da11cc03280030ce619c433a804300da38546bb8dcd0986052c039810301ba094c1c390ff194a2a1436c854300b101b60028039000e017c32d865f09ee) (ReplayFast.packedGroup 6 0xec01a804708d2228a02ac311061e065c14f40538aae155475a40358076115401a40518a520112020c31b007900be18b802e8023004443180408007000c558404f80062ae2026c003090901260018474808f000c36f4043800624fa020c00318d100fe0018b10807b000c636403b8006346201cc003193100d60018cf6805f000c52d402d80062b6a00dc0031459004600180110036345c49a81a302ca2f04677802b033e301401680a31452066492d80d3023e055c0278cc52a06337a016c0030022006c49a802d00aa2ea41068498805b006c0088165005601c40cf82088053125c050401b800651da00ad50b01a5004600190c7187d002e0018c05181218146054009927607ec39995108007000caa5800b0012156c04f400380062acc008800b0012000c82887f70f5a158429f854125962a52008c00900060e4a005c00300162814263400b800628145124009800600245128ff303460042004c0110346497c08d80090afa086c0058009010a1fb47fc831b145e28a433c927306b212a2005c0850fda3fe43fa86d300c621245388a6b0cf2002a008c00301862a7a005d4dd24e612a4a8b818304a602b2004c01b0012068c51140098036000c00481a3153d002618f801b06ae552c4ff8837142a497c08d81350016283a001c01509160e3c00880850fde1ecc03180150052047c08e8009096a0e0499e90870005002600a8009005e00a4016811d1c7a4c84099402d80222f3a014c015002202143f787b300c612ec1c0933d03c228a2008c0850fde1ecc0318015002204b40e48597070212ec0df81130649000e5148c150636000c6324015871e004401a8085002a00a401687f101760aa401d803d007e2e7401c403f8cf2042201ecb33145500ee4318c42805b02143f787b300c60b74326803a8053005404287ef0f121ecc031802d03d60e1c16e81370c9a0ad4014402d802204b40088063010a1fbc3d9802d03924c3c5e08c1e807300540318011188e08144d7402d802a00d404287ed1ff21fbc3e28011007200b433c803b007a0c54622927305f60ee201ec315188500ee04287ef00c60e1c0f88028805b00e463580390022018c04287ef0f66162c99e8315005900e686380850fde1ecc031801101c5005600a8011006a31dc0808c7b0cf202143f882a9021231d200ac035002a00e45e08c3c807300545e08a6110c62f0453080850fde1f14035889c802b00d404287f50da6018c34d94130b0e068c00a8039059e2eaa01cc0850fea1b4c03180350b0e1a6ca0981a3002a0c5c6149519184500d600780088023001c004c03b006a004408a8063010a1fbc3d9930f0392002409640358022045404287ed1ff21fbc3e282b906ae00d401c803b0aea2ba433c860516960ee49398ae70a7e060c0d983e70d9a11f429a403b802200d408a8a29062e2f0457d4039806a004408a80850fde1ecc031857f261e2d2201ac0110346049a008c38f026a0044a498679159a17b404287ef0f66057456b819b0aea4cf4aa4930f1596127439c40118bda00443ef8525006a041c01c82a90bfd00e601a869b045e0bd41aa86f504b900d644685ec8067148c0224031814e17f405a824b014a4fa42684021a13a298a001c0030579007e00187cc803b000c1bd401980064ad2008c71f0021005e00180808023000c80392710a4a027c0089439003a00c41c782c88023122c1cd9261236e00448aa801907be23fc00b401989160e6c9308409002f05c429d4011808e49c4008801d05e6208429291b71e5e0e6c9308aab1f3e3b5c0018aab09161a6400c861f078a1aac7d58fbf01220a140008367152e3c5c0d4812b002d0076001801d08d646dc107815f28e6223c91e401d80060e6c98a9261091600741bf8751109500761cd880d24c246dc00c90d907bd006624588ff247a111c84a401380061aca007c0032715003623f814527e1002e86687ed1ff21fd4369867924e612a4a8b8b1b066a0ccc056400980064712003c003200d001607085648007002427f8007000a000c33986710d62197c00590d9001a191c00784bf22b2127c555887e801f1ac400286750006002433881e701d6076c0d1857c801b002c0048007000a000c33986710d620f44322948d155638046bb930310fd002e0048007000a000c33986710d62191486c800b01de0f440ed948d0afa2aac43f81a32add002e33a800700061ac432280090ce619c40058aab1c3637347078ddf0c620bdc0d180508017001486c9155000e1974a91890702e9002600380030d6219140058007000600240068e1680130014339865d0d620f640078b1f00120762007c00507b20f6c0038013001e386a009c007000a0f4c019400f800a000c6e68e0f0c621cfc6cb8df51c1e000c6e686b10842092c6a783ff04562c5a005c00700061ac4322800b000e385c001800d9b92043c70a400b801615a40068007291a001400580030d6219141ed83d90ce219d429684bf01d6062c0d280491c3635dc6e68e0f1c0237d46ef806704aa038421387fd06ba42ac00e8dea801b0f4c002400b800a002c1ed80050016196c32f8d7509ee384c1e88e15000e385c6fe948d0019002e005800f000e000c3588647000a19cc33883d31c025234555400f8016001c00186b10c8e001432f8e171b9235d42b78e131c1a37f412a843700ce)) (q (ReplayFast.packedGroup 6 0x139400c800d003600745d38bdd003e0aa401d802714461e2c0088bb280770c849b6801a803b0074018c025003500460188010803b006401d831b009e005c014877d00a1004624881650a760074008403180320594018805e806f183c431860f0089003602b801a8003000415c800c806b152c0284031aa96075c0344021aa9600c200dc00d00010056a7c804880130c6c0289281009d000600d801500ba016c01580530042019c0378051009e0124000903502ad000602d84ff008200fc01e8687062e4fc401a878700123fe43c98001099e16d4413803680df0174010806700b6014c01584ff02ae15843d3878900de285c51c93f1146d01be02d84ff0ac21e947fc8887002d008602e802100cd00ee18d803a8043016c01580170a82008202ec05d00b5008e01189c1008d01b62fb801e800b001405d406b800a1e82034c0050501019e00286b4800714840014065800600145834063800a4d82030c7ff0005017e00294f480bb14ac001405ba02a000a02cc74f0005015e348800280ab1a3400140538a52000a028c00514c5013e0028a60809b00145c44049800a286a023c005171901160028a6a808700146334041800a2fb201fc005131500f60028b56807700145324039800a2c2a01bc00517e100d60028be0804300140104033800a0332017c00514c20c549b68b6c805b4db45b7402b8a46000a014d0430005009ea2e8002804b22240014023800a52645a9401f800a15f200dd2770005006600180050a52071200bc005213d00361768005800a046c007886e800b000c00f8005004600cc5418317149a000c02284ff000a007c0138a85002e29cc54580691521001601181cd004a552c0018157004a008c18b801b05d600a40d18007000a213400180070046011427f90450f121e9c0158033001a115453a9503150100360d18023152600342ba8aa2800b000c01281a3000e008c18b8157008a13fc01490450f121e9c015878d0da61e1c315801b05d61a940168635000a18041e784eb0032172c01794631542556c53c402f8006006c175804509fe28fc2538a34805b000c0198157004a00a400d82eb005a28e451d8179148d00b60018023008a13fc82287910e9600b415194470b1a4c940068685153900b6001801b05d6008c2c78387288e28d2002c0030066006c1758045004613fc00f8eb30c6a18e446b944103ae095477683991e4a1cbc7e481cf0396556c2af8005070a02a451a402b8006001c0d1862b008a13fc54f8a5314ee2384a9a81d28053008c18b800308fe11f40148033149d00a6a72800702ca0664015819f0a761674008402782da000a012c00302da000c0118317006604440118317029e000c011831f062e006c175804509fe00949f887890f4e009c56f8aef002e15044708ae2804f008ca818a14804b008c04f80248037006c001808903bd006e0018fed00061aa434780230112006c012c317063e2bd200dc0030112007c23c80030112008c0ab801b0f85008e0128a1d0006008c4a1816d144600a401694d91fda2f2c5b08027013e02e2016c003005a05b405780031452008c0b68a23008a13fc0348296805b000c0148a29004605b4511804509fe00b4034954b179500b6014954b178d00a60018a290046250c0b68a23003e011427f8029175601a45d380271fda2d6c04f872d16d9009e001802302da288c02284ff060e534c22780268053000c51485750046011427f847f070e00a4016868b264a0a841538b79000605b404f816524ba0222016c0031fda2d9a014c0030046011427f945b0f121e9c0b68a230a821582011c023144100960018007005200940b68017158e288c4a18fed01d900a6001816d002e0462012c00302da005c003802316de0c6456740238066000a00fc0510005006600181fd003219a4a16401b800604ac02284ff01f5005699480028027037c001400ba2da000e00d800b000600ba005c00b00910046201853a80170c7c001800b0346000c04f400b807e0c6c016400382ca001c008817500061eac62493c10a6e412c48286650cda007ca2c83de8007000c0d18025002606840054013861e0c34105866d11aa153c29b40118006068c01280a3013a00442a780130aa20052009c003034600940518011013a002a008cc49005214da005c0030346006c003854f0dda00ec0204003802e003caa58003002215d40b28035002600aca37819f007222040118321006e1eac29d853f08fa19b445f83110402500c00d82a3001500de011832102ca004c015819f28de004401a83e701265164a1a94ad15ca013c1f98443006e3124332866901424dcc2e84023802600440b28035061a19b429d8537006e0f9c29f9323009d004e0b28013007a0c3c18682390cda0ac40ba853b0a6e2024221802319aa0324090403d82ca00d4190803b06062d340c4803d0f564d84879403d80220f9ca56804f0d2a0074847403b864200440b283110cda199c33582a90a7614dc1f3945900aa220ca5682710ba2013a01ac00f007a059400b8035008651bc0cf80370cda0c44094820d0782214a01bc02b033e00e4a37853b0a6e5164a1a8809088600dc2c294a1074900e624880530a6d00d601c8165009e552c00183f7001e00ec01a8011008e015c0c683e72622013201cc017007100f601e831b0035015e001804f0ae6) (q (ReplayFast.packedGroup 4 0x3c18f8038800f00640028033000a055c08b800d002e00dc01480270032001400b800900cd00160038a25002e001451380370062006400b80291442287c1958a22800b000400b802914420154030800b00ca288c036801909fe15045ec927b0ac21e2419087a51ff2209c3008bbb005e1af49b68004800f497c00040038c5600060ab80190002004408b8032800300a400c80010062001c190802f000200c45118007002a000c009804c800700040188007002a0c849b685bd0062288c000832700062dda00ac321176e0144193802c800f0c840038022802700f4023400780c633544674003809628a2000c0010032001c0018a2317ba2e9c287927b00522eca003c015002e000c0148a230026113c003806b0041004e0e88a20800f006422a8b9124fa2e3a001c003004a0752001c0030026001c0128b5c802700945b340078032001c0128b5a800f28a434180070d720184a1440078a0a200c3c48007004a2d64a2d954b16c10046006802700320074511801300360aa400680170056007c1d48a1f06560042015c019003a007c009806100aa006c51182a9002e287c3be801180222882009c01d001a009c511803b002600ac01f80350efa504201fc01905ad00ee00e800d0076011c02c8019009e009c511802b00a200f6065832a8077) (ReplayFast.packedGroup 0 0x50636000c000800f17be001c00280610086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35187 : (runProg 6 (evenMask 217) (s35187,get4 s35187 0) p35187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h76 h78 h80 h84 h90 h100 h109 h116 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u110 := (R u126 (R u109 (R u78 Z2384 78) 109) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s35187 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,(R (R Z5059 u20 20) u84 84),Z1023,Z1023⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5498 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2825,(R Z6646 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4228,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1205 u20 20),(R (R (R Z5147 u20 20) u84 84) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2091 57),Z5736,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3029 57),Z7005,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4563,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,Z5236,Z1461,Z1461⟩,⟨Z2243,(R Z5858 u117 117),Z2243,Z2243⟩,⟨Z3415,Z7377,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4793 u76 76) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R Z5345 u90 90),Z1712,Z1712⟩,⟨(R u121 Z2541 121),(R Z6286 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3690,Z7714,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4022 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R (R (R Z5079 u20 20) u84 84) u90 90),Z1079,Z1079⟩,⟨(R Z1976 u110 110),Z5544,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6738 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z289,(R Z4291 u90 90),Z289,Z289⟩,⟨Z1235,(R (R Z5173 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2145,Z5758,Z2145,Z2145⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7103,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4671 u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1553,Z5271,Z1553,Z1553⟩,⟨Z2274,Z5974,Z2274,Z2274⟩,⟨Z3489,Z7553,Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z4828 u76 76),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R u100 Z1752 100),(R Z5375 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2608 u116 116),Z6414,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3755,(R Z7747 u28 28),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1121,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1121,Z1121⟩,⟨(R u71 Z2016 71),(R Z5586 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2920,Z6878,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z324 71),Z4363,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),(R (R Z5190 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2194,(R Z5782 u127 127),Z2194,Z2194⟩,⟨Z3318,Z7222,Z3318,Z3318⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1582,(R Z5303 u117 117),Z1582,Z1582⟩,⟨Z2407,Z6058,Z2407,Z2407⟩,⟨Z3547,(R (R Z7595 u28 28) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z853 65),(R Z4861 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1797 100),(R Z5401 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2657,Z6502,Z2657,Z2657⟩,⟨Z3800,Z7776,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4170 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),(R (R Z5117 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2056 u36 36),Z5640,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z2953 121),Z6900,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4435,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1389,Z5209,Z1389,Z1389⟩,⟨Z2224,(R (R Z5813 u117 117) u127 127),Z2224,Z2224⟩,⟨Z3357,Z7275,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z631 78),(R Z4769 u76 76),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u80 Z1649 80),(R Z5321 u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6142,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3641,Z7660,Z3641,Z3641⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4886 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5418,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6566 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3830,Z7833,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1049,(R (R Z5066 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1954,Z5506,Z1954,Z1954⟩,⟨Z2830,(R Z6666 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4246,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1212,(R (R Z5152 u20 20) u84 84),Z1212,Z1212⟩,⟨(R u121 Z2112 121),Z5741,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3033 57),Z7018,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4587 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1490,Z5241,Z1490,Z1490⟩,⟨Z2249,(R Z5863 u117 117),Z2249,Z2249⟩,⟨Z3425,Z7508,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1731,(R Z5349 u90 90),Z1731,Z1731⟩,⟨(R Z2556 u117 117),Z6366,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3708,(R Z7733 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4034 u76 76) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u30 Z1087 30),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1986 7),(R Z5550 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6808 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z296,(R Z4306 u90 90),Z296,Z296⟩,⟨(R u121 Z1274 121),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5769,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7133 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z500,(R Z4691 u127 127),Z500,Z500⟩,⟨Z1560,(R Z5276 u127 127),Z1560,Z1560⟩,⟨(R u100 Z2282 100),Z5994,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3500,Z7571,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4834 u76 76) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,(R Z5380 u90 90),Z1757,Z1757⟩,⟨Z2613,Z6430,Z2613,Z2613⟩,⟨Z3760,(R Z7751 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4137 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1127 u94 94),(R (R Z5102 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),Z5608,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6888,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4394,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1372,(R Z5195 u90 90),Z1372,Z1372⟩,⟨Z2204,Z5786,Z2204,Z2204⟩,⟨Z3323,Z7233,Z3323,Z3323⟩⟩,⟨⟨Z550,(R (R (R Z4755 u20 20) u76 76) u84 84),Z550,Z550⟩,⟨Z1591,(R Z5307 u117 117),Z1591,Z1591⟩,⟨Z2426,Z6078,Z2426,Z2426⟩,⟨Z3566,Z7615,Z3566,Z3566⟩⟩,⟨⟨Z864,(R Z4866 u76 76),Z864,Z864⟩,⟨(R u100 Z1845 100),(R Z5406 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2661 u116 116),Z6518,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3806,(R Z7810 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4179 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5122 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2064,(R Z5648 u117 117),Z2064,Z2064⟩,⟨(R u121 Z2961 121),Z6931,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4455 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,(R Z5218 u117 117),Z1393,Z1393⟩,⟨Z2230,Z5841,Z2230,Z2230⟩,⟨Z3375,Z7280,Z3375,Z3375⟩⟩,⟨⟨(R u109 Z641 109),(R Z4775 u76 76),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1666 1),(R Z5327 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2487 80),Z6182,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3647,Z7669,Z3647,Z3647⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4890 u76 76) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1893 u45 45),Z5434,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2738,Z6590,Z2738,Z2738⟩,⟨Z3840,Z7845,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3988 u76 76) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1070,(R (R Z5070 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1962,Z5514,Z1962,Z1962⟩,⟨Z2839,Z6686,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4251 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1224,(R (R (R Z5156 u20 20) u84 84) u127 127),Z1224,Z1224⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5746 u127 127),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z3048 121),Z7040,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z436,Z4611,Z436,Z436⟩,⟨(R (R Z1498 u94 94) u125 125),Z5245,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2258,(R Z5867 u127 127),Z2258,Z2258⟩,⟨Z3437,(R Z7526 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4812 u76 76) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1738 u36 36),(R Z5364 u90 90),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6382,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3715,(R Z7738 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4042 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,(R (R Z5088 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5570,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2888,(R Z6839 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4311 u90 90) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1280 121),(R (R Z5181 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,(R Z5773 u127 127),Z2171,Z2171⟩,⟨(R u126 Z3204 126),Z7163,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z517,(R Z4714 u117 117),Z517,Z517⟩,⟨Z1569,Z5282,Z1569,Z1569⟩,⟨(R u109 Z2334 109),Z6010,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3506,Z7584,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z827 1),(R Z4849 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1787 u36 36),(R (R Z5386 u90 90) u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2625,Z6450,Z2625,Z2625⟩,⟨Z3775,(R Z7759 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4147 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),(R (R Z5108 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2032,Z5614,Z2032,Z2032⟩,⟨(R u57 Z2941 57),Z6892,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4406 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1377,(R Z5201 u90 90),Z1377,Z1377⟩,⟨Z2212,Z5799,Z2212,Z2212⟩,⟨Z3333,Z7244,Z3333,Z3333⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R (R Z4761 u20 20) u76 76) u84 84),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R Z1603 u127 127),(R Z5311 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u109 Z2431 109),Z6098,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3609,(R Z7630 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R Z887 u20 20),(R Z4871 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1851 100),(R Z5410 u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2665,(R Z6534 u28 28),Z2665,Z2665⟩,⟨Z3822,Z7822,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4187 u20 20) u84 84) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2072,Z5710,Z2072,Z2072⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6964,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4466 u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5222,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2235,(R (R Z5849 u117 117) u127 127),Z2235,Z2235⟩,⟨Z3382,Z7287,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z683 78),(R Z4782 u76 76),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1694 65),(R Z5333 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z6206,Z2507,Z2507⟩,⟨Z3663,(R Z7688 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z954,(R Z4895 u76 76),Z954,Z954⟩,⟨(R u109 Z1902 109),(R Z5442 u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6614,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4010 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1075 u117 117),(R (R (R Z5074 u20 20) u84 84) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1971 u110 110),(R Z5520 u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2851,(R Z6702 u116 116),Z2851,Z2851⟩⟩,⟨⟨(R Z269 u14 14),(R Z4278 u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1231 u84 84),(R (R Z5162 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5752 u127 127),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z3069 u127 127),Z7049,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z461 u14 14),Z4651,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5266,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2269,(R Z5872 u127 127),Z2269,Z2269⟩,⟨Z3445,(R Z7530 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R Z4820 u76 76),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨Z1746,(R Z5370 u90 90),Z1746,Z1746⟩,⟨Z2593,Z6398,Z2593,Z2593⟩,⟨Z3732,(R Z7743 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4122 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1112,(R (R Z5093 u20 20) u84 84),Z1112,Z1112⟩,⟨(R u71 Z2007 71),(R Z5576 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z6846 u28 28) u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4342,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1341,(R (R Z5185 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2186,Z5777,Z2186,Z2186⟩,⟨(R (R Z3233 u61 61) u64 64),Z7208,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z535,Z4723,Z535,Z535⟩,⟨Z1578,Z5296,Z1578,Z1578⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6030,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3522,(R Z7591 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z845 65),(R Z4854 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,(R Z5397 u90 90),Z1791,Z1791⟩,⟨Z2651,Z6478,Z2651,Z2651⟩,⟨Z3782,(R Z7763 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4154 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R (R Z5112 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2050,(R Z5621 u117 117),Z2050,Z2050⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6896,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4415,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,(R Z5205 u90 90),Z1384,Z1384⟩,⟨Z2220,Z5804,Z2220,Z2220⟩,⟨Z3351,Z7261,Z3351,Z3351⟩⟩,⟨⟨(R Z625 u45 45),(R (R (R Z4765 u20 20) u76 76) u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u30 Z1608 30),(R Z5316 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2452 u127 127),Z6126,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3620,(R Z7644 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4875 u76 76) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1859 100),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2677,(R Z6550 u28 28),Z2677,Z2677⟩,⟨Z3826,Z7827,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4215,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1182,(R (R Z5143 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2076,Z5715,Z2076,Z2076⟩,⟨(R u57 Z3019 57),(R Z6993 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4547,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,Z5229,Z1447,Z1447⟩,⟨Z2239,(R Z5853 u117 117),Z2239,Z2239⟩,⟨Z3388,(R Z7322 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4786 u76 76) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R Z5339 u90 90) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2516 57),Z6246,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3671,(R (R Z7695 u28 28) u116 116),Z3671,Z3671⟩⟩,⟨⟨(R Z966 u84 84),(R Z4901 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1925,Z5479,Z1925,Z1925⟩,⟨(R u126 Z2815 126),Z6630,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1032,(R (R Z5060 u20 20) u84 84),Z1032,Z1032⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5502 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2826,Z6650,Z2826,Z2826⟩⟩,⟨⟨Z194,Z4231,Z194,Z194⟩,⟨(R Z1207 u20 20),(R (R Z5148 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2093 57),Z5738,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3030 57),Z7009,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4579,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1484,Z5237,Z1484,Z1484⟩,⟨Z2245,(R (R Z5859 u117 117) u127 127),Z2245,Z2245⟩,⟨Z3420,Z7378,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4794 u76 76) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1718,(R Z5346 u90 90),Z1718,Z1718⟩,⟨(R u121 Z2542 121),Z6354,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,Z7717,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4023 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u30 Z1081 30),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1977,(R Z5547 u117 117),Z1977,Z1977⟩,⟨(R Z2874 u117 117),(R Z6754 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4294 u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u57 Z1239 57),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z5759,Z2151,Z2151⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7104,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z493,(R Z4679 u117 117),Z493,Z493⟩,⟨Z1554,(R Z5273 u117 117),Z1554,Z1554⟩,⟨(R u100 Z2276 100),Z5978,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3491,Z7557,Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R Z4829 u76 76),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R u100 Z1753 100),(R Z5376 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2610 u116 116),Z6418,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3756,(R Z7748 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4130 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1123 u94 94),(R (R Z5099 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),(R Z5604 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6884,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4366 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1366 u28 28),(R (R (R Z5191 u20 20) u84 84) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2196,(R Z5783 u117 117),Z2196,Z2196⟩,⟨Z3319,Z7223,Z3319,Z3319⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1584,Z5304,Z1584,Z1584⟩,⟨Z2409,(R Z6062 u28 28),Z2409,Z2409⟩,⟨Z3550,(R Z7596 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),(R Z4862 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1799 100),(R (R Z5402 u90 90) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2658,Z6506,Z2658,Z2658⟩,⟨Z3801,Z7777,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4171 u20 20) u84 84),Z88,Z88⟩,⟨(R u71 Z1158 71),(R (R Z5118 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2057 100),(R Z5642 u127 127),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2955 121),Z6910,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4443,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1390,Z5211,Z1390,Z1390⟩,⟨Z2225,Z5814,Z2225,Z2225⟩,⟨Z3359,Z7277,Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u78 Z632 78) 109),(R Z4770 u76 76),(R u109 (R u78 Z632 78) 109),(R u109 (R u78 Z632 78) 109)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5322 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6154,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3642,Z7663,Z3642,Z3642⟩⟩,⟨⟨Z917,(R Z4887 u76 76),Z917,Z917⟩,⟨(R (R u100 Z1869 100) u116 116),Z5425,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6570,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨Z3833,Z7834,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1051,(R (R Z5067 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1956,(R Z5508 u127 127),Z1956,Z1956⟩,⟨Z2832,Z6670,Z2832,Z2832⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4247,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1217,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1217,Z1217⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5743 u117 117),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z3034 57),Z7021,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4594,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5242,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2252,(R Z5864 u117 117),Z2252,Z2252⟩,⟨Z3427,Z7518,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4800 u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1734 u36 36),(R Z5350 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2560,Z6370,Z2560,Z2560⟩,⟨Z3710,(R Z7734 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4036 u76 76) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R (R (R Z5085 u20 20) u84 84) u90 90),Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z5552,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2878,Z6815,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z304 7),(R Z4307 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),(R (R Z5178 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5770 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),(R (R Z7135 u28 28) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z503,(R Z4694 u117 117),Z503,Z503⟩,⟨Z1563,Z5279,Z1563,Z1563⟩,⟨(R u100 Z2285 100),Z5998,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3501,Z7577,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z817 1),(R Z4835 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R (R Z5381 u90 90) u127 127),Z1758,Z1758⟩,⟨Z2619,Z6434,Z2619,Z2619⟩,⟨Z3761,(R (R Z7752 u28 28) u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4138 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1128 u94 94),(R (R Z5104 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),Z5610,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6889,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4398,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1373,(R Z5197 u90 90),Z1373,Z1373⟩,⟨Z2206,(R Z5787 u127 127),Z2206,Z2206⟩,⟨Z3326,Z7234,Z3326,Z3326⟩⟩,⟨⟨Z555,(R (R (R Z4757 u20 20) u76 76) u84 84),Z555,Z555⟩,⟨Z1600,(R Z5308 u117 117),Z1600,Z1600⟩,⟨(R Z2427 u45 45),Z6082,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3570,Z7623,Z3570,Z3570⟩⟩,⟨⟨Z873,(R (R Z4867 u76 76) u127 127),Z873,Z873⟩,⟨(R u100 Z1846 100),(R (R Z5407 u90 90) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2662 u116 116),Z6522,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3808,Z7818,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4182 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2067 100),(R (R Z5649 u117 117) u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2962 121),(R Z6949 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4459,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1427,Z5219,Z1427,Z1427⟩,⟨Z2232,Z5844,Z2232,Z2232⟩,⟨Z3376,Z7283,Z3376,Z3376⟩⟩,⟨⟨(R u109 Z644 109),(R Z4777 u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1672 1),(R Z5329 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2489 80),Z6190,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3649,Z7672,Z3649,Z3649⟩⟩,⟨⟨(R Z941 u20 20),(R Z4891 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1894,Z5437,Z1894,Z1894⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6594 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3854,(R Z7846 u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3990 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1072 u117 117),(R (R Z5071 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1963,Z5515,Z1963,Z1963⟩,⟨Z2848,Z6690,Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4254 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1228,(R (R Z5158 u20 20) u84 84),Z1228,Z1228⟩,⟨(R u121 Z2123 121),(R Z5747 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3058 121),(R Z7043 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z440,Z4614,Z440,Z440⟩,⟨(R Z1499 u125 125),(R Z5246 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2261,(R Z5868 u127 127),Z2261,Z2261⟩,⟨Z3439,(R Z7527 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z748 71),(R Z4813 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1739 100),(R Z5366 u90 90),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6386,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3716,(R (R Z7739 u28 28) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4046 u76 76) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,(R (R Z5089 u20 20) u84 84),Z1106,Z1106⟩,⟨(R u7 Z1995 7),(R Z5573 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2897,(R Z6841 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z316 7),Z4314,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u30 Z1293 30),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2177,Z5774,Z2177,Z2177⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z7165 u116 116),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z518,(R Z4715 u117 117),Z518,Z518⟩,⟨Z1571,Z5283,Z1571,Z1571⟩,⟨(R u109 Z2336 109),Z6014,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3517,(R Z7588 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z828 1),(R Z4850 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1788 u36 36),(R Z5387 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2629,(R Z6454 u28 28),Z2629,Z2629⟩,⟨Z3776,(R Z7760 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4150 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),(R (R Z5109 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2033,Z5615,Z2033,Z2033⟩,⟨(R u57 Z2945 57),Z6893,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4407 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1378,(R Z5202 u90 90),Z1378,Z1378⟩,⟨Z2213,Z5800,Z2213,Z2213⟩,⟨Z3335,(R Z7253 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z599,(R (R (R Z4762 u20 20) u76 76) u84 84),Z599,Z599⟩,⟨(R Z1604 u127 127),(R Z5312 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2432,Z6102,Z2432,Z2432⟩,⟨Z3610,Z7631,Z3610,Z3610⟩⟩,⟨⟨Z897,(R (R Z4872 u76 76) u117 117),Z897,Z897⟩,⟨(R u100 Z1853 100),(R (R Z5411 u90 90) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2667,(R Z6538 u28 28),Z2667,Z2667⟩,⟨Z3823,Z7823,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4192 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5138 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2073 100),Z5711,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6975,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4467 u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5225,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2236,Z5850,Z2236,Z2236⟩,⟨Z3384,(R Z7288 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R (R Z4783 u76 76) u127 127),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u65 Z1695 65),(R Z5334 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z6214,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3665,(R Z7690 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z958,(R (R Z4897 u76 76) u127 127),Z958,Z958⟩,⟨(R u109 Z1908 109),(R Z5472 u127 127),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u126 Z2809 126),Z6618,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4013 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1076,Z1076⟩,⟨(R Z1972 u110 110),Z5532,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2857,(R Z6710 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z270,(R Z4280 u90 90),Z270,Z270⟩,⟨Z1232,(R (R Z5163 u20 20) u84 84),Z1232,Z1232⟩,⟨Z2136,Z5754,Z2136,Z2136⟩,⟨Z3071,Z7050,Z3071,Z3071⟩⟩,⟨⟨(R Z462 u14 14),(R Z4659 u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5267 u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u100 Z2270 100),Z5954,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3446,Z7546,Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R (R Z4822 u76 76) u117 117),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u100 Z1749 100),(R Z5371 u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2596,Z6402,Z2596,Z2596⟩,⟨Z3750,(R Z7744 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4123 u20 20) u84 84),Z35,Z35⟩,⟨Z1114,(R (R Z5095 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R Z5577 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2907,(R Z6847 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u71 Z320 71),Z4350,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1358,Z1358⟩,⟨(R Z2187 u110 110),(R Z5779 u117 117),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7210,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z538,(R Z4730 u127 127),Z538,Z538⟩,⟨Z1579,(R Z5297 u127 127),Z1579,Z1579⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6038,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3524,(R Z7592 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4855 u76 76) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1793 100),(R Z5398 u90 90),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2652,(R Z6486 u116 116),Z2652,Z2652⟩,⟨Z3786,(R (R Z7764 u28 28) u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4155 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),(R (R Z5113 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2052 u36 36),Z5623,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2949 121),Z6897,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4418 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1386,(R Z5206 u90 90),Z1386,Z1386⟩,⟨Z2221,Z5805,Z2221,Z2221⟩,⟨Z3352,Z7267,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z626 78),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1637,(R Z5317 u90 90),Z1637,Z1637⟩,⟨Z2454,(R Z6130 u28 28),Z2454,Z2454⟩,⟨Z3632,(R Z7645 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R Z913 u84 84),(R Z4883 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1862 100),(R Z5415 u90 90),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2687 u36 36),(R Z6554 u28 28),(R Z2687 u36 36),(R Z2687 u36 36)⟩,⟨Z3827,Z7829,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4219,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1197,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1197,Z1197⟩,⟨Z2080,(R Z5716 u127 127),Z2080,Z2080⟩,⟨(R u57 Z3020 57),(R Z6994 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4554,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1449 30),(R Z5231 u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2240,Z5854,Z2240,Z2240⟩,⟨Z3390,Z7339,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4789 u76 76) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z5341 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),Z6250,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3675,(R Z7696 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4903 u76 76) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1928,Z5488,Z1928,Z1928⟩,⟨(R u126 Z2816 126),Z6634,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1044,(R (R Z5063 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1951,(R Z5504 u117 117),Z1951,Z1951⟩,⟨Z2827,Z6654,Z2827,Z2827⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4239 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1208 u20 20),(R (R Z5150 u20 20) u84 84),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 Z2097 57),(R Z5739 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3031 57),Z7016,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4582,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1485,Z5238,Z1485,Z1485⟩,⟨Z2246,(R Z5861 u127 127),Z2246,Z2246⟩,⟨Z3422,Z7388,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4796 u76 76) u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1720,(R Z5347 u90 90),Z1720,Z1720⟩,⟨(R u121 Z2547 121),Z6358,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,Z7719,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4024 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1082,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z5548,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6760,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4298 u90 90) u117 117),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u57 Z1244 57),(R (R Z5175 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5760 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3107,Z7114,Z3107,Z3107⟩⟩,⟨⟨Z496,Z4683,Z496,Z496⟩,⟨Z1556,Z5274,Z1556,Z1556⟩,⟨(R u100 Z2279 100),Z5986,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3495,(R Z7559 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4831 u76 76),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u100 Z1754 100),(R (R Z5378 u90 90) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2611,Z6422,Z2611,Z2611⟩,⟨Z3758,(R Z7749 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4131 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1124 u94 94),(R (R Z5100 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),Z5605,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6885,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4380,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1369,(R Z5193 u90 90),Z1369,Z1369⟩,⟨Z2198,(R Z5784 u117 117),Z2198,Z2198⟩,⟨Z3321,Z7224,Z3321,Z3321⟩⟩,⟨⟨Z545,(R (R (R Z4753 u20 20) u76 76) u84 84),Z545,Z545⟩,⟨Z1585,Z5305,Z1585,Z1585⟩,⟨Z2411,Z6070,Z2411,Z2411⟩,⟨Z3551,Z7601,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z856 65),(R Z4863 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1805,(R Z5403 u90 90),Z1805,Z1805⟩,⟨Z2659,Z6510,Z2659,Z2659⟩,⟨Z3803,Z7787,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4177 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5120 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2061 100),(R Z5643 u117 117),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2956 121),Z6912,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4447,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1391,Z5212,Z1391,Z1391⟩,⟨Z2226,(R Z5839 u117 117),Z2226,Z2226⟩,⟨Z3372,Z7278,Z3372,Z3372⟩⟩,⟨⟨(R u109 (R u78 Z635 78) 109),(R Z4771 u76 76),(R u109 (R u78 Z635 78) 109),(R u109 (R u78 Z635 78) 109)⟩,⟨Z1659,(R Z5325 u90 90),Z1659,Z1659⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6162 u116 116),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3644,Z7667,Z3644,Z3644⟩⟩,⟨⟨Z935,(R (R Z4888 u76 76) u127 127),Z935,Z935⟩,⟨(R (R u100 Z1870 100) u116 116),Z5429,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2732,Z6574,Z2732,Z2732⟩,⟨Z3835,Z7837,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3983 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1054,(R (R Z5068 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1957,Z5510,Z1957,Z1957⟩,⟨Z2833,Z6674,Z2833,Z2833⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1222,(R (R Z5154 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u121 Z2117 121),Z5744,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),Z7023,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4602,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5243 u117 117),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2254,(R (R Z5865 u117 117) u127 127),Z2254,Z2254⟩,⟨Z3428,(R Z7522 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z742 71),(R Z4806 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1735 u36 36),(R (R Z5351 u90 90) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2564,Z6374,Z2564,Z2564⟩,⟨Z3712,(R Z7736 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4039 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u30 Z1093 30),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u7 Z1990 7),Z5553,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2884,Z6825,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z306 7),(R Z4308 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2164,Z5771,Z2164,Z2164⟩,⟨(R Z3121 u116 116),Z7141,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z514,(R Z4706 u127 127),Z514,Z514⟩,⟨Z1564,Z5280,Z1564,Z1564⟩,⟨(R Z2291 u76 76),Z6002,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3503,(R Z7578 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z823 1),(R Z4836 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,(R Z5383 u90 90),Z1763,Z1763⟩,⟨Z2620,(R Z6442 u116 116),Z2620,Z2620⟩,⟨Z3762,(R Z7753 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4139 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R (R Z5105 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2024,Z5611,Z2024,Z2024⟩,⟨(R u57 Z2939 57),Z6890,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4399,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1375,(R Z5198 u90 90),Z1375,Z1375⟩,⟨Z2207,(R Z5788 u127 127),Z2207,Z2207⟩,⟨Z3327,Z7241,Z3327,Z3327⟩⟩,⟨⟨Z561,(R (R (R Z4758 u20 20) u76 76) u84 84),Z561,Z561⟩,⟨(R Z1601 u127 127),(R (R Z5309 u117 117) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u109 Z2428 109),Z6086,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3572,Z7624,Z3572,Z3572⟩⟩,⟨⟨Z882,(R Z4869 u76 76),Z882,Z882⟩,⟨(R u100 Z1848 100),(R (R Z5408 u90 90) u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2663 u116 116),(R Z6526 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3818,Z7819,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4183 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5124 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2068 100),(R Z5652 u127 127),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2963 121),Z6955,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4462,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5220,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2233,(R Z5846 u127 127),Z2233,Z2233⟩,⟨Z3378,(R Z7285 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z4778 u76 76),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u65 Z1689 65),(R Z5330 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u80 Z2498 80),(R Z6194 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3651,Z7674,Z3651,Z3651⟩⟩,⟨⟨(R Z942 u20 20),(R Z4892 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1897 u45 45),Z5438,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6598,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3858,(R Z7852 u116 116),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3994 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1073 u117 117),(R (R (R Z5072 u20 20) u84 84) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1966,(R Z5517 u117 117),Z1966,Z1966⟩,⟨Z2849,(R Z6694 u116 116),Z2849,Z2849⟩⟩,⟨⟨Z247,(R Z4260 u90 90),Z247,Z247⟩,⟨(R Z1229 u84 84),(R (R Z5159 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2125 121),(R (R Z5749 u117 117) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3059 121),Z7046,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z443,(R Z4618 u127 127),Z443,Z443⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5264 u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2264 u36 36),(R Z5869 u117 117),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3441,(R Z7528 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z749 71),(R Z4816 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1740 100),(R Z5367 u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6390,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3722,(R Z7740 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4047 u76 76) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R (R Z5091 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z5574,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6844 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4318,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 Z1305 30),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2183 u110 110),(R Z5775 u117 117),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3231,Z7167,Z3231,Z3231⟩⟩,⟨⟨Z519,(R Z4716 u117 117),Z519,Z519⟩,⟨Z1572,Z5292,Z1572,Z1572⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z6022 u116 116),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3519,(R Z7589 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z840 65),(R Z4852 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1789 u36 36),(R Z5388 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2632,Z6462,Z2632,Z2632⟩,⟨Z3778,(R (R Z7761 u28 28) u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4152 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),(R (R Z5110 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,(R Z5616 u127 127),Z2044,Z2044⟩,⟨(R u57 Z2946 57),Z6894,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,Z4410,Z334,Z334⟩,⟨Z1379,(R Z5203 u90 90),Z1379,Z1379⟩,⟨Z2217,(R Z5801 u127 127),Z2217,Z2217⟩,⟨Z3337,(R Z7254 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4763 u20 20) u76 76) u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1605 u127 127),(R Z5313 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u109 Z2438 109),Z6114,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3611,Z7636,Z3611,Z3611⟩⟩,⟨⟨Z909,(R Z4873 u76 76),Z909,Z909⟩,⟨(R u100 Z1855 100),(R (R Z5412 u90 90) u117 117),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2668,(R Z6542 u28 28),Z2668,Z2668⟩,⟨Z3824,Z7824,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z141,Z4200,Z141,Z141⟩,⟨(R u71 Z1175 71),(R (R Z5139 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2074 100),(R Z5713 u117 117),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6978,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4513,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5226,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2237,(R Z5851 u127 127),Z2237,Z2237⟩,⟨Z3385,Z7289,Z3385,Z3385⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z4784 u76 76) u90 90),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u65 Z1698 65),(R Z5335 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),Z6218,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3666,(R Z7692 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z961,(R (R Z4899 u76 76) u117 117),Z961,Z961⟩,⟨(R Z1920 u117 117),Z5474,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2812 126),(R Z6622 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4014 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1077,Z1077⟩,⟨(R Z1974 u110 110),Z5536,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2858,Z6713,Z2858,Z2858⟩⟩,⟨⟨(R u78 Z287 78),(R Z4286 u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1233 u84 84),(R (R (R Z5164 u20 20) u84 84) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2138,Z5755,Z2138,Z2138⟩,⟨(R (R Z3092 u58 58) u64 64),Z7091,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z473 78),Z4666,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5268,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2271,Z5958,Z2271,Z2271⟩,⟨Z3447,Z7547,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z794 80),(R Z4823 u76 76),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u100 Z1750 100),(R (R Z5372 u90 90) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2605,Z6406,Z2605,Z2605⟩,⟨Z3752,(R Z7745 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1115,(R (R Z5096 u20 20) u84 84),Z1115,Z1115⟩,⟨(R u71 Z2012 71),(R Z5580 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2908,Z6866,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z321 71),Z4359,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1362 u28 28),(R (R (R Z5187 u20 20) u84 84) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2188 u110 110),Z5780,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7211,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4731 u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1580,Z5301,Z1580,Z1580⟩,⟨(R (R u109 Z2347 109) u125 125),Z6046,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3545,(R Z7593 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z849 65),(R Z4857 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1794 100),(R (R Z5399 u90 90) u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2655,(R Z6494 u28 28),Z2655,Z2655⟩,⟨Z3789,(R Z7765 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4162 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2053 u36 36),Z5638,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2951 121),Z6898,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4419 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1387,(R (R Z5207 u90 90) u127 127),Z1387,Z1387⟩,⟨Z2222,(R Z5810 u127 127),Z2222,Z2222⟩,⟨Z3353,Z7272,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z628 78),(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u80 Z1638 80),(R Z5318 u90 90),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2459,Z6134,Z2459,Z2459⟩,⟨Z3633,(R Z7648 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4884 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R u100 Z1865 100) u116 116),(R (R Z5416 u90 90) u127 127),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6558 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3828,(R Z7830 u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4226,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1198,(R (R Z5145 u20 20) u84 84),Z1198,Z1198⟩,⟨Z2083,Z5718,Z2083,Z2083⟩,⟨(R u57 Z3021 57),(R Z6997 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4561,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1455 30),Z5232,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2241,(R Z5856 u127 127),Z2241,Z2241⟩,⟨Z3412,Z7349,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4790 u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R Z5342 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2524 57),(R Z6254 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3677,Z7701,Z3677,Z3677⟩⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1931,Z5489,Z1931,Z1931⟩,⟨(R u126 Z2818 126),Z6638,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1046,(R (R Z5064 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1953,(R (R Z5505 u117 117) u127 127),Z1953,Z1953⟩,⟨Z2828,Z6658,Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4243,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1210,(R (R Z5151 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u57 Z2099 57),Z5740,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3032 57),Z7017,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4586 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,Z5240,Z1487,Z1487⟩,⟨Z2248,(R Z5862 u127 127),Z2248,Z2248⟩,⟨Z3424,(R Z7491 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4797 u76 76) u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1729,(R (R Z5348 u90 90) u117 117),Z1729,Z1729⟩,⟨(R u121 Z2548 121),(R Z6362 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,Z7723,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4030 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 Z1084 30),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1984 7),Z5549,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2876 u127 127),Z6761,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4303 u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u57 Z1248 57),(R (R Z5176 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5768,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7124,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z499,Z4686,Z499,Z499⟩,⟨Z1557,Z5275,Z1557,Z1557⟩,⟨Z2280,(R Z5990 u28 28),Z2280,Z2280⟩,⟨Z3498,(R Z7568 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z811,(R Z4832 u76 76),Z811,Z811⟩,⟨Z1755,(R Z5379 u90 90),Z1755,Z1755⟩,⟨(R Z2612 u116 116),Z6426,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3759,(R Z7750 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4134 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1126 u94 94),(R (R (R Z5101 u20 20) u84 84) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),(R Z5607 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2928 u128 128),Z6887,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4386,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1370,(R Z5194 u90 90),Z1370,Z1370⟩,⟨Z2200,(R (R Z5785 u117 117) u127 127),Z2200,Z2200⟩,⟨Z3322,Z7231,Z3322,Z3322⟩⟩,⟨⟨Z548,(R (R (R Z4754 u20 20) u76 76) u84 84),Z548,Z548⟩,⟨Z1590,(R Z5306 u127 127),Z1590,Z1590⟩,⟨(R Z2423 u45 45),Z6074,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3564,Z7613,Z3564,Z3564⟩⟩,⟨⟨Z859,(R (R Z4864 u76 76) u117 117),Z859,Z859⟩,⟨Z1817,(R Z5405 u90 90),Z1817,Z1817⟩,⟨(R Z2660 u116 116),Z6514,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3805,Z7797,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4178 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5121 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2062 100),Z5644,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u121 Z2957 121),Z6913,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4448,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1392,Z5215,Z1392,Z1392⟩,⟨Z2228,Z5840,Z2228,Z2228⟩,⟨Z3373,Z7279,Z3373,Z3373⟩⟩,⟨⟨Z637,(R Z4774 u76 76),Z637,Z637⟩,⟨(R u1 Z1663 1),(R (R Z5326 u90 90) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,Z6166,Z2485,Z2485⟩,⟨Z3645,Z7668,Z3645,Z3645⟩⟩,⟨⟨(R Z938 u20 20),(R Z4889 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,Z5433,Z1871,Z1871⟩,⟨Z2735,Z6586,Z2735,Z2735⟩,⟨Z3837,Z7839,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3986 u76 76) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1060,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1060,Z1060⟩,⟨Z1960,Z5511,Z1960,Z1960⟩,⟨Z2836,(R Z6682 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4250 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1223,(R (R Z5155 u20 20) u84 84),Z1223,Z1223⟩,⟨(R u121 Z2119 121),Z5745,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3047 121),Z7027,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4607 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5244,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2255,Z5866,Z2255,Z2255⟩,⟨Z3430,(R Z7524 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z745 71),(R Z4810 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1736 u36 36),(R Z5363 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2576,Z6378,Z2576,Z2576⟩,⟨Z3713,(R Z7737 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4040 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z5566,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2885,Z6835,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4310 u90 90) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1279 121),(R (R Z5180 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2166,Z5772,Z2166,Z2166⟩,⟨(R (R Z3123 u116 116) u128 128),Z7155,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z515,(R Z4711 u117 117),Z515,Z515⟩,⟨Z1566,(R Z5281 u117 117),Z1566,Z1566⟩,⟨(R u109 Z2332 109),Z6006,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3505,Z7581,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4837 u76 76) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,(R Z5384 u90 90),Z1765,Z1765⟩,⟨Z2623,Z6446,Z2623,Z2623⟩,⟨Z3763,(R Z7755 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4145 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),(R (R Z5106 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R Z5613 u117 117),Z2030,Z2030⟩,⟨(R u57 Z2940 57),(R Z6891 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4402,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1376,(R Z5199 u90 90),Z1376,Z1376⟩,⟨Z2210,Z5796,Z2210,Z2210⟩,⟨Z3328,Z7243,Z3328,Z3328⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z4759 u20 20) u76 76) u84 84),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1602 u127 127),Z5310,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u109 Z2429 109),(R Z6094 u116 116),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3575,Z7627,Z3575,Z3575⟩⟩,⟨⟨Z884,(R Z4870 u76 76),Z884,Z884⟩,⟨(R u100 Z1849 100),(R Z5409 u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2664 u116 116),Z6530,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3821,Z7820,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4186 u20 20) u84 84) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5125 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2069 100),Z5708,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6961 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4463,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5221 u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2234,(R Z5848 u117 117),Z2234,Z2234⟩,⟨Z3380,Z7286,Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z4781 u76 76),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u65 Z1692 65),(R Z5331 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6202,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3661,Z7678,Z3661,Z3661⟩⟩,⟨⟨Z943,(R (R Z4894 u76 76) u117 117),Z943,Z943⟩,⟨(R u109 Z1899 109),Z5441,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6602,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3998 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1074 u117 117),(R (R (R Z5073 u20 20) u84 84) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1969,Z5519,Z1969,Z1969⟩,⟨Z2850,Z6698,Z2850,Z2850⟩⟩,⟨⟨(R Z268 u14 14),(R Z4274 u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1230 u84 84),(R (R Z5160 u20 20) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5750,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z3060 121),Z7048,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z456,Z4649,Z456,Z456⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5265,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2266 u36 36),(R (R Z5871 u117 117) u127 127),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3443,(R (R Z7529 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z751 71),(R Z4819 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1741 100),(R (R Z5369 u90 90) u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6394 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3725,(R Z7741 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4121 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1109,(R (R Z5092 u20 20) u84 84),Z1109,Z1109⟩,⟨(R u7 Z1997 7),Z5575,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6845 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4334,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5184 u20 20) u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2185 u110 110),Z5776,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7184,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4719 u117 117) u127 127),Z531,Z531⟩,⟨Z1574,(R Z5294 u117 117),Z1574,Z1574⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6026,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3521,(R Z7590 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z843 65),(R Z4853 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1790 u36 36),(R (R Z5389 u90 90) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2635,Z6466,Z2635,Z2635⟩,⟨Z3780,(R Z7762 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4153 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2046,Z5619,Z2046,Z2046⟩,⟨(R u57 Z2947 57),Z6895,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4414,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1381,(R (R Z5204 u90 90) u117 117),Z1381,Z1381⟩,⟨Z2219,(R Z5803 u117 117),Z2219,Z2219⟩,⟨Z3341,(R (R Z7255 u28 28) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1606,(R Z5314 u90 90),Z1606,Z1606⟩,⟨(R u109 Z2440 109),Z6118,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3613,Z7639,Z3613,Z3613⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4874 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1857 100),(R (R Z5413 u90 90) u117 117),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2671,(R Z6546 u28 28),Z2671,Z2671⟩,⟨Z3825,Z7826,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4203,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1177,(R (R Z5142 u20 20) u84 84),Z1177,Z1177⟩,⟨(R u100 Z2075 100),Z5714,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3018,Z6988,Z3018,Z3018⟩⟩,⟨⟨Z387,Z4515,Z387,Z387⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5228,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2238,(R Z5852 u127 127),Z2238,Z2238⟩,⟨Z3386,(R Z7290 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z705,(R (R Z4785 u76 76) u90 90),Z705,Z705⟩,⟨(R u65 Z1700 65),(R Z5337 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2515 57),(R Z6226 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3670,(R Z7693 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z4900 u76 76) u117 117) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1924,Z5475,Z1924,Z1924⟩,⟨(R u126 Z2813 126),Z6626,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4021 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 Z1078 30),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z1975 u110 110),(R Z5538 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6727,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4288 u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1234 u84 84),(R (R Z5172 u20 20) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2140,(R Z5757 u117 117),Z2140,Z2140⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7097 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z484 78),Z4667,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5270,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u100 Z2273 100),Z5962,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3449,Z7548,Z3449,Z3449⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R Z4824 u76 76),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨(R u100 Z1751 100),(R Z5373 u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2607 u116 116),(R Z6410 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3754,(R (R Z7746 u28 28) u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1118,(R (R Z5097 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u71 Z2013 71),(R Z5582 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2914,Z6874,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z322 71),Z4362,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2189,Z5781,Z2189,Z2189⟩,⟨Z3317,(R Z7217 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z541 u76 76),(R Z4732 u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1581,(R Z5302 u127 127),Z1581,Z1581⟩,⟨Z2401,Z6054,Z2401,Z2401⟩,⟨Z3546,(R Z7594 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z851 65),(R Z4859 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1796 100),(R Z5400 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2656,Z6498,Z2656,Z2656⟩,⟨Z3799,(R (R Z7768 u28 28) u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4163 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),(R (R Z5116 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2055 u36 36),(R Z5639 u117 117),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2952 121),(R Z6899 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4431,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1388,Z5208,Z1388,Z1388⟩,⟨Z2223,(R Z5812 u117 117),Z2223,Z2223⟩,⟨Z3355,Z7273,Z3355,Z3355⟩⟩,⟨⟨(R u109 (R u78 Z629 78) 109),(R (R Z4768 u76 76) u90 90),(R u109 (R u78 Z629 78) 109),(R u109 (R u78 Z629 78) 109)⟩,⟨(R u80 Z1640 80),(R Z5320 u90 90),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6138,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3635,(R (R Z7650 u28 28) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4885 u76 76) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R u100 Z1867 100) u116 116),(R (R Z5417 u90 90) u127 127),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R (R Z2690 u20 20) u36 36),(R (R Z6562 u28 28) u116 116),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3829,Z7831,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4227,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1203 u20 20),(R (R Z5146 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2086 57),Z5723,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),(R (R Z6999 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4562,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1458,(R Z5234 u127 127),Z1458,Z1458⟩,⟨Z2242,(R Z5857 u117 117),Z2242,Z2242⟩,⟨Z3413,(R Z7358 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4792 u76 76) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,(R Z5343 u90 90),Z1706,Z1706⟩,⟨(R u121 Z2535 121),Z6270,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3689,Z7712,Z3689,Z3689⟩⟩,⟨⟨Z969,(R (R Z5058 u20 20) u84 84),Z969,Z969⟩,⟨Z1937,(R Z5493 u127 127),Z1937,Z1937⟩,⟨(R Z2821 u117 117),Z6642,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35187 ok35187)
