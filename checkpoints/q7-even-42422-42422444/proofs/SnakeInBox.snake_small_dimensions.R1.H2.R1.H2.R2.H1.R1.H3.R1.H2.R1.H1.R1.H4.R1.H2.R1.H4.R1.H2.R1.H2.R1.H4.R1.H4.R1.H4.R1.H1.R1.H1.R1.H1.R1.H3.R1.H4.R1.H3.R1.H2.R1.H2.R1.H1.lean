import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s40310 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375473) (lf 6272613645666841002010) (lf 90117)) (node (lf 2886000675) (lf 8855464061865049227292) (lf 2886000675) (lf 2886000675)) (node (lf 565257) (lf 8855446061760190873654) (lf 565257) (lf 565257)) (node (lf 1957999) (lf 5682263782215928414216) (lf 1957999) (lf 1957999))) (node (node (lf 221195) (lf 94563100622859) (lf 8781541979780278698016) (lf 221195)) (node (lf 15771984035) (lf 1080981565829988392) (lf 15771984035) (lf 15771984035)) (node (lf 5704818709) (lf 1035944469373550668) (lf 5704818709) (lf 5704818709)) (node (lf 2007269) (lf 7305676339897124077576) (lf 2007269) (lf 2007269))) (node (node (lf 5570256915) (lf 123151745286155) (lf 936849889374634032) (lf 5570256915)) (node (lf 97318457409680) (lf 8412679162496524402732) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101304989) (lf 9371972930014716657754) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 8781343810401557757964) (lf 3195149) (lf 3195149))) (node (node (lf 120407060603027) (lf 1116978477548240924) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251527134608588390430) (lf 1008923970718318644) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 125909316706469) (lf 134702523662358) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522871) (lf 7674593213570546450452) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138823) (lf 3473785) (lf 7231889373497756303386) (lf 1138823)) (node (lf 29140078370853) (lf 1035922479140667432) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921869) (lf 139646433067072) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090799) (lf 6493929528659879837704) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 774698310208405636) (lf 116553870114827) (lf 7674638258362913259556) (lf 774698310208405636)) (node (lf 97318390243469) (lf 1117021358502264872) (lf 97318390243469) (lf 97318390243469)) (node (lf 118211661586583) (lf 1117018059967332428) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 1071957875511640072) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981059645553156114) (lf 136348502523980) (lf 936856486981271620) (lf 10182981059645553156114)) (node (lf 3557072917) (lf 9371972904725949218860) (lf 3557072917) (lf 3557072917)) (node (lf 123710025162911) (lf 9372063008604333998182) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211543) (lf 7453250294686092181516) (lf 3211543) (lf 3211543))) (node (node (lf 121506572230805) (lf 981870486713958428) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033746499) (lf 1053965465221333044) (lf 5033746499) (lf 5033746499)) (node (lf 16577847527) (lf 1103496268653133856) (lf 16577847527) (lf 16577847527)) (node (lf 3162443) (lf 8781559987581718446100) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 85770967187484) (lf 7674737332057157451802) (lf 1409392645)) (node (lf 56628540153895) (lf 139646432870440) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 1117010363385823296) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792661942320) (lf 7453178234893030866952) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1302667) (lf 131950724382772) (lf 7305703377987562766374) (lf 1302667)) (node (lf 4228243495) (lf 7822239236948668891180) (lf 4228243495) (lf 4228243495)) (node (lf 991319) (lf 8634058127770183745620) (lf 991319) (lf 991319)) (node (lf 2089087) (lf 5534689831825006821388) (lf 2089087) (lf 2089087))) (node (node (lf 12282159251) (lf 1008926169741606923) (lf 7453376426261984362564) (lf 12282159251)) (node (lf 135802102669479) (lf 1144014369366392884) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585320401457250336) (lf 1103490769484300296) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227941) (lf 7453376395475658784780) (lf 3227941) (lf 3227941))) (node (node (lf 4228112411) (lf 963856087936139292) (lf 4228112411) (lf 4228112411)) (node (lf 5704884293) (lf 1117024657037197364) (lf 5704884293) (lf 5704884293)) (node (lf 136355549855972) (lf 134702523875376) (lf 136355549855972) (lf 136355549855972)) (node (lf 3440987) (lf 7674584207470803320854) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1105927) (lf 5100601355) (lf 7305676353091263610912) (lf 1105927)) (node (lf 26940786647049) (lf 139646432968744) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107603027) (lf 1053967664244621376) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 828752500516749320) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 1080963975187660854) (lf 7674737338654227218470) (lf 5436219409)) (node (lf 35737416622121) (lf 1116987273641459756) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510733439179) (lf 8412724221582542372950) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195139) (lf 6272568601973985820684) (lf 3195139) (lf 3195139))) (node (node (lf 12416360585) (lf 1117019160485757030) (lf 12416360585) (lf 12416360585)) (node (lf 12752142506) (lf 125351037075508) (lf 12752142506) (lf 12752142506)) (node (lf 15369789635) (lf 1103469879568367636) (lf 15369789635) (lf 15369789635)) (node (lf 3326251) (lf 828747003763834900) (lf 3326251) (lf 3326251))) (node (node (lf 1318945) (lf 8043735265026314502172) (lf 1318945) (lf 1318945)) (node (lf 6912860231) (lf 1116992771199696950) (lf 6912860231) (lf 6912860231)) (node (lf 131407411962059) (lf 1103496271471706186) (lf 131407411962059) (lf 131407411962059)) (node (lf 3539301) (lf 7674638250666331865110) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 7453205266386399789082) (lf 155659)) (node (lf 12013838499) (lf 9150638988642703196188) (lf 12013838499) (lf 12013838499)) (node (lf 50033081294923) (lf 9150639002936354357302) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574767) (lf 6493920521460625080328) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269899) (lf 1053936877918584843) (lf 7231871364596804927524) (lf 1269899)) (node (lf 3288703019) (lf 1080983764853276712) (lf 3288703019) (lf 3288703019)) (node (lf 121510330671253) (lf 1008923970718318668) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 828759097586614280) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 126452897726528) (lf 7674737344151785357360) (lf 14161191059)) (node (lf 131953275027600) (lf 8265123224305089069100) (lf 131953275027600) (lf 131953275027600)) (node (lf 53332690034775) (lf 8486529217773582450784) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 7305631306099873546252) (lf 3162383) (lf 3162383))) (node (node (lf 14698111123) (lf 774704902110019612) (lf 14698111123) (lf 14698111123)) (node (lf 17114325167) (lf 1080981565829988404) (lf 17114325167) (lf 17114325167)) (node (lf 130307497435301) (lf 1103496267982045206) (lf 130307497435301) (lf 130307497435301)) (node (lf 3350935) (lf 8781415872393642328084) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3359103) (lf 7231916395095520575514) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 100059182432296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12248998395249496195084) (lf 1026937269984591936) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 131407411994799) (lf 7453160220494521352200) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 253969) (lf 117657073008692) (lf 1071957877390688292) (lf 253969)) (node (lf 1062946280693907620) (lf 94563100688428) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135804116066455) (lf 1117021358502264908) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 7305793433487435923464) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 1035944471588290644) (lf 936857586492899398) (lf 117108525670547)) (node (lf 11437260579116744491030) (lf 9150666019036560490540) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 140202699612319) (lf 1103458883646619656) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326231) (lf 7305703363693911605260) (lf 3326231) (lf 3326231))) (node (node (lf 121506572181645) (lf 1053928081825628188) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161584323) (lf 1035953265466703924) (lf 14161584323) (lf 14161584323)) (node (lf 16577781927) (lf 1103490771363348516) (lf 16577781927) (lf 16577781927)) (node (lf 3375437) (lf 6493947550754970746902) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630683653) (lf 963856091224653852) (lf 8781587012478017601562) (lf 4630683653)) (node (lf 88859811120685952419553286) (lf 1035927976698888232) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7583965261) (lf 1035947767908483136) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107185) (lf 6051252706886319079432) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1433759) (lf 139646432870411) (lf 855785095410728998) (lf 1433759)) (node (lf 11879702695) (lf 8412535047308448284716) (lf 11879702695) (lf 11879702695)) (node (lf 991329) (lf 9150593983432754987092) (lf 991329) (lf 991329)) (node (lf 1720444884563509310) (lf 6124985642184786214924) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14429905047) (lf 1144034160575987723) (lf 7674755369545411149892) (lf 14429905047)) (node (lf 100617327796375) (lf 119852807749684) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890896033) (lf 1103512759717183496) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260711) (lf 8781559983183671934988) (lf 3260711) (lf 3260711))) (node (node (lf 6375858207) (lf 1035913683047809052) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 954863182198341686) (lf 55531042086981) (lf 55531042086981)) (node (lf 16644964582) (lf 134703329247300) (lf 16644964582) (lf 16644964582)) (node (lf 3211615) (lf 7231871356900223533078) (lf 3211615) (lf 3211615)))) (node (node (node (lf 581639) (lf 123154362794024) (lf 882806692772347936) (lf 581639)) (node (lf 1333091880732491784) (lf 136347495530536) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698586323) (lf 1053968763756265536) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 7674584199774221926408) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 1144014369366392843) (lf 8191291208715307974694) (lf 14026940557)) (node (lf 62125695672361) (lf 1008900880974053420) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610245066907) (lf 9371954913417183887446) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 7453160222693544607756) (lf 3293443) (lf 3293443))) (node (node (lf 101165808402580) (lf 1117021359777448042) (lf 101165808402580) (lf 101165808402580)) (node (lf 104465551409306) (lf 136347495530548) (lf 104465551409306) (lf 104465551409306)) (node (lf 15504007331) (lf 1103478675661520916) (lf 15504007331) (lf 15504007331)) (node (lf 3244337) (lf 6051252713483388846100) (lf 3244337) (lf 3244337))) (node (node (lf 10625756967207516225552) (lf 9150539909450900865052) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117661100425350) (lf 8412670160794827784246) (lf 117661100425350) (lf 117661100425350)) (node (lf 1071986469458690250) (lf 5682227753418909384712) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3457383) (lf 999900282413105174) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548883) (lf 3424627) (lf 6493992588950267789338) (lf 548883)) (node (lf 15235080355) (lf 819749693805658152) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 117653516156992) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291535) (lf 7674512142180183867400) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 42334217805837) (lf 100059182432267) (lf 6494019616045590200356) (lf 42334217805837)) (node (lf 3020251149) (lf 1080987063388209192) (lf 3020251149) (lf 3020251149)) (node (lf 9003002017000365523092) (lf 1008926169741606988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800663) (lf 7674638242969750470664) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 131948912050187) (lf 8191291214212866113584) (lf 12013756563)) (node (lf 3691405331) (lf 8855419034664868462636) (lf 3691405331) (lf 3691405331)) (node (lf 105784551419033653416149022) (lf 9371972933313251541088) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 7231862344203410636812) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236557) (lf 8633850931400998748188) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019320927797406) (lf 1026940568519524404) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 61029808136231) (lf 1103486372645683226) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260741) (lf 7674701299961603538964) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 3473791) (lf 882806692369694746) (lf 1597587)) (node (lf 94569074278532) (lf 117653515960360) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 1117009263874179136) (lf 5436465227) (lf 5436465227)) (node (lf 1080995317913796782) (lf 5903651732698609958920) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 385055) (lf 123154631229492) (lf 8781532974780047196196) (lf 385055)) (node (lf 1433647) (lf 1008900880973856812) (lf 1433647) (lf 1433647)) (node (lf 1108003719927611542) (lf 1144050653250650188) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039929) (lf 8781532959386884407304) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 1117009264881107028) (lf 1071971072872398928) (lf 117108525670533)) (node (lf 11437512784544503480342) (lf 963870381587218484) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1144037465621479582) (lf 1103469878763061256) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277083) (lf 891813890684928012) (lf 3277083) (lf 3277083))) (node (node (lf 990878240020267148) (lf 819740898383806492) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235342531) (lf 1144039658134208564) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 1103489671985922086) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490125) (lf 7305631311597431685142) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074084997) (lf 94567328481320) (lf 7305649331493499338784) (lf 11074084997)) (node (lf 819750800901554310) (lf 117653516058664) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 132506252353681) (lf 1144034160575987776) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177937) (lf 828750301493461000) (lf 16175177937) (lf 16175177937))) (node (node (lf 2214731789) (lf 100060658843659) (lf 936849888703545382) (lf 2214731789)) (node (lf 12819226795) (lf 954857684640202796) (lf 12819226795) (lf 12819226795)) (node (lf 1558297154224275530) (lf 9150611997831264501844) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140203773386943) (lf 7010429357724455305228) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805764245) (lf 1080987063388209163) (lf 8191264204709729747014) (lf 10805764245)) (node (lf 9076626847213796245654) (lf 128649974513716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709957996704) (lf 1103469879031496716) (lf 123709957996704) (lf 123709957996704)) (node (lf 3424553) (lf 6124994653782087483412) (lf 3424553) (lf 3424553))) (node (node (lf 14966595743) (lf 1144000075715313692) (lf 14966595743) (lf 14966595743)) (node (lf 125358554259650) (lf 1026920777310011446) (lf 125358554259650) (lf 125358554259650)) (node (lf 1630363545429098570) (lf 134706147819630) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408225) (lf 8781397859094644441110) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1630343) (lf 136347495235595) (lf 7305766425083811184672) (lf 1630343)) (node (lf 10994736874783114616842) (lf 1026937269984591912) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14430134467) (lf 1080992560946430016) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 828753600028393480) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 116553870213131) (lf 7305793452179133595690) (lf 11879587985)) (node (lf 35737416572945) (lf 1116987273641558060) (lf 35737416572945) (lf 35737416572945)) (node (lf 999920078253867162) (lf 9150639020528540401750) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3482023) (lf 6125012663782550487052) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 774704900767809564) (lf 1269787) (lf 1269787)) (node (lf 434221) (lf 1008922871206674484) (lf 434221) (lf 434221)) (node (lf 1876069) (lf 1103490770289606676) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 7674566191972782178324) (lf 3424565) (lf 3424565))) (node (node (lf 10805813393) (lf 8486484144393913319452) (lf 10805813393) (lf 10805813393)) (node (lf 5436399685) (lf 8265105215404137693238) (lf 5436399685) (lf 5436399685)) (node (lf 1071985919098699946) (lf 6272523563778688778248) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3441003) (lf 7674728322658879438870) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 7231871359099246788634) (lf 1138821)) (node (lf 1351717) (lf 963864884028997672) (lf 1351717) (lf 1351717)) (node (lf 128656485138570) (lf 126450682921024) (lf 128656485138570) (lf 128656485138570)) (node (lf 110621361578709332299202606) (lf 5903633718300100444168) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 95117487743109) (lf 9328656436) (lf 828759099465662500) (lf 95117487743109)) (node (lf 97318390292645) (lf 1144039658134208552) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376054807) (lf 1080987063388209228) (lf 6376054807) (lf 6376054807)) (node (lf 7986667575) (lf 891813890416492552) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 123151745384459) (lf 909831590682116158) (lf 46732801187861)) (node (lf 1466531) (lf 9150593961442522431532) (lf 1466531) (lf 1466531)) (node (lf 123710025195735) (lf 9150666047623862812768) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227925) (lf 7231871351402665394188) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397525) (lf 85766202359836) (lf 88521223397525) (lf 88521223397525)) (node (lf 1441187619047604256) (lf 1117012562409111604) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400242012120989734) (lf 1103478676466827296) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3260743) (lf 7674737328758622568468) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 774704907143184412) (lf 7305793443383040573466) (lf 872488965)) (node (lf 1026915284114751620) (lf 126450682724392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 1026938369496236096) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 6493947543058389352456) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 128651921014836) (lf 8781541981979301953572) (lf 1187979)) (node (lf 7449485359) (lf 1080958476085526572) (lf 7449485359) (lf 7449485359)) (node (lf 712789) (lf 8855401042256591503444) (lf 712789) (lf 712789)) (node (lf 2007277) (lf 8781541966586139164680) (lf 2007277) (lf 2007277))) (node (node (lf 10256777031044682629126) (lf 1053959967663112203) (lf 7674737351848366751806) (lf 10256777031044682629126)) (node (lf 105015777091751) (lf 1035927976698888244) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338129) (lf 1103478674856214536) (lf 6510338129) (lf 6510338129)) (node (lf 3211553) (lf 7674701295563557027852) (lf 3211553) (lf 3211553))) (node (node (lf 2214846487) (lf 8855256896282189807644) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 1144040757645852724) (lf 1613893) (lf 1613893)) (node (lf 16175128805) (lf 134702523826218) (lf 16175128805) (lf 16175128805)) (node (lf 3490133) (lf 6493992586751244533782) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221601413) (lf 100059182333963) (lf 7231871362397781671968) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 126450682822696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131956429430928) (lf 1080987063388209216) (lf 131956429430928) (lf 131956429430928)) (node (lf 1085498367919390896) (lf 7674566185375712411656) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288473609) (lf 1008906381149601846) (lf 7453367402570055188518) (lf 3288473609)) (node (lf 16040583343) (lf 1026915279751872556) (lf 16040583343) (lf 16040583343)) (node (lf 12765570287405265141786) (lf 9150666041026793046100) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 140203706269886) (lf 7674512144379207122956) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12416458903) (lf 1053967664244621323) (lf 8781650087062056714310) (lf 12416458903)) (node (lf 12819259563) (lf 116553870311476) (lf 12819259563) (lf 12819259563)) (node (lf 7181475939) (lf 1103489670241091596) (lf 7181475939) (lf 7181475939)) (node (lf 3195179) (lf 7674521155976508391444) (lf 3195179) (lf 3195179))) (node (node (lf 12819095703) (lf 1035913683047907356) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276495052932) (lf 1116992771199598646) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13355938164155175485482) (lf 1103496271069052996) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391845) (lf 8781415873493153955862) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9731907717) (lf 94567328546860) (lf 8191237162221244547104) (lf 9731907717)) (node (lf 11611234467) (lf 981902372551442472) (lf 11611234467) (lf 11611234467)) (node (lf 8043744303020015894674) (lf 1144046255204073536) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859763) (lf 7674593206973476683784) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 117657073008704) (lf 8191291210914331230250) (lf 1204243)) (node (lf 91882494582086001678942224) (lf 8412670155297269645356) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101305051) (lf 8486511200076538052698) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 7231817308207136849932) (lf 3227913) (lf 3227913))) (node (node (lf 10404368998033136959498) (lf 963856087935942684) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956087) (lf 1080980466318344244) (lf 69823350956087) (lf 69823350956087)) (node (lf 1603336999258325028) (lf 1103472078725873686) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359031) (lf 8781388850795878055956) (lf 3359031) (lf 3359031))) (node (node (lf 1008894837821505680) (lf 8855446047466539712540) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5436399625) (lf 8265123229802647207990) (lf 5436399625) (lf 5436399625)) (node (lf 16175177957) (lf 7453115184498247565320) (lf 16175177957) (lf 16175177957)) (node (lf 3162479) (lf 7674755344256643710998) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 828750302701420570) (lf 155653)) (node (lf 3422904355) (lf 9150611967044938924060) (lf 3422904355) (lf 3422904355)) (node (lf 663561) (lf 9150593966940080570422) (lf 663561) (lf 663561)) (node (lf 62129856929895) (lf 5903624711100845686792) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 352267) (lf 954857684640038923) (lf 7674755349754201849888) (lf 352267)) (node (lf 8633859947400709554314) (lf 1117010363385823272) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531270608053633044) (lf 1080980466318344268) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007253) (lf 7453250292487068925960) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 125351036977159) (lf 7305793455477668479024) (lf 10134659219)) (node (lf 131953275027628) (lf 8855401020266358947884) (lf 131953275027628) (lf 131953275027628)) (node (lf 14832803997) (lf 9150621008329054142554) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 6051252709085342334988) (lf 3244301) (lf 3244301))) (node (node (lf 14698127515) (lf 1144000075715117084) (lf 14698127515) (lf 14698127515)) (node (lf 12819292335) (lf 1026938369496236084) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 1103486372377247766) (lf 15906676933) (lf 15906676933)) (node (lf 3244351) (lf 8781397857995132813332) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204359) (lf 3187075) (lf 7453250302382673575962) (lf 1204359)) (node (lf 55528357437477) (lf 1053936877918584872) (lf 55528357437477) (lf 55528357437477)) (node (lf 42336231399437) (lf 963886874261880896) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735783) (lf 828744803935240200) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 774704907479523466) (lf 116557561364532) (lf 882806693040783396) (lf 774704907479523466)) (node (lf 130304007577765) (lf 1144046255204073512) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804653068487) (lf 1144039658134208588) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783975) (lf 7231979435594699227144) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981059645083369476) (lf 139646433067019) (lf 999906881764573252) (lf 10182981059645083369476)) (node (lf 1387137825643986964) (lf 8855473077860397006892) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 140202833862815) (lf 9150666053121420951658) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227927) (lf 7674611223571009454092) (lf 3227927) (lf 3227927))) (node (node (lf 121506572230797) (lf 1008892084880834588) (lf 121506572230797) (lf 121506572230797)) (node (lf 5570650179) (lf 1080987063388209204) (lf 5570650179) (lf 5570650179)) (node (lf 16040911047) (lf 1103478676735262756) (lf 16040911047) (lf 16040911047)) (node (lf 3195211) (lf 8191291198819703324692) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 85766202163211) (lf 8191246166121964421146) (lf 2483134469)) (node (lf 56628540203047) (lf 100059853537320) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449862223) (lf 1144031961552699456) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792661942320) (lf 7674539163777948139528) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1433739) (lf 136348502523956) (lf 7453277330577507614758) (lf 1433739)) (node (lf 7449468967) (lf 7896026213243641315372) (lf 7449468967) (lf 7449468967)) (node (lf 794709) (lf 9150566961834990714964) (lf 794709) (lf 794709)) (node (lf 69826438225983) (lf 5682263784414951669772) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14429642899) (lf 1026940568519524363) (lf 7674737355146901635140) (lf 14429642899)) (node (lf 135802102669463) (lf 5100798004) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025212113) (lf 1103492968507588616) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162407) (lf 7674737324360576057356) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 981870486714056732) (lf 6375596059) (lf 6375596059)) (node (lf 6778626117) (lf 1144046255204073524) (lf 6778626117) (lf 6778626117)) (node (lf 136355549855972) (lf 1103489672657010736) (lf 136355549855972) (lf 136355549855972)) (node (lf 3473755) (lf 6272640665065582018582) (lf 3473755) (lf 3473755)))) (node (node (node (lf 73735) (lf 116557292929064) (lf 828759099197227040) (lf 73735)) (node (lf 1333091880732508196) (lf 116553870311464) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6107619411) (lf 1080989262411497536) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 7231862342004387381256) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 1080963973643681803) (lf 8191246172719034187814) (lf 9731940489)) (node (lf 62125695688745) (lf 1144008871808335916) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510733439131) (lf 8634085150467459645526) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227907) (lf 6493929530858903093260) (lf 3227907) (lf 3227907))) (node (node (lf 12416458889) (lf 1117019160754192486) (lf 12416458889) (lf 12416458889)) (node (lf 12752142490) (lf 126450682921012) (lf 12752142490) (lf 12752142490)) (node (lf 15369789603) (lf 1103472078591655956) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 7231817312605183361044) (lf 3522861) (lf 3522861))) (node (node (lf 53330676293661) (lf 8265096193911231774748) (lf 53330676293661) (lf 53330676293661)) (node (lf 6912925767) (lf 7896161326730020814902) (lf 6912925767) (lf 6912925767)) (node (lf 131407411962027) (lf 1103512764549021776) (lf 131407411962027) (lf 131407411962027)) (node (lf 3359079) (lf 8781442895090918227990) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286731) (lf 3506545) (lf 7674566195271317061658) (lf 286731)) (node (lf 15235063971) (lf 9150666010240467468316) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 9150666024534118629430) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 7231790284410349322248) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1400971) (lf 1080958476085461003) (lf 7305658340891777351716) (lf 1400971)) (node (lf 26941055131661) (lf 1117012562409111592) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098999269653364932) (lf 1026938369496236108) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147479) (lf 7231916385199915925512) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 126450682822667) (lf 8191246178216592326704) (lf 10403111059)) (node (lf 131953275011216) (lf 8412697176895033917484) (lf 131953275011216) (lf 131953275011216)) (node (lf 69825498701915) (lf 8634103170363527299168) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 7453205258689818394636) (lf 3211535) (lf 3211535))) (node (node (lf 8043492070650799079562) (lf 7822194192156302082076) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325151) (lf 1117010363385823284) (lf 17114325151) (lf 17114325151)) (node (lf 9003074083391570215076) (lf 1103469879971020826) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440961) (lf 7305703368091958116372) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3383707) (lf 7305703371390492999706) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 4295393320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1495239061920104460) (lf 1035944469373550656) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140203773485231) (lf 7674521149379438624776) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 385041) (lf 119852807651339) (lf 7305766427282834440228) (lf 385041)) (node (lf 1062946280693907596) (lf 954857684640104492) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1108007568553951430) (lf 1144042956669141068) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781943) (lf 7453367386077380771848) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 1035944471856726100) (lf 999907981276201030) (lf 10537312389)) (node (lf 11437512784544503578662) (lf 9372026947921477763116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202699579551) (lf 1103463281693196296) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162395) (lf 7453277316283856453644) (lf 3162395) (lf 3162395))) (node (node (lf 720662262378037388) (lf 1080949679992504348) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 1053967664244621364) (lf 15235326147) (lf 15235326147)) (node (lf 15503777959) (lf 1103496268921569316) (lf 15503777959) (lf 15503777959)) (node (lf 3391821) (lf 7453178242589612261398) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630814725) (lf 963856087935844363) (lf 6125057710773940551712) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 1053942375476805672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192781) (lf 1053962166686400576) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194321) (lf 6125039683181291503624) (lf 16175194321) (lf 16175194321))) (node (node (lf 783713206245867654) (lf 100064618348598) (lf 882806693175001126) (lf 783713206245867654)) (node (lf 12819243183) (lf 8855256905078282829868) (lf 12819243183) (lf 12819243183)) (node (lf 1549304248956272724) (lf 8486529211176512684116) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1720444884026638398) (lf 6272559594774731063308) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 100615985488019) (lf 1026943867054456843) (lf 8191291225207982391364) (lf 100615985488019)) (node (lf 135802505322663) (lf 123151745286196) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709958095056) (lf 1103463281961631756) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309863) (lf 8191291194421656813580) (lf 3309863) (lf 3309863))) (node (node (lf 10805829787) (lf 1053928081825726492) (lf 10805829787) (lf 10805829787)) (node (lf 97926681115943859833552900) (lf 963870381587300406) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16644964580) (lf 134703463465030) (lf 16644964580) (lf 16644964580)) (node (lf 3277151) (lf 7305658333195195957270) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122439) (lf 126452897726504) (lf 891813892027105312) (lf 1122439)) (node (lf 1400875) (lf 963886874261880872) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 1080990361923141696) (lf 14295916739) (lf 14295916739)) (node (lf 2007267) (lf 8191093033839028895752) (lf 2007267) (lf 2007267))) (node (node (lf 10805715081) (lf 5100797963) (lf 828759099868315690) (lf 10805715081)) (node (lf 35737416605713) (lf 1026915279751970860) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610245001371) (lf 8634103164865969160278) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 7674521151578461880332) (lf 3318163) (lf 3318163))) (node (node (lf 101165137297544) (lf 1144042956669141003) (lf 101165137297544) (lf 101165137297544)) (node (lf 532533) (lf 139646433067060) (lf 532533) (lf 532533)) (node (lf 15772442819) (lf 134702523645972) (lf 15772442819) (lf 15772442819)) (node (lf 3309873) (lf 828750302298767380) (lf 3309873) (lf 3309873))) (node (node (lf 10805829789) (lf 9371900838335818137628) (lf 10805829789) (lf 10805829789)) (node (lf 126457193447558) (lf 8855392018564662329398) (lf 126457193447558) (lf 126457193447558)) (node (lf 1071986469458690218) (lf 5903588682303826657288) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3539303) (lf 7674701301061115166742) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 548899) (lf 3473779) (lf 7453223280784909303834) (lf 548899)) (node (lf 12013887651) (lf 94562295316520) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 119852807848000) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438291503) (lf 8191020976244990836744) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 80999653353768227677749252) (lf 4295393287) (lf 828755800930730020) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1117015860944044072) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269653250196) (lf 1053962166686400588) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8523800631) (lf 8781442887394336833544) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 136347495432203) (lf 8781587024572645507120) (lf 14161240211)) (node (lf 1499315) (lf 8412724198492798189612) (lf 1499315) (lf 1499315)) (node (lf 105785658228184424664186910) (lf 8855473106447699329120) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3326223) (lf 7305649320498383061004) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 9150359765465805717532) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592305) (lf 1035947767908483124) (lf 4362592305) (lf 4362592305)) (node (lf 13208400242012121219142) (lf 1103472079396962336) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3293509) (lf 7305793440084505690132) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597603) (lf 3506559) (lf 891813891624452122) (lf 1597603)) (node (lf 125355869642914) (lf 119852807651368) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465223) (lf 1144030862041055296) (lf 5436465223) (lf 5436465223)) (node (lf 1144046262788374702) (lf 6051225685288554807304) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 647199) (lf 125351036878859) (lf 7453376408669798318116) (lf 647199)) (node (lf 3288719403) (lf 1026915279751774252) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568553853078) (lf 8265105231896812109908) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 25233924214) (lf 7453376393276635529224) (lf 25233924214) (lf 25233924214))) (node (node (lf 954848892909928580) (lf 1144030862041055243) (lf 7305793463174249873470) (lf 954848892909928580)) (node (lf 105015777091763) (lf 981884780365135924) (lf 105015777091763) (lf 105015777091763)) (node (lf 1144037465621446814) (lf 1103472077786349576) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3293467) (lf 909828289194442764) (lf 3293467) (lf 3293467))) (node (node (lf 990879889489035404) (lf 819740899189112860) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161633475) (lf 1053968763756265524) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 1103490771497566246) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342673) (lf 7674566193072293806102) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 9060122664) (lf 7674584212968361459744) (lf 13221568645)) (node (lf 1035923583015338118) (lf 119852807749672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16107962577) (lf 1026943867054456896) (lf 16107962577) (lf 16107962577)) (node (lf 16175177905) (lf 7231844327605877866504) (lf 16175177905) (lf 16175177905))) (node (node (lf 3288473613) (lf 954863185621057590) (lf 999900283486847014) (lf 3288473613)) (node (lf 16040452267) (lf 963864884029161516) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224275482) (lf 9371972926716181774420) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 140204243271902) (lf 7231790286609372577804) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10134659209) (lf 1117015861950873696) (lf 8781560015069509140550) (lf 10134659209)) (node (lf 9076653868811560468630) (lf 131948912050228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709823778976) (lf 1103472078054785036) (lf 123709823778976) (lf 123709823778976)) (node (lf 3457321) (lf 6272568606372032331796) (lf 3457321) (lf 3457321))) (node (node (lf 10671579287) (lf 954848888547278876) (lf 10671579287) (lf 10671579287)) (node (lf 116561454579844) (lf 1035927976698970166) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630363545429098538) (lf 1103496270666399806) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3490145) (lf 6494019608349008805910) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122313) (lf 136348770959400) (lf 7674701306558673305632) (lf 1122313)) (node (lf 10994736874783047434250) (lf 1035944469373550632) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14430134419) (lf 1117021358502264896) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 7231871349203642138632) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 116557561364544) (lf 7674728333653995716650) (lf 14027071633)) (node (lf 62126769446953) (lf 7896161321232462676012) (lf 62126769446953) (lf 62126769446953)) (node (lf 999920078253801626) (lf 9150666042126304673878) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3547567) (lf 6272586616372495335436) (lf 3547567) (lf 3547567))) (node (node (lf 10404098780955983101962) (lf 85765396955164) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 434205) (lf 1026937269984591924) (lf 434205) (lf 434205)) (node (lf 195719848542276) (lf 1103496267847827476) (lf 195719848542276) (lf 195719848542276)) (node (lf 3473717) (lf 7231862348601457147924) (lf 3473717) (lf 3473717))) (node (node (lf 15100813469) (lf 9150566931048665137180) (lf 15100813469) (lf 15100813469)) (node (lf 581701) (lf 8634040096878999814198) (lf 581701) (lf 581701)) (node (lf 16175177963) (lf 6493884492663606050824) (lf 16175177963) (lf 16175177963)) (node (lf 3457387) (lf 8781532967083465801750) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 7453232287984164061210) (lf 1204357)) (node (lf 29139809902627) (lf 981879282806915112) (lf 29139809902627) (lf 29139809902627)) (node (lf 128657491845258) (lf 128649974612032) (lf 128657491845258) (lf 128657491845258)) (node (lf 110621361574202983892762670) (lf 6051207670890045292552) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 95118293082253) (lf 5100699659) (lf 7231916400593078714404) (lf 95118293082253)) (node (lf 97318390292621) (lf 1053968763756265512) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839052823) (lf 1117015860944044108) (lf 5839052823) (lf 5839052823)) (node (lf 17114800375) (lf 909828288926007304) (lf 17114800375) (lf 17114800375))) (node (node (lf 46732801122309) (lf 125351037075467) (lf 936853188446388286) (lf 46732801122309)) (node (lf 1466515) (lf 8486529189186280128556) (lf 1466515) (lf 1466515)) (node (lf 140202833862875) (lf 9372063005305799114848) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277077) (lf 7305658327697637818380) (lf 3277077) (lf 3277077))) (node (node (lf 88521223397517) (lf 85767007666204) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 1144034160575987764) (lf 1597507) (lf 1597507)) (node (lf 16040911075) (lf 134702523744288) (lf 16040911075) (lf 16040911075)) (node (lf 3293511) (lf 8191246162823429537812) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 85770967089180) (lf 7674728324857902694426) (lf 1409359877)) (node (lf 125355869642884) (lf 128649974415400) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989323) (lf 1035945568885194816) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 828747002958528520) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187975) (lf 128649974415371) (lf 828755801064947750) (lf 1187975)) (node (lf 3154468903) (lf 1116987273641361452) (lf 3154468903) (lf 3154468903)) (node (lf 8120885333) (lf 9150548947436481200212) (lf 8120885333) (lf 8120885333)) (node (lf 2007261) (lf 7674755336560062316552) (lf 2007261) (lf 2007261))) (node (node (lf 10256777044238822162438) (lf 1080981567373705302) (lf 8191246185913173721150) (lf 10256777044238822162438)) (node (lf 105015777091735) (lf 1053942375476805684) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338081) (lf 134702523547656) (lf 6510338081) (lf 6510338081)) (node (lf 3244321) (lf 7305793435686459179020) (lf 3244321) (lf 3244321))) (node (node (lf 4228128799) (lf 9150404801462079504412) (lf 4228128799) (lf 4228128799)) (node (lf 5167947843) (lf 1080992560946430004) (lf 5167947843) (lf 5167947843)) (node (lf 16711999717) (lf 1103489672254357546) (lf 16711999717) (lf 16711999717)) (node (lf 3227993) (lf 7231862349700968775702) (lf 3227993) (lf 3227993)))) (node (node (node (lf 11074183301) (lf 9060220968) (lf 7305658338692754096160) (lf 11074183301)) (node (lf 26940786663461) (lf 128649974513704) (lf 26940786663461) (lf 26940786663461)) (node (lf 131956429430928) (lf 1117015860944044096) (lf 131956429430928) (lf 131956429430928)) (node (lf 974947) (lf 6125057697579801018376) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 1008906378532012043) (lf 7674728331454972461094) (lf 5435957257)) (node (lf 8781505959783715651750) (lf 1035922479140831276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610379350227) (lf 9372062998708729348180) (lf 122610379350227) (lf 122610379350227)) (node (lf 1148553160883421374) (lf 8191020978444014092300) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12416376969) (lf 1080989262411497483) (lf 8191291228506517274698) (lf 12416376969)) (node (lf 12819259547) (lf 117653516156980) (lf 12819259547) (lf 12819259547)) (node (lf 7181492323) (lf 1103496267310956556) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 8781325800401094754324) (lf 3244331) (lf 3244331))) (node (node (lf 14966579351) (lf 1053928081825824796) (lf 14966579351) (lf 14966579351)) (node (lf 125358554259588) (lf 1144014369366474806) (lf 125358554259588) (lf 125358554259588)) (node (lf 131407546245347) (lf 1103512763743715396) (lf 131407546245347) (lf 131407546245347)) (node (lf 3424613) (lf 7231916392896497319958) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79174032212100) (lf 819749693805658123) (lf 7453376406470775062560) (lf 79174032212100)) (node (lf 129204227498147) (lf 1008923970718318632) (lf 129204227498147) (lf 129204227498147)) (node (lf 1744981) (lf 1144050653250650176) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 8781397851398063046664) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 119852807749639) (lf 882806693846089776) (lf 1543675923)) (node (lf 91882494649641645491159056) (lf 8486457131592242069548) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14832853205) (lf 8855446081551400173658) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 7305604284502109274124) (lf 3260681) (lf 3260681))) (node (node (lf 10671595675) (lf 1008892084880736284) (lf 10671595675) (lf 10671595675)) (node (lf 69823216672815) (lf 1117009263874179124) (lf 69823216672815) (lf 69823216672815)) (node (lf 195719848296484) (lf 1103473178237517846) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408183) (lf 828753600833699860) (lf 3408183) (lf 3408183))) (node (node (lf 1335331) (lf 9150593952646429409308) (lf 1335331) (lf 1335331)) (node (lf 581641) (lf 8486484158687564480566) (lf 581641) (lf 581641)) (node (lf 16175177901) (lf 7674476113383164837896) (lf 16175177901) (lf 16175177901)) (node (lf 3285391) (lf 8191291199919214952470) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 7231844337501482516506) (lf 286725)) (node (lf 11208532131) (lf 9371972895929856196636) (lf 11208532131) (lf 11208532131)) (node (lf 1477224662940811272) (lf 8634103147273783115830) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 69826572574827) (lf 6124985639985762959368) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 614411) (lf 963864884028997643) (lf 8191291205416773091360) (lf 614411)) (node (lf 1417261) (lf 1008926169741606952) (lf 1417261) (lf 1417261)) (node (lf 121510330785989) (lf 1117009263874179148) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 7674611221371986198536) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 125351036977163) (lf 7674728336952530599984) (lf 10403094675)) (node (lf 1080961229026328720) (lf 9150548925446248644652) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1008927827197329564) (lf 9150639022727563657306) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3260685) (lf 828750301761896460) (lf 3260685) (lf 3260685))) (node (node (lf 10671579283) (lf 774704901304713244) (lf 10671579283) (lf 10671579283)) (node (lf 12819292319) (lf 1035945568885194804) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 1103489670912180246) (lf 15906676901) (lf 15906676901)) (node (lf 3277119) (lf 6494019607249497178132) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335431) (lf 3219847) (lf 7674611231267590848538) (lf 1335431)) (node (lf 55528894308389) (lf 1116987273641295912) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388872717) (lf 981901273039798336) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735727) (lf 7231799291609604079624) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 774704907278172292) (lf 117656804573236) (lf 891813892295540772) (lf 774704907278172292)) (node (lf 130303739076749) (lf 819749693805723692) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976533143) (lf 1117019159478976588) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783959) (lf 7305766411889671651336) (lf 17114783959) (lf 17114783959))) (node (node (lf 10537312403) (lf 963886877550231636) (lf 1071964475802632260) (lf 10537312403)) (node (lf 1499191) (lf 8855491092258906521644) (lf 1499191) (lf 1499191)) (node (lf 140202699612375) (lf 9372063010803357253738) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277079) (lf 8781415867995595816972) (lf 3277079) (lf 3277079))) (node (node (lf 88521223348365) (lf 1026906483658752028) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 1117015860944044084) (lf 13356277955) (lf 13356277955)) (node (lf 16040911015) (lf 134702523777060) (lf 16040911015) (lf 16040911015)) (node (lf 3293515) (lf 8781587009179482718228) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630618117) (lf 85767007469579) (lf 7674755346455666966554) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 981884780365135912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712209) (lf 1008926169741606976) (lf 1712209) (lf 1712209)) (node (lf 202317723467824) (lf 8191047997842755108872) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1302663) (lf 136347495333899) (lf 7674638259462424887334) (lf 1302663)) (node (lf 7449600047) (lf 8043600165833586163756) (lf 7449600047) (lf 7449600047)) (node (lf 8120967253) (lf 8412724220483030745172) (lf 8120967253) (lf 8120967253)) (node (lf 1720444884563640414) (lf 5903624713299868942348) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12282224791) (lf 1053962166686400523) (lf 8191246189211708604484) (lf 12282224791)) (node (lf 105015642841255) (lf 116553870213172) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025212065) (lf 1103496267042521096) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211559) (lf 7674755338759085572108) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 1008892084880932892) (lf 4228112407) (lf 4228112407)) (node (lf 6778691653) (lf 1144050653250650164) (lf 6778691653) (lf 6778691653)) (node (lf 16108011748) (lf 1103490772168654896) (lf 16108011748) (lf 16108011748)) (node (lf 3490139) (lf 6494001593950499291158) (lf 3490139) (lf 3490139)))) (node (node (node (lf 188423) (lf 117656804573224) (lf 7305703374689027883040) (lf 188423)) (node (lf 1333088032240467976) (lf 123151745384488) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6107586579) (lf 1117018059967332416) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 7305649318299359805448) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 1116992772206690358) (lf 8781541983078813581350) (lf 10805715085)) (node (lf 35737416605737) (lf 954857684640301100) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510733373595) (lf 8855446079352376918102) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 7231799293808627335180) (lf 3260675) (lf 3260675))) (node (node (lf 828750302433935496) (lf 1080992560946429963) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12752076954) (lf 128649974612020) (lf 12752076954) (lf 12752076954)) (node (lf 15772475619) (lf 1103473178103300116) (lf 15772475619) (lf 15772475619)) (node (lf 3178801) (lf 7305604288900155785236) (lf 3178801) (lf 3178801))) (node (node (lf 10625612834976808796176) (lf 8412670146501176623132) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821735768159698950) (lf 8043735279319965663286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411765419) (lf 5460866824533992112136) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408231) (lf 891813891356016662) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548875) (lf 3359091) (lf 8191075029336124031002) (lf 548875)) (node (lf 11476983971) (lf 9372062967922403770396) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 9372062982216054931510) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833871) (lf 7305577260705321746440) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1663115) (lf 1144008871808172043) (lf 7674593222366639472676) (lf 1663115)) (node (lf 3020251173) (lf 1026943867054456872) (lf 3020251173) (lf 3020251173)) (node (lf 1098999269653364884) (lf 1080981565829988428) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147447) (lf 7305703361494888349704) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 128649974513675) (lf 8781541988576371720240) (lf 12013723795)) (node (lf 1466419) (lf 8486484153190006341676) (lf 1466419) (lf 1466419)) (node (lf 69825498701911) (lf 8855464099248444571744) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244303) (lf 7674566187574735667212) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 8412490002516081475612) (lf 1286173) (lf 1286173)) (node (lf 140200551833775) (lf 1144031961552699444) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892455) (lf 1103473178505953306) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 7674638249566820237332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3408255) (lf 7453277323980437848090) (lf 1597579)) (node (lf 125905692565667) (lf 5100699688) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495237412451287052) (lf 1053958868151468096) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203773452463) (lf 8191029983444245594120) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 647185) (lf 119856096297012) (lf 7305793448880598712356) (lf 647185)) (node (lf 1062944631225090188) (lf 963864884029063212) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 999917328870719638) (lf 1117024657037197388) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577650871) (lf 7674728314962298044424) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295474325) (lf 1053958868151468043) (lf 936859785516154954) (lf 14295474325)) (node (lf 11437512784544503578646) (lf 100059853537332) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1144037465621479638) (lf 1103464381204840456) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195163) (lf 7674638245168773726220) (lf 3195163) (lf 3195163))) (node (node (lf 990879889489084564) (lf 1116978477548339228) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624729795) (lf 1080989262411497524) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526599) (lf 1103475378334548006) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440973) (lf 7674539171474529533974) (lf 3440973) (lf 3440973)))) (node (node (node (lf 9463472261) (lf 1008892087498440732) (lf 6493992592248802672672) (lf 9463472261)) (node (lf 100617059360931) (lf 5100797992) (lf 100617059360931) (lf 100617059360931)) (node (lf 7584096337) (lf 1080983764853276736) (lf 7584096337) (lf 7584096337)) (node (lf 16175194289) (lf 6272613635771236352008) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187857) (lf 100059853537291) (lf 891813892429758502) (lf 1187857)) (node (lf 16040468655) (lf 9150404810258172526636) (lf 16040468655) (lf 16040468655)) (node (lf 1794139) (lf 8634103163766457532500) (lf 1794139) (lf 1794139)) (node (lf 140204310388959) (lf 6493920523659648335884) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 118209782145171) (lf 1035951068658057312) (lf 8781587035567761784900) (lf 118209782145171)) (node (lf 135802505322647) (lf 125351036977204) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709958095008) (lf 1103464381473275916) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326247) (lf 5682272796012252938260) (lf 3326247) (lf 3326247))) (node (node (lf 10805829783) (lf 1080949679992602652) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 981884780365217846) (lf 125908377182403) (lf 125908377182403)) (node (lf 1925227) (lf 134704134553680) (lf 1925227) (lf 1925227)) (node (lf 3318163) (lf 7453232285785140805654) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 128651921014824) (lf 909828290536620064) (lf 1237127)) (node (lf 10994466657705893576714) (lf 981901273039798312) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14295916691) (lf 1117019159478976576) (lf 14295916691) (lf 14295916691)) (node (lf 2007251) (lf 8781388844198808289288) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 9328754752) (lf 7305703380186586021930) (lf 11879456905)) (node (lf 62126769446957) (lf 1053936877918847020) (lf 62126769446957) (lf 62126769446957)) (node (lf 120410684874907) (lf 9150611998930776129622) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 8781325796003048243212) (lf 3350935) (lf 3350935))) (node (node (lf 101165808402568) (lf 1144046255204073483) (lf 101165808402568) (lf 101165808402568)) (node (lf 532525) (lf 963886874261880884) (lf 532525) (lf 532525)) (node (lf 15772442787) (lf 1103486372243030036) (lf 15772442787) (lf 15772442787)) (node (lf 3375413) (lf 7231844334202947633172) (lf 3375413) (lf 3375413))) (node (node (lf 123705863954589) (lf 8043744272225569259548) (lf 123705863954589) (lf 123705863954589)) (node (lf 126458200121478) (lf 9150539923744552026166) (lf 126458200121478) (lf 126458200121478)) (node (lf 1071986469458493610) (lf 6051162634893771505672) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3359083) (lf 7305793441184017317910) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539315) (lf 6272640667264605274138) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 94563100622888) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 123151745384512) (lf 129207314768067) (lf 129207314768067)) (node (lf 110620845065368920025317422) (lf 8781316786604770230280) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81000833945388945089052676) (lf 9060220980) (lf 7305676355290286866468) (lf 81000833945388945089052676)) (node (lf 3020201997) (lf 1080989262411497512) (lf 3020201997) (lf 3020201997)) (node (lf 1761367) (lf 1117012562409111628) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 855785093397463048) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 139646432968715) (lf 882809992917844030) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 8634085127377715462188) (lf 12282388643) (lf 12282388643)) (node (lf 105785658228184424395685918) (lf 9150621011627589025888) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178773) (lf 7674584201973245181964) (lf 3178773) (lf 3178773))) (node (node (lf 1946378261) (lf 9371720694350722990108) (lf 1946378261) (lf 1946378261)) (node (lf 35738356162593) (lf 1053962166686400564) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012121219110) (lf 1103473178908606496) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211591) (lf 7453367392674450538516) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 85771235328007) (lf 936849887898239002) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 123151745187880) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 981902372551442496) (lf 6376005711) (lf 6376005711)) (node (lf 1144046262788341934) (lf 6125012661583527231496) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 647215) (lf 126452897726516) (lf 7674737337554715590692) (lf 647215)) (node (lf 3288719399) (lf 1035922479140732972) (lf 3288719399) (lf 3288719399)) (node (lf 9076798001593970114710) (lf 8412679184486756958292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130745) (lf 7674737322161552801800) (lf 16712130745) (lf 16712130745))) (node (node (lf 1237015) (lf 1008923973335646294) (lf 7674728344649111994430) (lf 1237015)) (node (lf 101717107957927) (lf 1008906378532012084) (lf 101717107957927) (lf 101717107957927)) (node (lf 1144036915530088606) (lf 1103473177297993736) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3326235) (lf 936849886958714892) (lf 3326235) (lf 3326235))) (node (node (lf 1302559) (lf 7896026204447548293148) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 1080990361923141684) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 1103496269055787046) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391829) (lf 8191075027137100775446) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000375941) (lf 3489988619) (lf 6494001599448057430048) (lf 10000375941)) (node (lf 1035927981061849222) (lf 123151745286184) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15034097808) (lf 1035951066443415616) (lf 15034097808) (lf 15034097808)) (node (lf 132507057660081) (lf 7305631303900850290696) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5435957261) (lf 954863182198259723) (lf 1071957877524906022) (lf 5435957261)) (node (lf 12819226791) (lf 981879282807078956) (lf 12819226791) (lf 12819226791)) (node (lf 1558297154224209946) (lf 9371981933915436531796) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 140204243271870) (lf 7305577262904345001996) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12416376981) (lf 1144037459110920203) (lf 8191291226307494019142) (lf 12416376981)) (node (lf 16711622839) (lf 136347495432244) (lf 16711622839) (lf 16711622839)) (node (lf 1859683) (lf 1103473177566429196) (lf 1859683) (lf 1859683)) (node (lf 3522857) (lf 6493929535256949604372) (lf 3522857) (lf 3522857))) (node (node (lf 12819095707) (lf 1008892084881031196) (lf 12819095707) (lf 12819095707)) (node (lf 125357547602052) (lf 1053942375476887606) (lf 125357547602052) (lf 125357547602052)) (node (lf 1630363545428901930) (lf 1103490773510832196) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3514795) (lf 7453250300183650320406) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2751602697) (lf 139646432772107) (lf 7305793446681575456800) (lf 2751602697)) (node (lf 11745468587) (lf 1117009263874179112) (lf 11745468587) (lf 11745468587)) (node (lf 14698569923) (lf 1144042956669141056) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 7305658325498614562824) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 117656804573248) (lf 7453376411968333201450) (lf 14027202705)) (node (lf 62125695639569) (lf 8043735273822407524396) (lf 62125695639569) (lf 62125695639569)) (node (lf 990912328639266970) (lf 9372062999808240975958) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178761) (lf 6493947545257412608012) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 85766202261532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 368669) (lf 1035944469373550644) (lf 368669) (lf 368669)) (node (lf 195719848542244) (lf 1103512760522489876) (lf 195719848542244) (lf 195719848542244)) (node (lf 3506485) (lf 7305649324896429572116) (lf 3506485) (lf 3506485))) (node (node (lf 123705863938193) (lf 8412724189696705167388) (lf 123705863938193) (lf 123705863938193)) (node (lf 4765294601) (lf 9150548930943806783542) (lf 4765294601) (lf 4765294601)) (node (lf 15906726117) (lf 7231754255613330292744) (lf 15906726117) (lf 15906726117)) (node (lf 3506539) (lf 7674737329858134196246) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 7674593216869081333786) (lf 1335429)) (node (lf 55528088969251) (lf 1008900880973791272) (lf 55528088969251) (lf 55528088969251)) (node (lf 1053962173196812426) (lf 131948912148544) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507192090855) (lf 6124994647185017716744) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 95118293049477) (lf 9328754740) (lf 7305703376888051138596) (lf 95118293049477)) (node (lf 95119232770189) (lf 1080990361923141672) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 1035953265466703948) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 936849886690279432) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836931262867980292) (lf 128649974611979) (lf 891820490707484740) (lf 10182836931262867980292)) (node (lf 3557187621) (lf 8855464070661142249516) (lf 3557187621) (lf 3557187621)) (node (lf 123710025195679) (lf 9150639029324633423974) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293461) (lf 7674593209172499939340) (lf 3293461) (lf 3293461))) (node (node (lf 121506840682651) (lf 954848888547082268) (lf 121506840682651) (lf 121506840682651)) (node (lf 4765294659) (lf 1026943867054456884) (lf 4765294659) (lf 4765294659)) (node (lf 15504007367) (lf 1103486373048336416) (lf 15504007367) (lf 15504007367)) (node (lf 3342663) (lf 7674755343157132083220) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 85765396856843) (lf 8191237158922709663770) (lf 2483101701)) (node (lf 1368103) (lf 131948911951912) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 1053959967663112256) (lf 7449731147) (lf 7449731147)) (node (lf 202317723713616) (lf 7231817306008113594376) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1302673) (lf 128652189450292) (lf 828759099599880230) (lf 1302673)) (node (lf 4228243499) (lf 1144008871808237612) (lf 4228243499) (lf 4228243499)) (node (lf 794711) (lf 9371909876321398472788) (lf 794711) (lf 794711)) (node (lf 1941725) (lf 8191291192222633558024) (lf 1941725) (lf 1941725))) (node (node (lf 10256777044239291965446) (lf 1117010364392734806) (lf 8781541996272953114686) (lf 10256777044239291965446)) (node (lf 135802505339063) (lf 1080963973643681844) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332689952801) (lf 1103486371437723656) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 7674728317161321299980) (lf 3277089) (lf 3277089))) (node (node (lf 6375612447) (lf 85767007764508) (lf 6375612447) (lf 6375612447)) (node (lf 6778560579) (lf 1117021358502264884) (lf 6778560579) (lf 6778560579)) (node (lf 16712081639) (lf 1103496269324222506) (lf 16712081639) (lf 16712081639)) (node (lf 3359067) (lf 7305649325995941199894) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 9328656424) (lf 7674593220167616217120) (lf 13221666949)) (node (lf 22542605918217) (lf 131948912050216) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 1144037459110920256) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 6272631650169745866760) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 1026920779659116598) (lf 8781532975879558823974) (lf 3288604689)) (node (lf 1450033) (lf 1053936877918748716) (lf 1450033) (lf 1450033)) (node (lf 122610379350219) (lf 8412697199984778100822) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162371) (lf 8781316788803793485836) (lf 3162371) (lf 3162371))) (node (node (lf 10805747849) (lf 1144039658134208523) (lf 8781650092559614853200) (lf 10805747849)) (node (lf 12819194011) (lf 119852807847988) (lf 12819194011) (lf 12819194011)) (node (lf 15504023779) (lf 1103464382010146836) (lf 15504023779) (lf 15504023779)) (node (lf 3260715) (lf 6051225691885624573972) (lf 3260715) (lf 3260715))) (node (node (lf 14966841503) (lf 1080949679992700956) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 1053942375476985910) (lf 1630279) (lf 1630279)) (node (lf 131407546245323) (lf 1103496271203270726) (lf 131407546245323) (lf 131407546245323)) (node (lf 3457381) (lf 7305703369191469744150) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1138699) (lf 94562295316491) (lf 7674737335355692335136) (lf 1138699)) (node (lf 15772000427) (lf 1026938369496236072) (lf 15772000427) (lf 15772000427)) (node (lf 5704933445) (lf 981901273039798348) (lf 5704933445) (lf 5704933445)) (node (lf 1108019663920054450) (lf 6494019600652427411464) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1812111379) (lf 119852807749643) (lf 891813893100847152) (lf 1812111379)) (node (lf 132503030849709) (lf 8855392013067104190508) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832853149) (lf 9150593986731289870426) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 7453178237092054122508) (lf 3293449) (lf 3293449))) (node (node (lf 120407194837147) (lf 1026906483658653724) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216672799) (lf 1144030862041055284) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369789637) (lf 1103475377260806166) (lf 15369789637) (lf 15369789637)) (node (lf 3424567) (lf 7231871355800711905300) (lf 3424567) (lf 3424567))) (node (node (lf 2617548835) (lf 9371954881531346681884) (lf 2617548835) (lf 2617548835)) (node (lf 663621) (lf 9150566945342316298294) (lf 663621) (lf 663621)) (node (lf 15906676909) (lf 8781280757807751200776) (lf 15906676909) (lf 15906676909)) (node (lf 3309935) (lf 8781587010278994346006) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 155655) (lf 3457393) (lf 7305631313796454940698) (lf 155655)) (node (lf 11476967587) (lf 8634112140179386712092) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 8855491097756464660534) (lf 1663051) (lf 1663051)) (node (lf 69826572574823) (lf 6272559592575707807752) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1155211) (lf 1008900880973791243) (lf 828753601907441700) (lf 1155211)) (node (lf 26941055131685) (lf 1035947767908483112) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112149942421) (lf 1144030862041055308) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523817079) (lf 8781415865796572561416) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 125353654517824) (lf 7453376415266868084784) (lf 12013707411)) (node (lf 1080961229026328720) (lf 9371909854331165917228) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1826911) (lf 9372063002007264231514) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 7231844329804901122060) (lf 3293453) (lf 3293453))) (node (node (lf 14698143899) (lf 6715389547731715719196) (lf 14698143899) (lf 14698143899)) (node (lf 17114325175) (lf 1053959967663112244) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 1103490770423824406) (lf 15369543845) (lf 15369543845)) (node (lf 3309887) (lf 7674611227969055965204) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597575) (lf 3416479) (lf 8191120065332397817882) (lf 1597575)) (node (lf 55528894341157) (lf 1144008871808172072) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920104516) (lf 1008922871206674496) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140203773485287) (lf 7305586267904576503816) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 139275) (lf 117653515960331) (lf 936849888569327652) (lf 139275)) (node (lf 792728653582860428) (lf 94562295382060) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804653068439) (lf 1144040757645852748) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783927) (lf 7674701293364533772296) (lf 17114783927) (lf 17114783927))) (node (node (lf 14295408787) (lf 1008922873824018516) (lf 909835988728627270) (lf 14295408787)) (node (lf 34638307581975) (lf 9150638997438796218412) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245099679) (lf 9372063014101892137072) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293463) (lf 828759097855049740) (lf 3293463) (lf 3293463))) (node (node (lf 121506840682637) (lf 1035913683047710748) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624713411) (lf 1144037459110920244) (lf 13624713411) (lf 13624713411)) (node (lf 16577781959) (lf 1103489671851704356) (lf 16577781959) (lf 16577781959)) (node (lf 3342667) (lf 6272586621870053474326) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483200005) (lf 954848888546885643) (lf 8191291202118238208026) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 1026920777309929512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510223437) (lf 1026940568519524416) (lf 6510223437) (lf 6510223437)) (node (lf 16175194349) (lf 8781343808202534502408) (lf 16175194349) (lf 16175194349))) (node (node (lf 1433735) (lf 136348770959412) (lf 8781442903887011250214) (lf 1433735)) (node (lf 11879702699) (lf 8264961094718503436332) (lf 11879702699) (lf 11879702699)) (node (lf 991317) (lf 8855446078252865290324) (lf 991317) (lf 991317)) (node (lf 1720444884563640382) (lf 6051198665889813790732) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14429708439) (lf 1080983764853276683) (lf 8781541999571487998020) (lf 14429708439)) (node (lf 105015642841239) (lf 117653516058676) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025113761) (lf 1103503963624030216) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227943) (lf 8191264172823892541452) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 1026906483658850332) (lf 6375596055) (lf 6375596055)) (node (lf 6778560517) (lf 100060658925622) (lf 6778560517) (lf 6778560517)) (node (lf 16644882660) (lf 134702926594110) (lf 16644882660) (lf 16644882660)) (node (lf 3162463) (lf 828753600967917590) (lf 3162463) (lf 3162463)))) (node (node (node (lf 319495) (lf 119855827861544) (lf 7674638256163890004000) (lf 319495)) (node (lf 1333091880732508168) (lf 125351037075496) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14430150867) (lf 1144039658134208576) (lf 14430150867) (lf 14430150867)) (node (lf 1666396739890462770) (lf 7453223270889304653832) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456909) (lf 1116992772475125814) (lf 7674755353052736733222) (lf 11879456909)) (node (lf 26941055115281) (lf 981879282807177260) (lf 26941055115281) (lf 26941055115281)) (node (lf 122610245066955) (lf 9150593984532266614870) (lf 122610245066955) (lf 122610245066955)) (node (lf 3285391) (lf 7305586270103599759372) (lf 3285391) (lf 3285391))) (node (node (lf 87970997764232) (lf 1117021358502264839) (lf 87970997764232) (lf 87970997764232)) (node (lf 11946770586) (lf 131948912148532) (lf 11946770586) (lf 11946770586)) (node (lf 15504007363) (lf 1103475377126588436) (lf 15504007363) (lf 15504007363)) (node (lf 3211569) (lf 7674539170375017906196) (lf 3211569) (lf 3211569))) (node (node (lf 10625756950164884652048) (lf 8486457122796149047324) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127008023044291) (lf 8265096208204882935862) (lf 127008023044291) (lf 127008023044291)) (node (lf 129207851638955) (lf 5534653800828964536328) (lf 129207851638955) (lf 129207851638955)) (node (lf 3424615) (lf 936849887629803542) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286739) (lf 3391859) (lf 6125057707475405668378) (lf 286739)) (node (lf 12013854883) (lf 94561490010152) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 116553870311488) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833839) (lf 7453151213295266594824) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1155085) (lf 100064618266676) (lf 8781397866791225835556) (lf 1155085)) (node (lf 24741897609229) (lf 1053965465221333032) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098995421161226388) (lf 1117010363385823308) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800679) (lf 7453277314084833198088) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 128652189450304) (lf 7674755358550294872112) (lf 14161207443)) (node (lf 3691421747) (lf 8634058105779951190060) (lf 3691421747) (lf 3691421747)) (node (lf 69825364451415) (lf 9150612004428334268512) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260687) (lf 828752500785184780) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236565) (lf 8486276978811053899804) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551833759) (lf 1008926169741606964) (lf 140200551833759) (lf 140200551833759)) (node (lf 61029808365607) (lf 1103475377529241626) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178821) (lf 8781442893991406600212) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 3441023) (lf 7674638252865355120666) (lf 1335443)) (node (lf 125905692565637) (lf 116553870114856) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920055308) (lf 1080980466318344256) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1144046262788374758) (lf 8781325793804024987656) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 385035) (lf 123154362794036) (lf 7674728330355460833316) (lf 385035)) (node (lf 1062946280693858444) (lf 981879282806980652) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108007568553951382) (lf 1144046255204073548) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372063017957162926262) (lf 8191237149027105013768) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14295408773) (lf 1053958870366240852) (lf 999913478834339920) (lf 14295408773)) (node (lf 11437512780695877238806) (lf 954863182198259764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926708973726) (lf 1103466580228128776) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244315) (lf 882806691430170636) (lf 3244315) (lf 3244315))) (node (node (lf 990879889489084556) (lf 1144000075715215388) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161600707) (lf 1117018059967332404) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 134702523793446) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457357) (lf 8781343815899115896854) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000343173) (lf 1116978478555529244) (lf 7231862355198526914592) (lf 10000343173)) (node (lf 127005875298467) (lf 116553870213160) (lf 127005875298467) (lf 127005875298467)) (node (lf 101553901350691461298487312) (lf 1117012562409111616) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507191877809) (lf 6493974564656153624584) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1140957193) (lf 100064886784054) (lf 909828290939273254) (lf 1140957193)) (node (lf 11745452199) (lf 94563100786732) (lf 11745452199) (lf 11745452199)) (node (lf 52232909840411) (lf 8855464092651374805076) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310388927) (lf 828743704692031500) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7896026205551422750854) (lf 1053965465221333003) (lf 7674755370644922777670) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 126450682822708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1013431976714698912) (lf 1103466580496564236) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408169) (lf 6051207677487115059220) (lf 3408169) (lf 3408169))) (node (node (lf 12819112095) (lf 1116978477548437532) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182341) (lf 1008906378532094006) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 134705074077790) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342687) (lf 7674593214670058078230) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1368199) (lf 136348502523944) (lf 936849888300892192) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 1008922871206674472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698602707) (lf 1144040757645852736) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 6494001586253917896712) (lf 2007219) (lf 2007219))) (node (node (lf 14026940553) (lf 116553870213127) (lf 891813892698193962) (lf 14026940553)) (node (lf 62125695672337) (lf 1080958476085723180) (lf 62125695672337) (lf 62125695672337)) (node (lf 999920078253867210) (lf 9371972927815693402198) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3449251) (lf 6051225687487578062860) (lf 3449251) (lf 3449251))) (node (node (lf 101165808386184) (lf 1144050654123114616) (lf 101165808386184) (lf 101165808386184)) (node (lf 532509) (lf 981901273039798324) (lf 532509) (lf 532509)) (node (lf 8634112179769926238370) (lf 1103489670777962516) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391797) (lf 7305631310497920057364) (lf 3391797) (lf 3391797))) (node (node (lf 15100813471) (lf 8412679153700431380508) (lf 15100813471) (lf 15100813471)) (node (lf 1035945575395639430) (lf 9371900852629469298742) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1062978719843958954) (lf 6124949611188743929864) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3391851) (lf 7453367393773962166294) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 828753601236353050) (lf 1106053)) (node (lf 8338730055520019054755) (lf 954857684640038952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119860392116362) (lf 125351037075520) (lf 119860392116362) (lf 119860392116362)) (node (lf 110621361578709332567638062) (lf 5682272789415183171592) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 81000834017446539126980612) (lf 4295393291) (lf 7674611236765148987428) (lf 81000834017446539126980612)) (node (lf 11068262641749675245580) (lf 1117018059967332392) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6376054855) (lf 1026943867054456908) (lf 6376054855) (lf 6376054855)) (node (lf 7986798647) (lf 882806691161735176) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 119852807847947) (lf 891817192172601406) (lf 1220629)) (node (lf 12282388627) (lf 8855446056262632734764) (lf 12282388627) (lf 12282388627)) (node (lf 105785658223678075989245982) (lf 9150639026026098540640) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195157) (lf 828753600296828940) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 819740897712701468) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362477601) (lf 1080983764853276724) (lf 4362477601) (lf 4362477601)) (node (lf 13208400238163494748198) (lf 1103475377931894816) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3227975) (lf 7674728321559367811092) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 85770966990876) (lf 7674701303260138422298) (lf 1089541)) (node (lf 125355399856260) (lf 125351036878888) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449747535) (lf 1008923970718318656) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712696983726) (lf 6272586614173472079880) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 81605370723245044590002182) (lf 126450682724363) (lf 8191246171619522560036) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 1053936877918650412) (lf 4228259887) (lf 4228259887)) (node (lf 6510272597) (lf 8634040113371674230868) (lf 6510272597) (lf 6510272597)) (node (lf 136905708437688) (lf 8191246156226359771144) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10256632915856606773254) (lf 1035945571099918422) (lf 7453376422963449479230) (lf 10256632915856606773254)) (node (lf 101717107957911) (lf 1026920777309929524) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 1103475376321282056) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 7453340366678639755276) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 8264961085922410414108) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 1117019159478976564) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 1103512761730449446) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424597) (lf 6125057705276382412822) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074117765) (lf 9328558120) (lf 828753601639006240) (lf 11074117765)) (node (lf 1035927981531652230) (lf 125351036977192) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16107839632) (lf 1053965465221333056) (lf 16107839632) (lf 16107839632)) (node (lf 16174948529) (lf 7453205256490795139080) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214731785) (lf 963870384875814966) (lf 7305793449980110340134) (lf 2214731785)) (node (lf 16040452263) (lf 1008900880973955116) (lf 16040452263) (lf 16040452263)) (node (lf 1558295504352788506) (lf 9150639019429028773972) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 140204243140798) (lf 7453151215494289850380) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10805764233) (lf 1035953267681312868) (lf 8781587036667273412678) (lf 10805764233)) (node (lf 16644513974) (lf 139646432968756) (lf 16644513974) (lf 16644513974)) (node (lf 6913040483) (lf 134702523580428) (lf 6913040483) (lf 6913040483)) (node (lf 3162411) (lf 7453160227091591118868) (lf 3162411) (lf 3162411))) (node (node (lf 14966579355) (lf 1026906483658948636) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276495052932) (lf 1080963973643763766) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1630361895557480490) (lf 1103492972534120516) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3375461) (lf 7674611229068567592982) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9740061023700435124228) (lf 94561490010123) (lf 7674728328156437577760) (lf 9740061023700435124228)) (node (lf 129204361732267) (lf 1144030862041055272) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698569875) (lf 1117024657037197376) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 7453232278088559411208) (lf 1859795) (lf 1859795))) (node (node (lf 7674638256168252833928) (lf 117653516058635) (lf 8781541985277836836906) (lf 7674638256168252833928)) (node (lf 91880723694654925561987088) (lf 8265096202707324796972) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 999919527894007962) (lf 8412724223781565628506) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211529) (lf 828747003226963980) (lf 3211529) (lf 3211529))) (node (node (lf 10404368996933625331722) (lf 85767007567900) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1564735) (lf 1053958868151468084) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 1103469879702585366) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522869) (lf 7674584206371291693076) (lf 3522869) (lf 3522869))) (node (node (lf 15100813457) (lf 8486511165991677591580) (lf 15100813457) (lf 15100813457)) (node (lf 663623) (lf 9371909859828724056118) (lf 663623) (lf 663623)) (node (lf 15906726061) (lf 7305541231908302716936) (lf 15906726061) (lf 15906726061)) (node (lf 3539307) (lf 8191246163922941165590) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 8781397861293667696666) (lf 1597573)) (node (lf 55528894275619) (lf 1026915279751708712) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388921925) (lf 136347495530560) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735787) (lf 6272568599774962565128) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 702640716170477700) (lf 116553870114823) (lf 7453277329477995986980) (lf 702640716170477700)) (node (lf 130303739125901) (lf 1080992560946429992) (lf 130303739125901) (lf 130303739125901)) (node (lf 122609976631495) (lf 1080989262411497548) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130775) (lf 999900281473581064) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046450943836164) (lf 131948912148491) (lf 909834889216999492) (lf 10182981046450943836164)) (node (lf 3557187605) (lf 9150611975841031946284) (lf 3557187605) (lf 3557187605)) (node (lf 140202833862871) (lf 9150666050922397696102) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162391) (lf 828755799320117260) (lf 3162391) (lf 3162391))) (node (node (lf 86322065875085) (lf 963856087936040988) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 1035951066443415604) (lf 5033730115) (lf 5033730115)) (node (lf 15504007335) (lf 1103489671583268896) (lf 15504007335) (lf 15504007335)) (node (lf 3490121) (lf 8191264177221939052564) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630585349) (lf 85771235524636) (lf 7453376403172240179226) (lf 4630585349)) (node (lf 30239724216359) (lf 136347495333928) (lf 30239724216359) (lf 30239724216359)) (node (lf 6375989319) (lf 1080981565829988416) (lf 6375989319) (lf 6375989319)) (node (lf 202317723713584) (lf 7305604282303086018568) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433745) (lf 131948911951883) (lf 7231916401692590342182) (lf 1433745)) (node (lf 7449468971) (lf 819749694476828716) (lf 7449468971) (lf 7449468971)) (node (lf 8120967255) (lf 8265123246295321624660) (lf 8120967255) (lf 8120967255)) (node (lf 16376496348) (lf 8781587002582412951560) (lf 16376496348) (lf 16376496348))) (node (node (lf 84023517546408279781031942) (lf 1144031961552699403) (lf 8191291221909447508030) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 1116992771199516724) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510223393) (lf 1103489669972656136) (lf 6510223393) (lf 6510223393)) (node (lf 3195173) (lf 8191237151226128269324) (lf 3195173) (lf 3195173))) (node (node (lf 2080595991) (lf 954848888547180572) (lf 2080595991) (lf 2080595991)) (node (lf 55530505150531) (lf 1144042956669141044) (lf 55530505150531) (lf 55530505150531)) (node (lf 16712081637) (lf 1103512761998884906) (lf 16712081637) (lf 16712081637)) (node (lf 3391835) (lf 7453223278585886048278) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 9060319272) (lf 8781397864592202580000) (lf 13221798021)) (node (lf 26940786663433) (lf 136347495432232) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839167571) (lf 1035953265466703936) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 6493992579054663139336) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 1053942375476805643) (lf 7453376409769309945894) (lf 5436088337)) (node (lf 35737416622125) (lf 1080958476085624876) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610379350171) (lf 9150566962934502342742) (lf 122610379350171) (lf 122610379350171)) (node (lf 3187075) (lf 6124994649384040972300) (lf 3187075) (lf 3187075))) (node (node (lf 12416458901) (lf 1080990363466727526) (lf 12416458901) (lf 12416458901)) (node (lf 12013887643) (lf 123151745384500) (lf 12013887643) (lf 12013887643)) (node (lf 15772459235) (lf 1103466581033435156) (lf 15772459235) (lf 15772459235)) (node (lf 3309867) (lf 6272586620770541846548) (lf 3309867) (lf 3309867))) (node (node (lf 8191210140627843104918) (lf 1116978477548535836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302181955) (lf 1080963973643862070) (lf 5302181955) (lf 5302181955)) (node (lf 130307900137643) (lf 1103503967784779846) (lf 130307900137643) (lf 130307900137643)) (node (lf 3506533) (lf 7453277321781414592534) (lf 3506533) (lf 3506533)))) (node (node (node (lf 106507) (lf 94567328645164) (lf 8191246169420499304480) (lf 106507)) (node (lf 15772016811) (lf 1053959967663112232) (lf 15772016811) (lf 15772016811)) (node (lf 5704933397) (lf 1026937269984591948) (lf 5704933397) (lf 5704933397)) (node (lf 2040053) (lf 7231889363602151653384) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 119856096297024) (lf 909828291610361904) (lf 1812127763)) (node (lf 132503030833297) (lf 9150539918246993887276) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101305045) (lf 8634103167064992415834) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 7674539165976971395084) (lf 3178765) (lf 3178765))) (node (node (lf 10537361555) (lf 1053928081825529884) (lf 10537361555) (lf 10537361555)) (node (lf 11732417495893667069982) (lf 981902372551442484) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789605) (lf 1103478675795738646) (lf 15369789605) (lf 15369789605)) (node (lf 3473719) (lf 7305658332095684329492) (lf 3473719) (lf 3473719))) (node (node (lf 2885984291) (lf 8634103132980131954716) (lf 2885984291) (lf 2885984291)) (node (lf 5436383241) (lf 8412724203990356328502) (lf 5436383241) (lf 5436383241)) (node (lf 1080994218402152620) (lf 5534689829625983565832) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3342703) (lf 6051252716781923729434) (lf 3342703) (lf 3342703)))))))
set_option maxRecDepth 524288 in
private def p40310 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c050517380de45ca128c06f04a11066046841884b301bc12c425580de0952129c06f04a5095e03782568507022c141448d8d0612320a7c06d029d027e043809e8147021c051458b8d02162a249c6830925123e341848e89171a0c24544918d06124235bc67f0d6d45b6044916c831702240c543ed80e20fb295ac3ad233d4ace0289190a56303bc911516980de45a2957c2d901954ab62b083b6a483490403b52ab810203f40c78172a55315ac01a523b81b248ea953c2b701ba0e5417b52518382019c1939250a32f151c8cb52a58b0e0f521f7c07107dd4a8e0e88534a54314c4299929f88de13d294ec5f70555492630f86d88e634924398523d81e6115a3c3c7cd0f0d1e9e3c487a68e571bfc384c8230e551b7e06e8085247a14fc36f8708a53703ec09b52998112075c92c5297820a00d294ac64d06094a4e1129178a523081416b928780de4a1a947c1cd01954a3601983d8a4d7081411b414182820452387c2d30c6d02de38780b6a47b10c491e407b804a007403d525981ea032a917d22f012d1c8e16692588e371fec38d470d80c602dc031870d102e1c8c9358136a5170e540f2528981d206ca943c5a504a54a16041923ea4e301bc93852838b264a0640787e4a4db0e8493651f7857647da93fc0f524f91e563ca87a3904a1e8a93ec08b058e032a20dc08d08352a7e17f80ca8ed702dc3b58138953b2a7454f860b154549ee03782c9019549e6114836b05ed1d2e193874aa4ef0c9c91f52758072025a939c6f90eb549c62d583ec8e271c4c05b526f80c604e2936c5cf082549ae1928250a4d31c2405b52678cae116a11dc23b048d203e413880f0ccd499632b8308a4c7018c12e803d00ed489606b825f056a1d2a17dc39505f5481605e80c90d86186431c83088e97018c91287cd0e96091400780052409489603186fd0e4e48923c2c7fb0f09498632b8304a4bf486c397475f8f9a1d7a92ec2070555496e326918c8f3b1e243ce52598c9a0c22917d22f016d495e10382308e171c2c05b520f816e483c0b9525581ce0c02920d24103c9494e1029214a4a303fc09b524f88c61424269524d8a123442136c08304d9492e90d873aa4931fec3ae52478ebe1f3438347b381ce0a8418046ed8dda1eca922c2c904a11d4e4048752a41b20b43dfc8270f7d207640f881c8e231c4405b47b5904e1ed2414c82b1052477a3acc26f016e48343ac475790461d5a921cabd06d62b8a3a3c8170e8d490639d86f9902e1be291dc06704be48ea91fc065016e1dac09f523d81c202da91dc03b00ed1c064128700a3e747cc17c5239a2de1f5a8fec66723fa1f5a913c08300ce0804913826f246f1d1491ac8250eb148ce0339226a46306dc0c880b7012a48be38488230dfd48b6069829305f148ae3028b228ddb02dc3768712a4531c3405b4797902e1e5a913c201048d489603b8003026d488e028918ea443024c17b8701104a1d9a90fc08d019548763b580b68dcf1b9c05b521b902e1c8a3b5c723102e1c32373c6e70e1d1bae375876aa433182c55a471f90461c7a90bc065007a035c8f8c077016e47c437a521585aa01bc19c8250a4031fec39851af844a3382392d1af05ed1b9e3738725026d1d0e9008742a42706fc09b521190461d0a396c8250e59483e396920d904a1c2a36fc6df24171cdc0f35209817a0c02903c7250ff61d22902c13700ee480e38f920190461bd28ffc7390e2f209438b51fd9056203220ec08d083947ee375874aa3f320b43f7c8270fdd08ee3a580b70dd61c42119c233003a08ea8fbc201048947d617b91f3816e1d948f8c8230e1147be03782d5040a09428f6c06f05aa08141294807906218fc378c6f1100d47ae00f8033046147a60299180a2e31a1c8b851e78d0e1aca3c0c6230da91bce3798780a3cb1a0c35b51e3841e084433e51e182920d428efc6870d911dbe413876ea3bb03cc0fc51db85e618fa8ecd1a300692c761798b1ca3af1a4c364477990561de28eac68308ce140c096848ca3a70dac55951d1861e090419548119022199a3dbc81f0f6d473e34d86d48f7b20ac3de51cd81e20c02377c6ef0efa0cb28e5c36306ca0c6414151c9a38e19f23b8c81f0ee1191e32386bea38f00bc018856ea38b08541698282a3871b1431e91c1905220ac40051bf8d260de419551bd803600c41e951bb8412081c1b351b986c60d9c045820705a20a0a8dbc4a5093e04528dac3ad082d46ce04683ad083946c617c91af8e86208c3b251ad817a14c429786a509610fae0ed84a50a5d0fa603883eb0d520fa28d5c79923531fec39251a787d646962ce85a70cf9468e104820b0cf912b635484ad234301c41f5519f80e20fa28cec69b0d3e14b28cdc10908f146663388677095d465e0e8852e8f8f208c3e351958cfe1a6c35b51938a8e116a8c8c06b01da01ea8c7c06b00f546360788308a3170b3431a4417811a105a259c4b30ce612b28c4c5490d7d461e2a186bea30b02341d38416a30701c41d283eaa30301ac077807aa2ff07442a38530a2fb01ac1f5517b881617528bcc6b30aea45de40d87d9904e1f628bac40b09ad45ce2d99168a2e31acc363881922df20ac414516d8226062a8b5c46b08da00d28b4c20d059e09628b3c50908c613428b2c4c1099230da8b1cc41097a316a8b0c24104c5457e224844d1935) (ReplayFast.packedGroup 6 0x14042a653f189fe1afa9f7c4ff09154fb623784f0a7d7181436353e98a024b829f3c2d107214f96234848aa7c717cc35f53e181d211629efc3ad23414f762fd85c4a7b717f435f53d98ae64f5e3ed87f087b717dc35f43d187a2007c1ed53d58de219129e9c7af08594f4627d846909194f3e1e4842ca79b11a424853cb8d021afa9e4c18303614ee69dc85d4a78f119c24753c58a0e1b129e1c46709194f0628391dea77f09f41b345d58c0a17529dec55f0bd14eee33786bea7731fb43d453b78d5a052425753b58a1613529d9c4fd2763060c27853af8ac6158401a53ad88d213ba9d5c67309dd4ea6338858a953f0bf454f53a78cd21afa9d2c625019607b4228854ea747189406541ed83ea07b406553a1825a12329cfc2d90c6110ae3fa87b108554e769c2854e8857112421545dd8c62177435f539b84fa17aa485c27d06c122de45b836b12154e663d787c2a72f021403f9390a72b0214041938ca72720743f85391889610aa9c7c45101954e362ac85d6a717118426b538980ce1e6c3cb91fb2452002c1235387810a10f43ea5385810e03940655383803608c2940c3a5233d439e9408594a1b3100c20090e721b24e06074937f80b2027a9bec05b046d4c8e0799322a6f7036c06780d91e594de60e8937781e6032a9bac04100ca03449b8881726e71c7c37f5371832e024a9b7c2b7072a0dfa9b6c681046d4dae2b285e8a6d30adc1ca871126cf1e1c1bf536581a6108c0229162a6c714040d9536187f61004881535f809a027a9aec46f09dd13a6274916ca6b71a9436a530981264c240f3535981da4d5e029918ea6ab07141938136a44f036412f82bb0402489a9a9c46f09f214642775351874a4d3e252919ea5370aec100929aa60717d498152a98ada4aa29a6c6390c2d16c62d88435087e453a2d8d15b086645422d6c5ad0b6219f29a5c6c10a694d262b7867ca68f1a0c35f5345810e06c29a1c5030d7d4d061d883af0cf94cfe0d3809ea67b1f2c28a533b8596499299cd26d07a54cde233848aa66b1fe43e084d0a6671184268533183fa498c3a18244a4cb03d4932532f80da0764065532d8d4a147c36b520b8e3e482a995c5f32653187c2f65295859a4a52947c06d251d4c9e32b84568cab195435f532581e2115422b865523114c8e2a381f8a6430e4498fc31306cd4c762fd82aca6370b2c0ee9258a63318d431993178aca17ba98ac5f705594c4e081814ea623017c1e9530f83b201b4957530d8b1a4682985c1e7012a4c263808738a60f49b41eb5305894a0fb2981c55f0bdd4c0638c8702a5ff1c5c08f52fd8be617ba97dd1492306453a93ac719243649d297ac0dd032e010497a52f98c72171297bc42501294bd6145929aa5e700e403b52bf80ae4afa978c53f03cd4bbe09c920704954bb609c91a90dc94bae97480e508ad4ba632886bea5cf0c941ab52e5874a0f4a971c03307a94b3e10082b3259d0a26144826ea5c319fc35f52df82721c7c38a52dd809a038c8c752db893a04fa96cc7d524154b5e16c8634a5ab120408f52d38272497c0ba4f9f9f3a10d421b8f9f1f424b460ee92aea44f0a2c01c92268e6305cc3988272854b0a9435f4239a34608e2967d23b0dea1d5c13952cd84020acc143804704de1d6c3a0832104514b2e35286d2a59317dc15452c78da20b641c852c58b0e0f5a961c7bd09a14b0607f81b70dfe1c240b952258126489438152bf8b0e4af61d283d4a57703a405052b9874a0f5a94dc093248f491c1375275823e12e409c43ab875600d2937c1a70d7d49b61d583a90cf949a602b82a50141480e03b9203242548c6352851f0da548be06c82b3007a0a1c0ff922784de1d6c912c6f900ed48860798454a42f1d1491a82728f0b1d743c2837e8e1b01bc3865205888648128d3c07f2441458e03f922e8477019c11d482b81a248c2413c071234d20960dc9216895b12b425742fb856e0bea411c08524d9207e8b29162902f06e494d481580e24962409c1b924dd20460dc9224901301fc93a47ff8576489a3fec05b046101de031807682e702040b9424580ce091204bc07f012d09be041826e82eb02040ba4179810205e2049c07f01251046042841087cb01a41f2424b80ce092a123c067048d09260338248827f019409f413980ca04e209dc065027504f6032813c826f019409b440f810a103a04ac07f01291fee225842684e7020c1394413810a104a138c08304e105de04081768ff3207c40847e7903e1f9a3bec81f0ef91d4640f87508fb7207c3ed47ab904e1eaa371c8170dc51eee40b87ba8e83205c3a04719902e1c623eac82324d11b7641186dc8f43208c3fc478d90461e823bbc78d0eed1d8e3c687628eab1e343aa47d38faa1f4a3e2c7d50f891ee63ea87b88f631f543d8479f8faa1e7a3f9c8090fe51fa640487e88f5f20243d747dd90121f72374c82b0dd11fb641587ec8fc720ac3f147898f121ffa3e7c7890f9d1f363e687fc8f971fec3e5473d8ff61cf2370c8250dc11cfe412873e8ccf2054333480d9026199a374c80d0ccd005637480148dcb1b9400a46e38dc60052370c6e100291b7636e8014a483035c03192408383070415e837ea3ef019c8fb521381fe019490952ab836e4aaa922c06f2489479634f91e4a38b022c8e252b781de116a8c9c0f32325029604380a48143)) (q (ReplayFast.packedGroup 6 0x1bec1de8dfd1bf6038479143bda6f63c9491d84031e3905de08083250cf619d40ac84af04e212c40af8163063205dc16a825082ef0d6419281cf06b64b1c03883bd0ece1cac16581768ecf14640fc84fd03610ef618c831b06b2073c1ad92c700e2021c9c282b105960e242c78fa1006e01646f3876700ca380471b8e351c7a38cc07d80830402096c143826d0eb61d0437183bd04551d9e0389385056203643b38ee103e6382412f80770dea1d5c771820104da0a140514ee388024082704d015203e406c80785cf04c248ba3b3d1b51dbe14642e681f9031a1d9c12f8ee3259e38248104ee39ebe48bc7ae4e0981b2097c03b86f70e2e03ec96a4de79c721004814476788024062395cef31dea3b0c6f48f011de21d9c9674177864a073c9638679092a0e44065851f06b20d6c04681f90be206340bb832d81f603fc7614177811a497c7798f010e0e3bf2080c325039e19ec33a8159095e4b1c13884b100e2057c33c810102ee0cb47768ee30596032c1ac872a865b09c433a867b02b212c403884af02c6073c9c282cb1c420cb406d8fe10eba01642008fda8ebb073c2a381a70cde1afc05085fb08b1199e0e781a70cde015c15292ba8b1f015c337867b0cea468c04381cf06363e82196c1590cea19ec2588071039e12bc9c282cb05aa3f140b18e2104e2069c333803b05a23f4c158858f065a07e407e819b1f51199e33a866f0cf609747dc91a300ae0a94118458f82b2058c33a867b096201c40e784af270a0b2c710803b05a23f4c16a8fc50562021c138851f06b60c6c18c8fa91f4203f402b832d04ba3ee20d3c545034e07e2196c0830402019c03b86f524221b74919839b261905de0e78f551d820b2c9c24101864a073c33d867502b212bc9638271096201c40af81630cde0c341bb875d05620b5416881771ea23b047a98dff1eb6097c06c832d03f215141ad8100865b0c940e792c71eb619bc18683770336069c080cf4d02020cb435f410180ee040437b432d807a49a47a741018106080403380770dea4844919858d0d2e163c196877b101e0404370839b234105de192827102ed0e8e1d28059014217f41ec42898076018c12f923b04021bd437b875724221c5c9198697065a1bcc14480830b9a156c8d98de70b9e3ebc33380fd07461b726f3cfab0cce03f423f811e82ef056433d8675095e073c96381768ebb073c963867906b238220bbc31906360d6c1ac86750cf605642588071095e057c0b18679039e382406182b105aa0e246f3875d1c3e3e9c7e180fd1f0e48ec0fc85310dea0634266870902ed3e1e2a384031fad1d7633d8675095e12c47d08f870eb93e860388035075a3b840f9809e8ebb19d433d84b1095e19e402b8fa10eb61d7437c92011f7e3b842a38fad1c3a386c12d92cc9f7f3b7c2f585f70be646d405184cd0a32063422c8fad1c2e03f40bb4fada476100c7e74fa184e650341008fb69f0f19d433d84b1095e173476f8ee103e6027c051803700b2015c1428f871c523efc7e681ff24e53e1e04185cf1c5e3f447d78ff300c648ec10080fd073e1b8437b4ee183f2069c9504edf875a10626f3cde71dda3b8476f923b04021bd43ab82730b9a173c77491b309ba14640d881f89c13073c9c280cb1dda1cae770808d0be23ba4383c5cf121e0dac45e42718cf619d40ac84af0962057c0b181cf064a02e405f80cd01e6039407883910d821494368835906b60c6c18c8e090e5609c47608ee11bce3bac77682b3283a18ec21b86f50f42185c2e685cf23663ba2138c0711f0e01041388fd71c563eb4159828b0326024c20086ff1fe21d5c1d29415006a017c7e0427184e2100c70f427180820acc1458fa104e21d7c38384030126064c70b4fa18b9a46cc2018e2f0b9e38a27c3cf59080637fa395c4950e563c9403f8fa11f0e3d9c7d282b3051606fc07f81390ed61c8421e923528323e727d0c07f1f423d7c7c481bf01fe0ae47914fa180fe0acc1458fa1080638027d0c1bf01fe04e43b58721086e10c491a8fa1283309c42e691b29e4b3b2c76e8ec31db2020c15981bf01fe3c8e21b876a8e57125419280fb0e5650647928f231de60ae421b8081037e1daaa0cc0fb01060acca0c81bf02721dac8d486fb283a37ec21b8dfca83b48ec20182511e3950666f484031dfd1d9e2e685cf23663bf2395c495064a5064395941b1c6e391c159828b0c7610dca0e8761246a1e243b3861905f2163412082531c695076136820104a238d23b5c0650ed5506e07d819324bf06fc0b9925f02711cae02080fb1d0a1cac721541988065062395c193037e0a2c0b9872b01255066a0c9049204a506c15c828b040249ce91d927304d950660209418a837094480e520f80be161c11b4e099c12506c71c8df31d2238847498e7d0102064c07e81bf00ca10dc15f920ea837100c01d8f2d1fc240bca0cc0fb032606fc93a872f02e5505e02f8034a82b07fc147826c9c1338242018f8ca827159ca08c6ab0cf9503e05f86d10c65503615981ff050e09baa05c07b04a550260e9810b029d48760dc921d0279501e2e9940586ee09ac1b054038f8a20cc3e187f30c0a174432d86c4a8030d6c990430b81ce0282181c30b017e0c0a9ffc31306c14ff6303863ea7f7181c8e153f98aae15d29fbc7e30fad4fd62ab87d90ae91f4e3e98832a7e7) (q (ReplayFast.packedGroup 6 0x1aca7e1c4ff27853efe21e8faf8c323eb63e687109f573da40c88ec69f5315642ba4fa7811a022428d84f29f43102c2e84f9f881613427c7c5bb046d3e26046808909f63e127c3c40b0bad3e1623484f49ef31af40d74f5f803200ac1184f5b8b3619f27abc5fb05553d5606180b906113d4e1568f51803200ac11b4f4f88de149427b4f4d811a022c99446ef8dde20ba792c51f0a993c8e28584d29e030234044929e9deb021c04485011de307cc0d74eed832e063c77f4ee38ff220ba749c61f0cb13a3e34f86b69d0f0b3c106825294e30b247234a6380b2028210aca710786298a109c213042a19f2741c67d042a0d9a73bc08305661c42723c20504a51e5621c83a107ca1e542094e4181ea116271bc43d074216441f24e2f81fe1daa714c08508761f5270fc0d301ba37aa707c53b0a7e3af2703c68f0d8d243e07888ed839e032a44ec657060521fe078882983a2032a3d0c82910311e2e23084d28ecf45dc359475d88e2128c1d8867c866301b4198472b88de4ec2383c5590af1199e6f380cb01120d9a32fc421083e3b4a30bd3930ba5163e31f840d8de220821dec7b70fe10e8e90684d28733105c2f8433180e212ca194c0f301ca3b62175c3290cbe0cc2144c4cf081d09c6145936482e706fc07f8172820319d433d81cf064a058c0af8159095e12c40388271258e0d6c6f38101011e0e8c8da828905d639047008e371c8e010415f85cf0732103416a82cb1c6a38e410080d30516491c04b4399884205dc72142eb82c6057c0ac867b0cea12bc2588271064a073c963835b0202023c1d191b505120e6424a81cf00e2379c19292c7077a0baca0d8e0e85d7506c0df80ff02721c843d192351c0e385415f85cf087a0baa1ded41b1c1e10840bb8e108733073c0388de71c5237fc7178e1f1c2e01040c9839902ee38aa1ccc43d0b9e0afc06a8421012a1bfc3ab878d05d7104400982728513100c192827102020bac1de81cf0cf619d40ac84af096201c46f3815f06b6023c1d182890722032c28f81f903621af41cc82dd0556163c145887f06d621e22c7c4551fad0e660e782710cf619d40ac84b105d601c46f383991fa64cec7eb4399839e09c433d867502b212bc19284b106b604040af808f07460bac1de82890722147c0fc818d063201c406592c71bce19e48da85f1061a07841bb858f06521df43c583990c2e173c7ef92451f99185e7f192451fa10e661cc890e8b1f163c30b8fdf26763fe230bc66f0b9e3f8c9928ffc8b1f033c01c829125350a2619281cf258e01c46f391b502b2057c186837705620b5416582891dc63f82144c61726460634333858f1eae3f541448fcc8ccf3f647ad82891fa1185e7ac8fd71f9e064c144458f887a033c01c818d03e614c4360858f0e061bfc37c87a100ee097c7e18fcf2326173c9a6458f819e00e4049828b02ee3f5a1dec6750cf6056425881cf095e01c46f3815f06b6023c1d191b508060ef2175c40305d5103633d867502b2073c2588071019623b41b5889c85d70c940af867b0cea056425784b104e2040417581cf00e2379c1ad808f074646d41dec3bd039e4b1c0fc93230a3e411481290490722173c16a82cb203a489c81743bd839e4b1c0388de70cf246d42f881f30a620e240658455208a409438390488747073c3b342eb819e018c03f81cf258e12540df80ff02721c848d4872d02f213348da817705d6100c1d183910a3e1cac0fc43a385620b2c05b910f087a444a175c4030072033c07f81bf027246a437d807704c2097ca0d8f8124a63dda0bbc54708a904060e786750cf6056425884af00e209c46f3832506b64b1c0af8163092a04040bb8081037e03fc09c87210e4e48d439687cd077a4e140d382b1091a05e426682eb0b1e39dc1d1861701b21dac21e840d1f123e94a0686671ef1185e03881cf270a0b2c1588de7258e3e3c7c28f8d087a173c2a3917f0d82185c31c8458874701c40e79385056239dc165813923521bec3ae923b1dda0e8c20091049cef036c218876a8747073c0d3866f07461afa3aec03b00e2073c9c282cb05aa0ac409c921b00ca4b1c2008e7700b23a0c863843d2452036c3ae90c49d0704e48d486fb01b21dac03b843d04c24afc8474e77a17e437406c843d0ed5163e17586750cf605642588325039e12bc03882711bce05dc08081bf01fe125409c87210e5a05e4266815f02c60d6c1de81cf00e246d49c282cb05aa0ac404380ff037e04e48d486fb01020e2492f858f22fe063474180d90ed639dc7cf4e83a186427c88780db24c539de91d90d885d70c940e7867b0cea056425792c7096201c41388de70cf205dc08081bf01fe125409c87210e5a05e426691b50be2057c0b1835b077a4e1416582d5056248d490d82eb1d1e3a0c73b8201071209b42c782871ccd0bae03881cf270a0b2c16a82b1037e02040328de7064a4b1c0b182eb1cde39f474982010b9e09ca175c071039e4e1416a82b11bce4b1c0b18e87245203847768e791d0a3afc10085cf04de0b9c1758a5a9ddb01c40e793851dc70e248bf4e87839e01c46f392c7087a10342188ebf1d0e50343338e6c9dc3012496a4e098b9e185a6f3c08b05a2032a1dec49501fe06fc04083bd0e57063492f43bd892a073c96381f92646147c1c882b105aa0b2c1de8f2d080637ca1dec1392352) (ReplayFast.packedGroup 6 0x51be74583f31d1951b6047807f00e201b40358061056a387ca358ea91c4a394c758849b037211043b588e500220f92a35c06b011e387c038806d004a0fcc0228e271caa06e4a359309050a0a4c3fe8e64a8d70314038806b0046005c0c68191026638fc27493eea8d3005c95d94678bf61afaa32c07100d635041f98d3ea867096ca195463837207a2a30c6270da9517e01380170d061a041eb545780e201ac75b83f31d5e515ca2cc027002e12241e9545780d601c475b83f71d7a351c709544ba5d2115a7fec0c701760c227cdcebb084637ea70ac1832861384e35f80bb1c0b194422b48afa0ea0fe483b484d8c8e216c4a9884d098e249a426c64710d204b44268373115d2426038806f121243824a6c403216921a64a6807100d638344348dff88063e62434c06b00e225347cd806d1bfe191c4a6806b00e238340378f7f0176116c32b8f8b04be21a24a6c3fb129904de0c881369bff151c0b3494d8c8e01ac7098dff1c0a25347014e0580da01aca258166929b01ac0378e0500e201b47fe8e150b22253435485b70cee12c2a25c5471c070fdc7084dff80d6384c0368dff0c8e512c70183f7093638442a38934a89701ac036896183c2059a472c7990f2e46a491480090271191e29b885b28ae0314038806f00da01ac26484c3097a5164498893d12c212cc700944b0a621ab49e888e50c8e39d4120886e924319dc33884b08c8f515ca22892110b6031c037806b1a8a39e426484c3097a51641f98931127a258475684891c02164475f86470c6920ae040882aa8bb0b043a5545b8b0e4df2a2bd45710b613242618931025a230c1b9884ea8b3132426184bd127a24c4354944aa8af248405d807107f611547cc54559d8a06e47605453807247c2962c027002e4b12a1cc4031d3108fe2c39438826f01fc01c80950e061bfc37c921b0faa01dc11f81369fd3065c7f44efb9df6401c0c98f089df7065c0c78efaa8a3160c35f544f86b619f2a26c6870d89512619382c124392486223885b09922482a23c4690a5d4c062c886189c5f06fc7174e018d4a512a6f5c4fb0d7d37a66f48e031bca06447004de99bd237ac0c98e309bd3065c0c78de8a117009c00b858307a93fa604a9301023d257e4708e989277155c2b948d7927616f446b48e187f20ffc88e48d9804e005c2c183d690b7216c46c88dd8d420d5435b48d99fd22374038806b004e005c46c83f708060ff41ea8ea891b316ec2df88d9089a2384120895e9fd3242446e4fb7861e51324abc49b1f6d24de038806f00d639d4494d08b04c24302484c07100de01ac1fb84031ce9237649b8fe9288e0d5442d888f288a01c4037806b1195234e26184b91269232e73c83fb21c122d625e84c310ca512c431488f916a223c46c84bd0986235ca258928911f16f42dd888e916b163412088d9097a130c46b944b11a5223e00b8025046e031c05d8309116a097412f90a12892223c465836b1211232e120836b119522d605d80c7061201ac00b8025046e22d472f8e6928922374120895f05e6242246ec8cb05e6238245ac06b04b63a44a24888f044a23741208956911f223c12088b4a89b155c9fc869723f9512e038806d08ce12c246cc8d904822532a23c0c50d3e511a435c59104b621aaa24c0bb0b7a116a7f4cfe9289201c4036944b07f63fdaa25c0711fd2126c8aa9449289612f4434544b80de01c487180c704be4994885544980e201b40358e2d09363ada7f4c06d00e212cc47a836b114924dea24806d00e212cc037912b1fd2434c24d86b70d3a1a8446bc93711ae09044325449818a1adc74794478d3614caa22c0bb08a9510e27e8183035951061bb91ce90b7216c1b58852a87f13f435f543d84be097484c543b87ea4482a1cc017004a08daa1bc5bf046d3ff605d8ffca6df06ec9b754358d5a4d02a19c2b5047550c61898362a85f07f4a16c2c3048d50ae281848aa85316ac72354278d4e1b523d2d1e304a1104620886150f9a1e92a12c4cf02f1508e0df80ff027d50861da867ca83f02ec05c83a700ba00d2969c2bb04953eb60df80ff031e4b4a173c0690b2202142e7820105ce08ec12387ff0e9a0bbc3c4861485cf0b9c1378761246a1e2438582f50c290b9e17482e71f5a1852a0ec3cf00b6162aa0ccbd706d62cf2a0ac5e1281b0ed420c4fe39f863c940a88fe2a7b345ec9c9c7f30f854dee40d87d90ae54d3631193298d461b4a992c467262f1ab433e52d5891a124c967c46b07a94b363318322a57f0f1494fc5590ae549ce280854ea48f0f0c2b95245839e379a913c50b244e198432e922f8ba247e436252278a16500c862517f8d7a06bc0d68055014145de2ab8573084e444e3d887dea21f1ab425550d98ab2431e9ec85d0a18b142c26850c38ab21f5c3f685d0a11f180c2ad85d0a0930164052502f811a022c98b5029843215d2810c7db10091e0635187809e3f0a4c78f501f844615ea80cc4490c794056046808909fa13ca772d0151dd6107c77250158842108c7f84ffd8c96116a7f9c447078244827f1c4670a3e1a942574fdfa2de1b1a7a6c5f31e993f6e2f785f10be618d27b5c6010d8d3d867b58f6103223b3a7d3c4f91f4d3f660438019011600ac11b82ac9faf021c04582ab054e17f47a84fd58fba1dca7e9c6bd05553f3e04380890a0604b40d84fcd8d1a)))) (q (q (ReplayFast.packedGroup 6 0xfcc1fb806b10de3ab40378e79004a126c4368117018e516c42d884f0aa6152c435835511ea235c432863905e64634748486b80de01ac73c80c7004e005c7e1851f258a0f5c73485bf0b76463431a8e9110d63afa427c06b022e01b449e816703e63f0c42789310232230a42dc85f07ee21bc012849b022e131c42d8117018a02ec036806b0046005c0b381f30316390ca0d809f1bf521be012885f0936249ca22854703e60cc447a836f109121b60358025022e01b40b54867838e127409c485fa5ce23640128117017601c40368027002e217c433886d1fba100c884845507a60f542a38fc30b0e442c49b8e0e90db219c973802511b200ec70280fb10de21b4484923b0dee1c5c05d8027002e027c1e9818d26a925368c293d107a521be42f803b00e221bc484825f24761bdc39f823f129a384c2018f429c2707f40138017052608ac2b883d490df045c05d8027002e115422b83d307aa3f0c2df8587126e2194260886e9c0b036401d807100de01b47e5825f08063fd403b86fd0dd621b4773806d00e201bc7e582b50176009c00b845707aa18e42c382f905263ef2436d45f0176005c99f92ea90cf4b9c46c807128d202ec70280711ffa02ec8c4845490bf217c0638e1290bf045c063918d24b649940388027002e2424a3483b907a60f549e885870b7215f420b894d0bd20974436885f10ce102c20192faa8d3100c2009142a8970714a2e535588f6047a6fec2c3057643da49bcdfd00e224dc998c25d213949d607d9274a5cf0094493c1172895236601288d9124d4b7e0cb80d1012949a63568352924f01ac0388027002e249c23d848107a63aa2493c06b00e201b408b80c50046216c4938df724d238fc0c5819b02cd49a60358071022e216c4938df70176005c04f806b00e201b471380fb037e04e43908717124e37dc08b818d023e011c7328167017649a403580711a8249ba493c06b00e201b471380fb124e38fc0df92df28d1249e020806b00e201b471380fb00de39d406380c50046062c0c6811f0e2a1c6438f870326aa04e475280a903720d740498e551d020a1414591cd1d19216e038806d27a2249425985070a32216c49384c912612366012806b00e24b9c9988eb507fa236475454698082064c08f5465823e4b5638c872e91b3516c038806b1a82045c00b86bf11b2160c96a545b804e005c27f83d2a617065c9854fe9808203447f45331804a4b9c08b9331289701ac0368166a66301ac038806d1c4e151c24c8eb6a5cf01ac038806d1c4e12644a9c4bd0982216c4a952339ca639641f88e549c27194c8c64e0387e238aa6ffc32710211bb635484b4812f0a4c04b444f8dda113a6efc1fd0489371630385929b0f181c1bc8e0680c3035c03048d38cf6191e33a84b4826f04dc74c8401223904de1fd83f31d2d00966c38027002e009428084ff07a6008c00b813300e201ac09b8e0d08023e4a09bc3fb07e6382a012d4450049018607f8136804b361c0128507066201846ff8dc502be377c323807100da234c200840322863fd424484991249377e2838dc5066201ac46983fb07ee125c1f9892509123ab26e2c15f0aa1361e0128ddf1b0e01846ff8dc51c06141c198806b07ee125c2a5893502be48ca701c07100d6141c198806d1d6a389c29c84990a9624d26e2c507066201c403683fb1212100c7fa910909324cc26c3ce0307f6380c038806f1b0e100497390d69b0f02ec038806d1b8a361ca254dc59bbe01c4a2d8dc51c25516e701825f004a141c1988e0ea8b3036412f82b50faa1dac37a800300ed515e37a8076a663097c4324e0f89322192701c07100da01ac7018e991a760fcc74b908b1c1e5112701d445004a380c283815f0a994b9ea2f8e129c0701ac70152678176116c49a8639099224f41aa88d69c0734ac7094ddf9bbe21a46ffc0711c060fec6ff4e0380e201ac7018e0ca46714ec72c4ddf817601c4036806b1bbe01849338e991a760fcc32a8e972466116a933c061017601c4036806b0cae116c1fd8dcb08024474919d08b1c1f46240b6406180e201841fd84032251377e0128507017601c46ef945f02be51942a692671c1d3ff62008dd49c1f0fec6ee83ff1ba9377e35f86531ff9191e283833100e201b40358e551c1e389c24c8934804b00941fd864690d302ec993484d840208ea323c869109a00940388ddf0802100c8a18647225139ee15d92329cdf09749984ddf804a100442688691bbe150c73780711cf637549744e7ba8be4ba2737c0bb08ad37f616e825f126d377e05d80711bbe1004201914522aa5164a254025909a21a4038806b004a01846fe8eb507fa191c7544dfd80c201ac1fb83f30c8e3ab23d0c7a123cd191ea2c815f0aa50186038806b1d320fdc74e402590d22134a2b806d00d6151c0b6884d10d2515c32380bb08ae150c038806b00c20094a3294691bee0fcc6fa40258176115c038806f00d6009c00b802528be0f54a348df71bde195c325945b0b7237cc6fe886b1bd9018605d84570a8e01c4037806d00d60184013801700fe51ac73a8e1d1c960fcc32b864b093603447398e6f1cf60f5415c84410b7e4b9c90e546b8176115ca35945f2116461aa36c29323e551ae2a3807100d6195c325946d28d63aa42c88eb0a8d701c403583f328d63a32a36c54700e201ac32b864b28da) (q (ReplayFast.packedGroup 6 0x540e3f68800aa031a4c1bc86c6a9ff07ac06554f3870e53caa7ec0f3035d53ee3e288330d8953e654f8658a9ef1aa425554f58d3e12aaa79c6a70db553c63dc87dea9df4e4c26b54ed8d4616daa65cb6f29962ddaa75c9a706de2d3aa74d4cd292b525441754e783a6042c0c554e586f22ceaa71c135096553861b994df86d6273aa6ec9ad06de2d52a60d4c12939282e1b98a0aa9b70dcc50454cba9962df2a6cc5d50d0e50b2a4cd4bd2931535e1bb817106c553560b883770ff2534e1868362a9a31fbca67c8030c79533634786070d89532e5bc922716e153262ac880aa98f08949fc54c5a7f218fc12d8594a98703d4184547d86de2d22420d47d108152fe1b994bea9830dcc1b589cca97f0dac4e154bd86e60dac4e854bb8c0a182c5da54b988c24312a5bc4c309722e02a5ac035063652ce239867c8baf15642eb8572a9630dcc4e354af86e626c2a56d16f258d52ae28587a0a9530dbc4d154a7803e08daa52c7bd27154b4e969816ca947016c15745d7a7ae175aa50d19f0b6d527e278866d0d7d52764d5836f16a5526e2ea86050fe620c43635499935e0dbc5ab5497845e162aa4ac81d23cd524e3038e06a923072c065548ba916523e1b9948d86d62712a45c9a306de2d2a90ec065243952263439178a90f0b1c1845485969a0dbc4d25483a9020dcc1b589bea90326741b78b44908326a41b78b509077210441d547f8d361b5a420c37306d62102a3ec36b06e6272aa3dc2d30c65225626284b7171520ee41d836f1129104621e841085cf0acc17352a580be4a92984c0d12611469e06991a6926b035c49a48d981a223626e2c68f1b8945de1e19176a8f3035c0f352f585664bd2a3bc67906c551d607881f89f97021c7e548698bee21a204bc043012d489e3029226a84b070ca1253258d064c929f9c1f327e54bde06a92f6a64f03d499341a783a2069a487c2cb121d497e07f925ea8e703d4930537180824dc2a38c2bd04d90bee06e82fa904710e441153bd89fa51c2702c4fb1c094bee10792fa846b017c11a493183ae24c2991c1d7111d4b7e02092dea4b70b3492d4e1f81b2387a963c37923ad47160ee92c68e5713f4395488b83a24c8a40bc065102d202606788088fef17d49de43318b3e0cc2274c1d709d110ae2f191c4852f0a5c21587f70be617dc44553b1883610641d993b0a8b7156c2eb47f7852e10aca2d87f7288951c60c184f2a8d71af4a34c18310ab13c433d83668fef2154042807f0bfa17ec3fb895aa8b70dc4a2d545f85a6032aa2dc9650bf62222215c297085617dca22c36b06e221f2215c42b06d62432a19c67506c110ae1b58371085617f443e542d8fe222ee40e86b288570dac42a808500fe020c45d842b0bad38160c18e04917715644824861840a094242ac8550bfa218242ac8551235222e1b8888a90c30dc4440485586e222042fb891d272a15643f887db10c2202e1128574852f22ec45f829710aa021403f85fd0bee202a9bdc6730d6d215643b82e910a922ee042807f0be617e4405c8bb113622cc3fbd3950ec71fd43d884d9878610b214bc07f0106136445f85fb0be617e443b88bb11664e543fb8763052e088c42a45df8f62202a26cc85509b2177c45d5091878615ea26cd0910fee1d8c9bd84d9116d506e302863ea6f742443f788030c0618fa26cd0910fe21f6c26c88770bfa22cc44d909f8ab2491a26cc4d9118a215403f8083052e088c84f509189b24dec46244d98102021444b90911176506c3f887f50fde20743e288030d66479c31f865d0d0a1a2c4648601114e1b4c292850709b222aaa0dd395116617f41b68876a6f702148479395116e427e2dd88b2a12321542efc085010617cc2fb85f5060621dc4598233044642442ef909ea6df088c9fc535f8592095a9aac223267f09949fc93318fb21d3a985c02f003608da97dc33504a94bae1028254a5cf1d0c03b52d3a62605ba051c0e901454a9e14392a6a58b080496952af8d4a11bc29284aaa4cf14949f6523b80b604ca912c3c90e0d46e627f848ca35703d40788550a2c703b4184508b86ce0a648dc4937807224da7fec49f0a693f762bd90210c7d3f2e03580e3255d38b6903813c9c2707f416082449c1f038c9af42358532161c10382349c0b11a42784e0181aa10dc8b1498d8cfa49b44bec5690069254e2d191a0927b179420c4937819e4892494c92904be4cc249ac1bf2416484a498c4eb0a61249e4938931130a08944c649318442088c4d2492792e225f4113897292131404a33486d83b20e42434c27d0551217e30386c7105e1df43f3832b0cc61652198c6710cd619dc8f1823f8592094a063c6890aae4dec35940258b2250b200bc02510be21b406383fb00da01ac08b806f1c3a0fdc1f98e2b1c4a422c4348e21002e24241988e2d092e08fc70d825b10c92426036806b1a5a461a00bc01724ce125c4a948f587e23af246cc0412615235e0fe94329187133429748b58366062a447c4eb031521be0dc80dd0ed521ae118858a90c71c9c3c3936e90b709b43af8e7690a746ac1f2483790c620dc08c8852909f11e433e40c790be0fec42f8025022e01bc03583f707e6126c4378e791d5a031c00b89350992213a00bc0c500e201b4013801709660f4c9e88e010a61213e42f83f710da24d449e83550d6a223c45a40c790be) (ReplayFast.packedGroup 6 0x19ccade47ad86261eb40828366ab8b0d9c1b182d105050a36146841aab870dc456d55c1844e286aadfc313264956f612785b699c3143c67055bb8cf20d82adcc223148156de1e18766ab6b01741ea55b184f20ab2a99c6a90cf938161108a8c851b56c41468e05131256c41468e052a6556ce189838306c156c614686830bf637aaad7c7f10fce1652ad6c4fb08d256ae02f805b0921535e28587c1105e4ed48efd4d723bd21ae2fc886aab53182cab191f91c0d569e33f83130d4219f2a16c687285a558aad2c31306d11d9e3b3929eab47558c8fc955eab43117c66f559f931254caacec227044a284aab5c3b3095554cea99956a93130dac1b98988ab37068c1565599969e0db455a559784a216daab8d571156d2c3e5878371172956561b58c14aaab0dacaaa55939326273e1b689ce96370db458d55918a02152aac5c72f0e320472abec05f07ad4ffe1bb93fea8d751ac5a5555f8c161a3c362555b86d63082aaac37115c1550e1b5953986e22b52a95c36d157551ae1b68ab0a89f2d2490cc36d155d431e4ed8a0786d60dc457149db957a0db45ab499d86d6316a4cdc36b18b926460c688408f5b0c4c1b395250315175e34f867c851b0a3420d44e1861a0d9a14ac18b2a560d92146c29509c2562c14689910bf6556a14ac4e10bf6562c1468aab06ea2672146c4e10bf217ec35e86b9080e0a349a690c72b160a542eb837313fe276c5049539140d175e3d689a8852b138414686bd0d72431c4c8829506e217ec2eb836b15c1175e9a685fb0bae0dac567953915b5175e2fc85fb06d62b6214ac6bd0d72431c9a685f90bf6101c2eb829506da2d5214ad21913360db414a8999271a09aca35499b9336557ca35881b04d655f290cc36d1699175e2eb8abaa18f1a6ca3f86d3083250541d9944f09e1264627083730bf654ca146c4e10bf6562c14689910bf65552146c28d06e20a34270958b218e13842fd94dca18f0dcc1464291844a289a146c4e12b1617e420390c7243256441e48295271a0a441469542852b0f2414a559186ea266aac7c36d1685431e86384e0ab1b1434362558b8d7a4ec290cc3751349431e2fc85fb080e2acc55483c9218e16f42638abaa18f17ec2fc8ab30ab248648635589830e0e2c27886730dad561e3f18818ab0b155cac1c68922f1560618786970dd155fe12083e3218155f63f7938caaf711bc887557989da19f2abbc37116a955d61b589a4aae70dc456c557186da2d42ab7c2d306c1554eaa98b56a433486455e556d8d361b4a4c4c371131155ae4c2836d13311eb65b28ab717562ecc1e480910aae1eb42165569a2264a7aaafcb631fe71a2435945d795662aa4a9c8ab489c31384a348ff30bae557caad899caacf015c05245d79fe61384a34955f0bae0dc4a6ec36b1311175e4c285d710d610622ebc4071352266c4d283c90ab2175c2b9829129b951a627e9468aaab0dccaaa542187665082aafc3732abd559625d84c519c121ae019801f10d5558e2ad860b0ba155862de8ab4aabf3fcca9947ad8f5a55763ed8572aa670dbca99555b86e2262aaacc36b2aaf0dc456842958fe21fd43ed87b1244a0a54216499193520dc44c8555586ea2adaaa8c37115b9552e1b783732a670dd455355278f6210b2435c3b5074e21aaa1bc3d30b154e7602b809e9fe70234a4f84e11fe64b84272836706324e7420c8027003e2a7ca1b82a8a73b02f420c801f013e50dc1564ff39fe6527ca414ff389c2527caab95272a520e2c9ce95331fe6273c26289c49fe71384a4f95572a4e54a41c5939d2a6654dc04683570832009c1d38a9f01960aac074836b13463fcc4cd539d811a13e420c802701962a7c228939d055554ce1b783732a662d52a93d54b293e1384aaa8edf2a4e55444e789c52a7e19a425d84ab13815546aa8953f0cd20dac4d684bb0956267aa19d10f2865549ea4f84e12aae555476f836f2a4e13e4a9f88550cde061c1b0839106e62d5425d910f168d549e1b7954b2a9950cea9384ab072250caaabc0bf05fa1064155801f013d555633d84ed06cd554e3058b4eaaa32714aa7c36b134555361b98b4aaa97527c26294e0aa9303a404f55478d16310aaa1d22529bb444c21644e189c2527c2df94dd2905537e5bd837313d1537627086812a7e527ca6e83732a86537aaa2c36b1391550e262948eaa83266c1b78b42aa7f13e435f54dda93e131ca6e553d888e45daa9dc3c9168554e61e480c6aa6f0e1ca98c6a70dad1386a4f948309c209aca4f840710820dac1b989c7137a4e343f887db244a52de112897489c33b7ca4f94832a624b8427c84e129ea52daa98d49f29063b7ca6e953109f21afc3368669095654d41b784bb168d54d625d899e8baf266c4d283c90bad54c6a4f94dd290654c4a99c4c5169554c6a6e836f098a268aa97c31328255396a728bbeaa5b19ec1b1549f89fa060ca4f552b83164c82a94d4330dad549ea9381d503b2191c1b3552786c20d9433a81d309695496189838506c1548e1b3952186c207540c5551f8d4a19f2a8ec69d0b6d546e28784d0a9c35384a6e5297811a122c24683a7252d33762868cdcaa331fc43ed929eaa2f0dac617551586d6311aa89c36b189954460b881ae98cb0dac632550f861e0c8aa86c4710069542e1b58c28aa130dac612550786d6313aa82c36b1895))) (q (ReplayFast.packedGroup 6 0xfe47f656cd830613d2383c70722e95b2e05f80bd07215b260f68552ad8f0e941f756c58ab21742b61c40b191d5b061658390ad7f0dac59d5405a80a472ab4cc68d0ecd5a4eb4c9692ad7b147c9f956bb98660dac5be56b98c0a09aca8c54cf8fb2533ab5bc3c316b15ad6348869317e90e8e348850f08c60e8c36256b3871605ec1b156b18712189436a56af83e6154a9d2c501274a1b4a65dc46108c632eaaffc3892bfe0d82b56c50309195aae9c99174ad5312fc65a56a786d6284ab52c437057e02dab51c5d127261352b50c6a90cfa25f62b3897cad3f060c1b1569d8a1e477aaf8c3b92be15a6e2608b8082a3490c2648150ad2f0dac1b88a12acef0dac55f564f86d62b4ab1ec46123bf206c40c87bf22de477c2695507aa0e2e62b09c08f0859577e18786930ff1570623885672a6556e62858f23241a475a8fcc6052c8247e42e9557786d62cdaaaac36d2d2d05460a8955506da0544abb5555aaaa2aea3c6c78d0dfd55c61b88b44aa3354648e5485b8566216aab0c26b0c02174a383d6730e0d55663f0875522c14b0e96187d69fbf3f7c4005539816e1f2c28854d38d22118c28783a30d9132262878c88a8d714bca3f5243abbe51aa8bbc69b0362593c0d7415182a2577c0a8946a88cb0894ae0431188ca0c44407475ba4723ea2148c29106e256e2148c29115791b2e8e591f90d9505468bb875b02a2490ca694c87878a321a921d2432ced534e8bb875b02a258f4a6984c32ab1534eb3a850b2c262d4420595a30b7a5662921d2430a160dac1b695712c26102cad19560956f05c4a69415182a259fa3add17702a254e4b4d836d156e0dac3ad569ba2ee0544b3d9538aaa3140c99b5539ac7a54e4aa8969b06e21d6aaa8cacf2bee2b7255bd551156d5a6e1b88b50ad330dacb095693ad262d4ab4bc3711691490e1b69242ac7b281c5ab55e798ce4ec61b58bb0a4571a443498b30a39715642e94f018c1648aa741d4bb0e57180c5dc4151a2ee19fc0c184fd27621a7c780872b08de149c27a8e831dbe1064189801f239658f405f80a1035e054425853b18306579c9d84e839d0657129d8c4fd03064ec427955e7abce14cab4ac36b18c55a4e1b88adead234cc4134568fa0421912b46c2d3239d5a2e2ad86970c065a261208594ad0f4e2cb42d3930ba15a0e0198478ac3b120ca78929ea2ef45dcb0e91d2a2ef59f4261961d22ee5a0c1b5944f2c6612f4b0b5683ad065a127c2c50303063e12b41c37115aa58ccb415685969258cc25e8b46a2ef45dcb3b8447078655a62059569084d45de8bb9559aab20dc48ea9683897a2b4aab9c40b084d45de33f8b451686140c223840b0d7e45dc2ff85bd169d474e8e9957316995a061b58aaeaa7354e45a4567faa86513ab3ed5512ae159ee1b5944eacf3555c5a251d386da474ab3bc36b2b1d59d65678371168559ce3de87d6ace34d041f7565396160db462356258892109a9e9d3d30f85588e0199622ac3b5874b29946b09865892b37c6010a0e55b2b36c6a30da951063009440acd70bb41748a4eacd311c4a8f440d881a1912b33c2ed05d2294ab32cb1106da3132b2dc63f1006596c400566385d218fab30c4710cf9597e302858eacbb101c9c5565b8fde45bca0354cb96b22dbc5bb840b2995594eaef961d2ca5286e1798a1aacb358f4b2bc05903615956205917509aa198428385d10c0255b2b29c4c32ab159463029500ac9f057c35b564d8816423a9f3c36727ce0d8ab25c2ed0c7d592635086b6ac8f1f8c4005645ac862b5c1798a1cac870bb41748a54ac83181434986c4a3970e448e549dbabbe1314aac475b93b657dcac746e383fe1b8c3ad826cac03081cb0044e184d61382b1fd399084d58f60d681b101ca0282934c14924d158ee2309174ac73112caf95637803a00cc1e95635829232caa08c6810aba5042791c4611e4558ce292872a8c2f185c359552baaaa54aab18d5592c4958be174858eac5b0c641b0485f8d26217ab15c4c3180558a62648c26ac4f1a245dc562595560db45a2561fac3e2e942618b7aac3f13242638b7097cf131c5f355e78182579a010c0890042583a659ccb309861324b0f5623805e11e4afc5621ac120d82659ccb3098e5882659ccb309823322b10c4b919cd587e25e8cbaac3b140ca2895f4ac372cb4b0cc36d1549563eac78aa8ac2f2ab41b68b46abcb102caf2561594560db4507561395720db45a95611839e06b2a28c68128a1583e1b1836501165822b06c08901160d92b05c4672a3d582618c831b00694d160449344ac0f07c40d980e302cd58162b18216ac071a343458bcaac030b1c14155ff85a61b528ffc11f23fe079aafec3a7083157ee302944c96530dc459455f98d020c642b1867cabef102c91355f58a06573aa03c55b0c16501c70355f38c0a18f2af8c45d091522ee45d8804abdf143ca26458f8b1e479aaf6c6070c7957ae28195e98bf24f2aaf3c0c903ba472aaf2c4630a1e500c26855e38a1e1b12af0d1a30461577e1b8836b15ad5776231951aabb705c4aecc313070e0d8aaebc26b2bab0c4c1c38360931b00d418c898caba70f8c6e254f588ce53d2ae8d14b22aa0fd475e555186d65542ae7c12d092533762858cdcab9b089c1128a1caa5754ac5aa55cb8d5615a433e55c9844e089451255c78a1e142c67355bd8cee) (q (ReplayFast.packedGroup 6 0x7243f787e90de2164c034885a8407080c3c2826ca3eb038421a91f4a9a353442e847b58fb21ed42bd832109051bbe34986ef23ad5e8613f827502a121460458087054e2142bcfc5ab23055e7697d83ef2ce200cc1a08254af37071c24c9730af3303bc03581dd01955e5e0758552af2b022c16780ca82eb03f40db81748147028c04f801f00ae21a420c52db838e4b6abc9c5e528f55e46074809f003e105abc7c55f0bd55e3630f85eaaf1715949cd552d830654b2121c2430b295e2620385e8af0f519c0a857858a1658f2bc1c21927f156562378525096922ee45d863ea37f5404aca91beaf0339c42c88e98aeff4fdc2cb577d8626242abbdc61f0fed53162ab882d105e20c43ec87e70de25312bbcd39b04fa56ea42dc6070d12423c2ad85d32bda163c21d85950402216a9cdc5f72735216e070885aaeef16ccb83572f8a0e5cbab99c5f32e655b3627e96cca743140c9d04fcb83ba3f2a04bc0d3012d069e07281a6a6e303449b853ed89f24fb20c0c4fd03014f9627d93e49fc713fc7f15205858a4812a24c0672891018603280609f7f02147df46e780ca1b9a9b4c1bb26d1239603288e4aeeb06e4b9857738e921bec03b8005048d5dc60408e2eaedf01448ec576dadb60542bb5c69b0da60b64a3f57698fb215eabb3c6a30c5a1b52206c40d0d655afeb5f8bd4aecb01741e9576384ea0d92bb0c6d505a657fc1b28111031521fe166887eaebf142c8eb575d817e18cabadc0c90c655d660a69757a34212c2b88d70b2e215d56339867502290086044808b0182030c9908020ae2f582401a812502fe11ccb8b570581c6028237bc72d0ded589e230848297cf2f9cb134cfdab8e5c1467e575382b212caba8c36b16f5424e2b19092ae9f00d40bf960eae9b0dac59757278cee5c9ab30c6ad2cc105060928140ae97073c9f357498c4217aab68c4c72da14fb628c93ecae8f463c0b357458bf233e2b99c61d0bd552ce35494b2a1d702240458366a12717e4b994f1fa1d63c7c8495737811a5cdaba1c1dd06c52fe605c80c3060106060c08bf8a62f11bc98b5741a54213cab9fc2c7059a17aab0cc36b2c315cf605e8454ae770b94134520981924822b81c64d0fed4bde02292f6ad8702fcb815383805e4e0a66fccdf2d8633c2b9cc7bd27695cde1d38034ae6b10742b083a70b155cce00e8033286d5cc607d8138ae5f10ec2d8572d8b9e09bab95c3b3082d5ca6af5972897cf13245f357298bf21a04b6d96eeaab7556c5b5572786265c96b8886ad0cfa11c468a5723817a14d2b90c2d504a55c7e16c8636ae3b0d4c1ab571b893a38bab8cce91220a0fd4884571782860452b8ac4fd08ee060420c84f4ab4332ecad08cc282fb05f427857138d565c2c33e44118b9e1042b5ac0fb03721daaa1ed6b51cc250f484357118d5a52cab53d6a7141d5c2e18a970aae1f016495d4b199632130c57f570d83b605b2b7ec0bf0c6d5ad6b7e96b4ae170c5c01a570986d62e32b83c2d704a5516603394589337266c5d357058a1a337ab81c4550cb15c065ea860b17a5554eaa98b50adff111c60956fd84c2096c73856fb8c9a0aa2b7cc6ad08e60c5c33e56f7898612f45b656f38a0645ac01a812909195bc61b58a5eaddf5b7cb75c36b2c3d05160a28166a3c31ab48f056e786d62daab6fd6291862130c62d5629898e58a2b5ad0bd287a3a22b15cc4f0a16316a0efc14503bd589eb158becab2b1df4417556b820e042433e55178d0e5ad2a7fc1d10a6550ce0f894fe9a2b005c01a4d13848246fa67dca930482345267cc6812db52fe623b84f095232d242878b4694bb1acc8f3962690ab0dac52e40278abe17dc13e85eb004e060c27e885506ca0b6436881dd2641009e2af85f704fa17ac2f7808d0d0246d420b802707665bbcb788a910b7e187c32686210d7e0aac281809b03460d9c1b2867525a221b425a8cb295235bc4340855f0bee09f42f585ef082e0ecc1d396ef0b16009c01991b5011a50cc31586272dbe5bac128809b05560b7472080f10d7e140c5fc8675061a08641d384070c022a4467c844d0c86200c402876f0f7e1d44b73916706ca06ac36881172ad60c8c5c28b3122c228c267cccc70986545a663c4c316f132fe1b58c1c9923111c5b34a91861a324454895950892190c401876f0f7e0c8cb73811703552a466008a911a26326466383c10482436c1fb90d6992328d45cf8b71166a2d7cb7b8ba297f30e9c5fc96f3098654225fcccf919f62fe465f8a8519225bde12083c10892436ab79cb8f2dcb130c5b75433ade2157c2fb827d0bd617bc20b83b3004e46d404696f32dca16eca1956f586f256e2b72c63525ae02fcb728364a867140cb7a82ab059a0c2405e853128655bd6281809b03460d9c1b2867525a212ac65956f38d020f6ab78c6812db952565aa8bc105e628faa26d49528995bbe013827d0bee0c4caea952528260d841c192d70cce1934b76c09b05555bae1b096e98d9e19f2b73c17106b61354283952898a3304c1b58b5c973731441b58b9aa86750cc65956df8c56032c1c596deadcb05ec0d180cb059a0aaab71c681287d5b8635885c8adbf05ec1b256dd8bee5b6e28086beadb318148e156d789822e22a02d40527d55b5691c86c4ad035a0456a56d3898e13045794cb7898e130465b56d18982308ab67cff11c4a) (ReplayFast.packedGroup 6 0xddc1a9979506c1228e334866d095e141c340866f0d06131c4518b7316fa032c34387a10ece0ddc5bb827f06c160f68ef91e6afdb011c0f98b4722270dbc4cf4d99808e05640f9868314d61204a414a6bab9a372244ac8951701047e51a8b9d04462ac2023d11314d6045c0238167023e19fc0a484c71715047e08b804702ce05bc35d811f0a9a076cbf68d98a227045c023816f0cfe444c1ab583587f63752ae6c6810d060f426d4c3f91b513816ae68e051625444e08b804702ce052488994ef86d653ba889c117008e059c0a48a6b0cfe444c262836b1881444e08b804702ce052453584810642444a8d7d1af14f5444e35d81b3011e60d4340867f2226131c67651138d76154c2228d4f06d630426a7c42f222615ea535ca6b023f045c023816702de19fc08f867f0d0632ca535c117008e059c35d86810a9a353c535983d233e4d44019801f046e34cc2008da6b07b045c023816f02ce366635d85530d0219ac334867f0b96171c32585b7067e0d5a6a7c117008e059c0b7867f023f05241ab4047808e120408f8d4e9aa3486c08c873b13ed047e24081170d761a0433f86b925ba61142e581b31aa2154c8f486571b4e047c6ac4d518cfe1a0cb0f81190986131c4fd4d4f8d761a04334867f0d0619b46cd8d9f02b647a40298553257260f2023c6810cd219fc336984714d6011c6cd815b09624b742e585c70b5636546a793590cae367c1fe8da09a9f354410c86830d723664157829304b6285a535c6810d0629ac65a822516d9011e6a7984714de14fc10c81170d761a0433f86b925ba172c0d9804702b63734c248d56823f065c08f4047822e1aec96e81b30d0219fc2e58a6f0a7e086435c80471a9a3624c24c1970cae047e1578926808f29bc023867f0d0603ecbba87210e2e047c0f196deb08f611cc228da502b635e407d97750e421c5c96e8d530082065c08f58458d026112c23c6811b2661161198051046e081cc20c6b923224b741554d4f8d7614dc2a98d4f30824ac46c9584181de488c96e918f1b4a354c01b815b01a2065c8ff8d789a9f1aec2a991e901de1534340867f3082353cc21c6570b95353e10c81170d761a0434186b925ba463c0d982af0036249c6a7819703ae35640c582152d6e14641128cb4b08308648f486810cfe1a0c35c8d9f0b964b7432b8d511b320abc10a96b70526089457c4a6f8d021a0c6628a6f044a2dc2c1fc601273547f68fe8572b07b12c4659583b8802100c6ec52e7856a091a6e8c70125bd280e2c6982f0b4616ac02c805f1ba236bc6ab8da5285e033c97349e58d0219fc4f28a02b073155cac05731838a5cc2c1bcb81306b0dac61b4849b05a2122c19c6bb03de14842a657498cd61ae4ba456b78d021a0cb5b8b72914b1144452583180a64ae2c17c6810d064ae24f2c6810d06279426289f4b05b19a4336806d00e212c2c15c3d11a7d5a8e0748552924b155c3449292914b07dc2a948498d0624944248119114953be3418c23168e04644e0517bad46102c8bd866129dd5a8e20596a28eb71d6c9f558298bee609e2b285eaad131a5cb4446178ab6180c30b58258aca189c2f5582381360aba9a1c6832685608616a87a4b03719f42db91e33035607e13c8366b03b39a41fd90b4a5c70074971581b85aa0d14128581980aa0292c0bc2d506721e92c0ac5fd055d604e2248644ae235c4401a58118c4e55b2b47d68f0af5603e352852b0dad5d0e0eb9742b01b11bcb954fb5837e06dc0e18fb4b013018cc04580b81b203740708e58b01301940348e269c3306fc0db8e18b00f036c06b9066b00b018c06c82b3016d600e102937cb003119c3568149096137ae3418deaafff55b498d91cea3ff03ec0dc91fea61306dc98457fd89f214040c55705809a5c12bfdc05725755fe60aa93c2a58711842ac83c90ae6102c96157f79f8613fcbfac05d09155cce2318f9eaaf318142e95279aaf20d9a802c5f704fa0d941b0867902224c8c2f750038aca5cca77bd00520063bda39fc7450e8e1cfc3b49278afe7140c24857f18c0e1a3c8e157ef8c3a4daa802c1971ded3c1e2a580f30a99353e7838d8b032e353a783c193031e354277ccef90326063c7834ef99df2065c8024f659eca3b52bf6c4a5029e00c48cf57eb9ec606447b64f659ede06447b257e99da63c161f98ed49def3c140c78ef6a007064c80157e7952e28fc1138a24afcb08841118baeafc75f8c59b822115915f8e112822315495f8602895e0af9300f4be457df85b218cabeec3fb21395f6e01683d4afb303fc09c57d7a3464df29a3c4ff268d5f561069286afa7144407c97d1899a062abe7c6b10b955f362cf867caf970c9c09e57c984c201dabe3c0f508ad5f1605e8456af87043c0a757bf80365efabe0c08301023bcabdfc03107a95ef68f48552af7717dc9f452f183b614c24fbc0df25e126de985814e92f726dc4bd824113ed5ee610682cf04a15ede07682c906115ed61d683ee80270034009823aaf67181ca4997b185e6201a198c33114e2162abc7c5f52f1d5ebe16b8256a4cf13ec933540d8cee503427a4ee39dc61b22bd6c4fd25c15eae35286d30a4a105abd4c67b0cea12babd3c44907865e9631e90210ae55e8e3f48830a3eb1054277437b83920dec8fa485ba92648e49fc47858c0a1a1c2ad91e722e25134b17881b1042))))) (q (q (q (ReplayFast.packedGroup 6 0x784026815300da056c0a282fd06a101b603686bb0a9a076c687435183c21aec16e828530d236943d982990366355c6dc80d1032e4dc4020929b13ca1c0c3a391f72d223ea2026c04d03c2051435d867f0d060d446968d2900fe034432b85531a8a19346a482c3086e48743a1c49519650d46026835102c2195c3a14817803e46823a1c28503c21aec0d9867f0d06154c3a1853f102e35346ae81971146278c25d89fa902f078435d855300ce0a140dc88171a9619349ac91911aea35bc01b82c3084a380240bc2ff050a61a49ba92231aa51d0e6ad8d7326ea36221a8c1450cd219bc17f828506a261ac6ab8d8126ea35ac0cdc04f231d0136150829b028a066c0268d3288234b74c35419b83360a6c32688370cae051402681e10d7634b469b8d450106037c21b8865243901360269840833719340a292dd1a9105161eb867f08221d0c14d8f5306ae0c940a283390676066c06b86570c9a205c737883785760b0c6df481781ae018c6d68d7b102e36d46db8083037246a4b5248178d0635ec40b92131aca36340cf880883373d4c33f8357028a0ce40cd83250e860a6c2088d971b2a0aec73780db1b4105160cd867f1ea60d5c19287430536104403983d70d06051441b8167101206340cf88491b1e35f46cb89350a7e195c6de48498e8601cc33f8f530336104414d8357028a20dc0b3868307ae20240cf8325050a07fc4248d9d1aee280c6c548498e8601cc33f8f530336104414d8357028a20dc0b3868307ae20240cf818d064a21246c18d91126a14fc32b8dd2940761bc9094849940606ec3a180730cfe3d4c0cd81670d060f5c404818d06ae0c9420886bb109251e439d921b027a195c432c55314dd21260dd841103fe19fc7a98357064a0a1429b8a6f30de04f241bc32502aa0cfc6b08d671ada359406b82bd1cdd05160cd867f1ea60d5c039811702ce05140368d0e833719fc7a983570e860a6c043841105fe057c0ac819b03de07cc432866f0d060d8419c8d7f00e220dc424825d1af6126c6d948658cde35741b083391afe3594038982d04ba35c424d886483373d4c33f815902be0d5c192874305361044142927d1ace357453781ff28ea06340cd925f1abd51d6a3a81b5039e04f46b6986f8e4248d4a38527db0d210427a9c7430cae37341ff83f91b9260bc6e54de388861f526eeca5706d628da3a1c4110d0219fc34186570c9a171c2c684031ab6378c3a18db50b5637566ee83f507a237623a1c0cf04ba498c3a1942e9b530ffc6ea480980aa04ca208c6810cfe17ec32b84110c9a171c40482a11b4e36acc178da890131a0434188091bab0f446d348098cd60a1414c95cd0bd637646dd8ddb07f20afc6ea88090b563b7c37f8db11bae1d5c100972c9bc3017409944118cae104415083ff1b55104632b841107fe356a208c6810cfe18e41ff83f50b8e19346d58de31bba163414c8dbd20060afc76f8de1073e108c2084d0f8d020bfc2fd8a9f24fa021c7a943d78062006c340868307ae61bc6874da18cae3682501c2dd0806280ac37c657307561b66d28d6b30d329bc4514d0f80360bfc8c7986c94df19fc3418d0f14de366625b84bf16f529be687867f30d229ba687c6810cfe366453784bb1a1e08945494d998d0219fc34184b7097e3662c36d86d0cae3512c36c01b00621a0434183d707fa34fac35c67f06ae34eac34c4bb1749619e7438a71055961969b9813cb05f0164c1748099ab2375476f88090842375a704c2bf1c11618e1b381d506c161860f78550b0bf03a422a57418cf2178c1b35685843221a27ffc5311ffe032aa99ca2b2b3a295a946c01d25194c7623395329fb317ec7ec4879818602e4043808b06120aaa41cc87906e620e243cc879107d24be046808b25f924ae045892f200624aa43cc37510f120e61b88838a633021c045931ca05f102cb4284d09fff030404680892e813f5e7eb823091ff0dac47f4fab8bee40ba7b4d3190bd93d767d58f5c9e073c0c7ff81931ed13d969be81aa9df73bec7b2585d810e022c6f8cdf130ba37b41438df2b0bb0a2c1478e5eb0b714cc27c84f4ab4b022c04483872b494c7e0458089263d3f6e061808d01163f6a73ec19103cd37c66f88e5d052639f2c2cc46f09ed58be302962eb0af17ec970585585360b2c1b381d50195614ec2882792c41614601a81892c1d613e018827d06364c0c1b38189082d6136045808d2605525e2fe83cf292d612e13e886930930ab4073809ea7b71a049ed584786be19f2965c525259560f635d8552afdb0f2494f579585b217aab8ecb7b07922da244ac67f0d0622545b656b79d0e0d826bfc6690cde19fc487927b2e39228e33f88a30d065bba09dc0fb0275280e6c486571afd011e023815902ae34ec01d8d3b0d0219fc34183fb080610042e385cb1b9637346e48a030cae4ae4bcf805f287953be340867f0b95228e02388a302b2055c69d8a6b880229aa451c04703e6228c34194829b3333441128a7491473664334866d095e1464283851f1146011c0f9847f023253ba4c1ca05044a260aa77c66f0cfe0daca709499307a270a6ccc8a3008e07cca7748a3808e07dc08b867f1b32228c1ab816b231e014c6e484812d6d228e6cc804703e621240fb81ef0cd219b4bf684af0a3e19fca7086690cda12bc283866f0d06228c2408b7d0f42) (ReplayFast.packedGroup 6 0x94400e80bd231e003232fc65f0b4a16ac76e8ed510a7110405e93571da60c9469b8ec501920fc476c88531da245f406e8d55a4ca3b3232fc0bd0192502a008c4411db900360da80c91bca003472382531d0e095c7638f531d960c941308d651dba020c15f8ecd1d823b3c19c92650cbe3b647628d8d01b6072c19686e6801b379403181b5017a03242c685a50b5616a476e8ed50882003476081d903a6076c0e68ed11d863b6c76282c50d86020406b83f50e161c4476992350f9a186431c801104a25ee40fd8ecb28e20a1417483051d99004606280c11a96093c6b2834902963584763400d8b4a3b742d58ed5088237946aa800d1db607740e880109aab379405e80c904a2081476382611d9a3b3c18485bd06ad004632f8ec4801b3b5424e8edd0b1a06d4192813d0e521e741f28075001a004437382c5057e355476851af81924a1a7a9cec704c246bc7664dcfa40a3b32412c3252f723b2c15f8083019209441028ec7003a095c05e918f1bca20942208dce8cbf3794064865f064a095c2d589f68cbf379406b8ed10192352c7a98ec704c23b3476791af1dba0b148be8ed50b56094c743979d1d96125432f80831db6110c90e51af817a032432685a5252a18c47439314a2fb06d416284411ec2127476d81d71d860cb404086e69ec3239490e80831eb7003476583e50b1a3a1a7a9cde501920814a148ed507ea483c7694ef7af923b1a73bd7b901063b2a386c0ff010206d4064870c9c030c94128423b8476374e3ea800528ad373e2d58ed49b7f07640a74d559aaa3b2a6dec2b71d9a03d493d4db781e24a3a6d9c2d70c61214e16a80ef1a6e3b140dc8d7b23d2463cbcc8ed3003a3b6c1ce8253093a1634429813c9b5b4d048d04da185b2254c01680ca8c2b163430a8ed9059e3b2c04182c91d9a0b5c76e8065056202fc73b87d50f9a1cdc6d086190c72115a6d0c0c90d821b0c76d85330a6e151c762839503d118561678ecb01060b2476682d71dba019415880c901c210dc31d87130e161e2439686150c32173c36086c31dae3b6c29a84cd09d63b0c19681789b3b071403283271b3a48a491f8747001e092a6cec00900164bba6cdc2b105920b2c7648ed104020c9c12592072845365e76e80bf086e1104221843d1db23b5476d8ed707ce3b7c2b290030732146422d4d95880637926c8cde501ea363e1fc8ed89b1b352c2188433086a3b5c76a8edb0cbe5ed26c5c1dd0da217943ccd85b0a691d1624a82c301de1e6476a87451b16163444ac9e322f91d1603587450e9248d48d4813d02720c9c1968ed10112488c0ea8de71d8e032c76582cb112a3b326c5d42f0f37488c7634799892a03bc161859108821e6449a83e51da60e6c02983d31f8611523ccc7990f3646a48fd8139001e091a6c4c4951d8206e48f48ed301de463c9118d831d8e3b5412d89351d9a1e6499d91a92f963b426c1c0511d8e096c76689b71d823b3c07681631d8a06e40fe801f12a63b741618d7f1db24cec8d0919f1da2163424a83271c5a092a6bfd35707fa3b4a6bec5ab234135ee00c80b9231d35de03580ed019535d61ff8ed29ae706ec15b87d49adb020c15e9228866f0cdc0ac8ece86870ad415d8ecd24fe3b2a19bc1491a9626dc6f2816f06860cdc1fd8ed51acf4d048cf4d6584ba3b3c19f8ec89ac349b4a0b4d5f85620acc15a82b91d963b24bea8edc9abb0fcc8f48ed29aaf0cfc7674d55af72353619c8ece909b020c4264d3d9d960d747614d3782c63b3a69ac25b04be3b1c6f28d0f87ee4ac476c4be7856a019c11d871123e607ec10087cd050a3b2c30a835d0b9a0d64ae2474b8e963b02537c2611d8d280e767815b13f70fec6f249f787f63b524f2c0d702b23b124f1c01f230126de0ad8ece926b16441ce844107c922560ff828704d921962d08f5a9093026c0d948379dee3d8232fc49f0946478a208cc3318ba131463d43d79b56369c2128d52869f12a433e417d89fa05f20a2c463205d01b632f8f96809b01347ce84231db10136212841f1dad011e0a28047009a34c4036815f02b234ac69688a3093612646a08d4700e20d3a036c1451a76013633f806d06ae011c6cd81571b0201346b5806b114612646e7834f83a2343a036c04d008e01b40b188491ac101b60238d9b00d6055c0238d9b0cd219bc1a781cf1a1d0136023816102ba366a023c14505fe0134192986b0336195c33f804d064a0d5c6b5828500da355c9b887050e7a065c0f086bb0d0237341eb8d810aa6011cc3689f7092a06d44db43d7a6e21c1439e8197037227da036c04d064a0514208404d8cae078435d8553009a19fc341963517cd01360f0804d00da05a402782ff231d01b60f0806d02d9013602681e1028a0f5c35d86810cd219fc33685fb06ae0cfc19c88371a5a059c69e98031a662194c3386570aa635142d58a6f0a7e12c48d7889490cb1a0c142829b101234dc0cf81ff140634ba41bc65702c2013433f8357067e21946ae81b900de0784334866d1ae620dc24a84af027a486c687873b03ae27dc6af819125ba352a432c1e11093228c24a8657106f1aec33f86830f67154c65947038d0249aa1a8d7770b6600cc1f7404d828a0a140268d351b5e05840ad8d651af64dd496e8d54809b01341a8806d828a61ac0a481e10cfe1a0c0368cb286a301340a9815b1ad6)) (q (ReplayFast.packedGroup 6 0x20443345e18052008c00480cb019a0d0c76880b11d92019c0858ec30102043c08680ab01f200c46a586cf0da219f476d81c30bc2214e76b843b10a52586087810d0062352c4b088271da9258601480230012032c0588ec91a6a3b346bb8d90927b363c6f248678386214e05b920128491e9e5018ed4869f0fbc2f0834e8e6b12941f745b5804600a400485af819a032a253c10d0216110c220843d1db63b5476b91b72f69104e018801b0046583a1a1c10b06ee04341b140b19aae02c205ac5af0b6a19f2058c02f04a102ae05582b1005e094405580b11dba0b1442940b181560ac40179286815702ac15880f90062006c0118029005e002476482c305820ad415d8edd1da23b3476580cb1aee3794b04835d1d8602c4141908b153e3b1ca0786311db602d423b841d1dae498c37b9424816b352c43240b19d920aec76582c11da20d7401880290046006cb0482c31dba00bc0048d4b0bc602c476d80b508e652d42538114816b1b446c584770a6902c676482bb1d960b0c76e85e51dae17341608ed106ba3b0c15a8ecd0052008c4878ec506863b6405a80b101f200c429e84cf284a1cd43d387cf082614441d08495233e3b521a1c009068517862f08418904b00cc8d04813a31e37923c1c3152b7a572a1c0c437088210f476c8ed51dae023440a43398d823b140dc8325019a02e476682d7001201cc07b8ecf06723b446de839507021e0c2d286f91c8e3bda3b2c3f91da91d5e1ae8eca8dbf12640338085037a10d429f80ad00120ad436f87131c5e1dac0c687cf2fa63b0a3a4c495099a14423a2c3f71da91ce669b8ec501ea0d4476d81bd001201ac6bd870d1dba110c8c7801f26b23b4c9588ec70cae163439c8ec903fa0b0c1f98ed5102a4adc8cf8d83059614dc24a82471da21d24361933c8e73195cbdb470d859a032a22dcd371bca03d46a58ec90cae1c3412e8ec7113a0a8c8c4845a8e1b180432b8ec90b1a463444e82c7050a60a476587ff07e6173c76995fd1dad1bee15f972c86a347a4bf4820d841a007c8c08349874a3b4c17dc3fd1db108368d0820d0b563b22106d19f094a3b0424f8495234216346a582fb1db2083405685a3104e3b7416197711b3a3b0c1ad8ed0841b0bec76c843704190bee8cf84a5027208364a98edc836b47ec96241399a6e3b1476081b91b121d12004c1391bca002476c80bd1afd04e600484031db1036e21b80c588620832056c0db01be0312006c3f71db100260568de51a6e3b140068ec902723b3415a80dd001104e632b97c48013003476483491db60cb40da808100123b0c0e981d51d823b4409c832705f50d261a481db1d810d260eb8ec303ba3b440068ec9064e494417dd20705f50cb621f83511da90bee768800d1d9202b46f292b11d8e0324709825b1aa906d60568de5001a3b2403381b5016e46a44db8ec105f63b6c0ee81d71da2494476142fb815a379469b8ec5001a3b2409c832d03aa3b4424c9448827306d424c8138815b00347648067036a02b476881cf03b207540ee8ec51d823b0c1968edb01ae020417d8ed506a20d248d48813092a4cec9408ecd1da60ad412f865f807e47c21a4c0ad1da2077476d81d5039e3b1406b82fb1daa0d447618081001a3b2403381b50df6498c7638349016d0d46221843b041b3b741068ed68693003476480c905760ad41a842fb815a3b440ea8ec30102073c76280d703ba3b6c0ec8ec1065a003476481b5019210fc24e886728b25c6c8d48ecd05761bec765926306923b1a056c0c9015a3552106c3ad12a502b632f8ec1039a3b1406b81d31d8602040ed8edb001a3b240da80bd04be0e5405681e90a6e116c0068ec90582019c0da86390c960bec76e8de30ec902b632f8ec1039a3b1406b81d31d8602040ed8edb001a3b241608067036a1ce439b92350faa02b421f8edd041a3b5232fc00d1d920c9c0da865f24a204f476181d709323b6a32fc00d1d92032439391fb0cbe097c6aa465f801a3b2419381b50192517470991f701b23b1c1a8cecb1d9a0d2614c9472860b193c22d40ad815a02d40068ec9036a110c76d81db03ba1d2c768420d816a0034764843b1dae0eb420c893d0b9a3b2c10082728297037406c80c59d8a34dc6f2407b81b25f22006c20d001a37946ab807a801b031410681cd1d8a035c03181db1db60764768800d036a02f406480770dea1bf437c87570dd6052c12897b903f608147658ec7254e35b4a388ecd088610d414283051dba193c76c414b9aae0832062c20d019203140608d4b007a00fc7638ed3040a094c12886ab0692052c6b0420d801a3b041068edd0cbe37941a888250e19214e6a68ed086a33b0400681b50192379438680d706a204f48d486fb00ee0fec01e8ed528523b1a106d1af0cbe2584106470d9d8a073c76881d11db6072c76180c9041a094c12891af0b1a0c9476e921308860b14393870d0f9a03646e7420d9d8a073c0e5820f041a0da21a8cde5092a0034064849909363b6c76a81d703a20d447618ec51dba035ca148825240600f4763465f80f634dc6a58169066a0d0432f93411af9197e69b81691d823b140068ed50936197c76d84b30a763574c308a7a8cbf3b5403d83350672197c10691af10a63b7232fc1d706d101ee0648251017a01ea006c65f1d8226dc006465f9aca197c0064d658192) (q (ReplayFast.packedGroup 6 0x20c3ab42739da2116c76a80f901623b0413992db0e521e7490d81791d92071c24e806501560d0c91f8d6d1eb50d0e0a58ecd059216d2139c1791d9209cc766814b064a02c476081c708b6141c0858ec3022600bc12a82510dda18520bcc45b1daa0e6476e859101623b0424e810b1d8602ac0bc8083014e3b2c19ccd9d06ba3b420bcc3391d9a116c76a83991dba16440bc845b1daa02c476080f9058e0b2c7658ed1064e0d0c96d41798b6a05e21ccc3391d9a02c476081c708b63b5424e80ab01f20b342da876b047f042c7618031047d0ce60588ec1038e116c76a849d015603e40a583391bca34dc762876b01063b2c0858ec308b63b540588ec101f20d74768832710c64b6a19cc14b01623b040e3845b1daa12740858ec3015600c412f80130b223b740bc823f810602147658ed70bca062420e417981623b0405581c708b63b5424e80f90ed5004e9c4801307c9042e22d8ed501623b0405580810b4e3b340a5810b1db610fcb8d410b847e3b44014802306723b740b8845b1daa00c400d86d1021610e42198ed71db2192cbc984a682170ce476e823f1da21b4401485a71d9a042c01180090296032c0588ec1037e02040b88065015603e4018801b0e161cb4b048179022a13342399722847f169c766823f1d9202c476083270731169e19c8edd047e3b240588ec1037e020422d8ed5015603e4011802900120b342da80cb01ea3b64219971b0dce3b6c19283270a2f471476844a7ac120d9a1ccc10b029608fc764851708b63b540588ec1004600a4004843301963b6407783291bca37fc762410b82960ce476e823f1d9202c40b897551d8206fc22d8ed5015603e4018800905b20b4c7688ecb064e042c28b8179087e10e42668edb1dae1074315853508e612c219cc23f1d9202c476081bf0102116c76a80ab0b22110419c85a71d9a052c2f083991bca0c9c2538ed08b4f0ce422d8ed5047e3b242c880b11d820b1c765849b1b350ce60118029001216bc22d8ed5088208fc76480b11d8206fc040806501561c448fd83391d9a34d42f080251ba6379219cc0b11d8208fc7648399064e3b4422d8ed5088206fc055808100ca1c443e683390b2200241c886c10c3218e48b18de52986363a1ccc45b0b4e3b5219cc45b1daa11040588ec1037e020405580f9064a16d4373423f805e0e6419c814b047e3b3219cc17107320ce4017810f0a2d0ce622d8ed501623b040118029005e0024220843f08663b7476d8ed905ae4ddc92c825901960c5c07781151bca11dc23983392e4516a6368972287330e64056814b1db23b341649264873316342cf85a50732116c76a8edd0b4f110428bc0b11d8202040df80f901561b9a1ccc45b1daa3b7422080b11d8206fc0408065015603e40188009064a09cc766814b2f721c2c38887131d961cb43e6879d02f213341cc841d1dae0e842e7942507ca186c76d84952695116e22d85a70b3a00c400d8023005200bc6a594b5233d129e16582d11d9a3b2c0a5825f10990d3e0588ec1004600a4004834e88b700c48d0434fa63603d4768927b064e3b221a6c3ff2f3e3b4a1a1d207258909ce164802f1c01070691f810f864a0952085c7330f0e1d7c397874704020c9ca38824505ca0702058c0ab01f200c46a5810b021a043c761808101620d0c1398edd059a0b5c7668ec90296019c1a68a031daa1cd476d834f10a50d3613985ad1db909ce1a180b102163b0c040810f021a02ac6a5834d1d9a0b2413984a7136e379422d91a51da9116e764806708821c2c05680d71db2116c76244a784e602c41a68ecd05923b24033810b1d860d0c04080ab094e1c2c4db8ecf13ca3792139c10b1d8602c41a68ecd058e3b2c1648ec904020d0c05580f9006248d4396827302f217342e784cd083a3b5a1a6c34d1d9200bc086810f1a963b3c19f82550b525f321a6c0b1017e006c1a6825f10250d360a583430162042c761808100620d3476d84430a2e37942f08ed5261a052c05f88d70f3517860a5859111ae343c76345178686019c0858ec3010202ac38891fb0a2e3b546e980248a2f00c40a1919e869b00c49a787a68687042c761810f021a00c40e181b71db63b1469b8de513ee352c1a140b182163b0c087810d0062352c5018ed50162070c76d8343894a46941f740b18052008c00480cb0a2e3b14194834d1dba36dc766863b086e258406683431da202c4764810b1d8602042f08be68a2f280c76a834d1dba00c428b8443269e3b6a2f0ca031daa00c4986451782163b0c0db8a031daa00c498680b11d92019c0858ec3010202ac01480230012032c06680b72402280c76a85171dae2584087810d01f200c46a5884d1d9605e4266841d0bce19f425485a707dd145e3d385e1021e04340188d4b0a2e0fbc351859d0cf9145e2f086c1069a3b7421e80290046002406580cd01623b24033810b1d86020408680ab092a46dc76d81c3099e02dc3e585168bc30d3476e843d0052008c00480cb019a02c4764806702163b0c040810d015603e45018ed50bc246dc4338eda8bc30d3476e843d080e00a40118009019603340588ec902163b0c08780ab01f229ec3cc8eda869b042c087810d1a9635541a697410cf90d362f0800906863b441a683908b5b352c086810f0b5a1e9a6aac5e106863b44087810d1a962194b8f4a7b80ce) (ReplayFast.packedGroup 6 0x2a4764832710b102a673b800f9da2003c76480a901023b0c0428ed701063b2c6a58e871d9e167c35583350cfa13b4b9540a9864a083403780cd001a37940318ed9065203d476293691d99003e19280131d823b440e2806f019a00346f2806328ba39bc12f8ec71d9a03d476c80a924521b9c3a3800f07fe092c76983f90b1a460c76a40a980de03d476c800d1bca020c11a8eca802701bc009807181ea01c2009c0a9001a3794766813f1d92097c5018ed5094212a405886f500de033405d80b9001a37940098d4b2f9201dc0e08ec7006e0f9c8ec40b19d9a04fc76482b5001a379412f806f019a100c76c80b103821cf42c6977281631f1c0548a031daa129476d8ecd027e3b2415a800d1bca125403780cd00c603cc76281bd0a7602c40f48ed71d9e0e54768833b2d961b0428a85130886133476e93df0c4e46ca09fc0a900de02fc6a5814914063b5425084a90f4902a60098009066e053a037c06f00e3083476c406f827e0bec76a806f0b1a0fb40548d4b08ae115432880711db606f48c48ec480e312942a3945480df09cc76b8edd05f63b54004807101520cb46f38ecb0b9e01bc764820102720ad40068de504be485c73d40a984e63b5c042823b027201bc76482b5029609cc76b8085001a379403180a905f63b5412f858d2306197c769423b815204e40378ec9056a00346f2825f0296018c11d432d9da200240e281c903763b0476d8ec5260a12948c985470f0214ca139c2fb1daa4f7c2c6806f00120bec76a8071243e04e416e8edd04e60b6c76883ad011a02a476482b50296004c6a592b507d212546ce8ec10942129410986db006a00dc1398ed105f63b5495a80a90272052c0378ec9056a12546ce8ec1094a3b6c36181c9001a379412f806310ea47c2139c2fb1daa01c40068de50012379c9ef834308023b4a054c2fb1daa02a41968edd087a09ca196c00905f63b5403880a91dba10f476b921f027201bc76482b5029600346f2825f065a08fc7688de71b2e4ad2054c3491db604e40378ec9056a052c0068de504be0cb411f8ed105f63b5403880a925a10d2609c806f1d920ad40a5800d1bca097c196823f1da20bec76a80710012110c21d8edd1dae0b6490f432d85f63b540098009066e053c252832d1db50ce626f818a859f00341a68de480df01bc1678ecb05ae3b7409c8d4b05f63b542d5927123424f7c1d88ed70be2173c19c92eb2cc24bec76743399d960b740068de51d8e0a9c13083388687115c80195fc86730a1c511406f80de0bec76a406f80de0024065802d1af904e609c8ecc846b08d46ba42fb801a27ea09cc139041b00346ca4139a64e3b62087d1e304a502b640b918e801b043c0568edd001a3b541a48952801b043c00640ad821e3b643a2810f1db210dc09c8ecd1abe02b44db8ec11d9e0bec764820d010602140408ecb1dae3b0c95a93df092a163419c420d841a043c76c80ad086e26dc760806502723b346af8d371d8a06e438987cf1d9e0bec764853d06863b5c95a874923690d0e09c8ecd021e3b644db8ec11a6e1b7c76242fb9a9616ac6be92fb104a0ec41f6966104a904e69ac81391da508361068eda82730bec087c10f1d9a4d641a197e8821f043c09f8edd136e03bc8c7801f233e35f409c410f9abe052c09f8edd136e3b0469b8ec506a23b6c22181b91daa460424e801d00a623947698935073a3b241f2858d021e3d821a1c739102e4642139d3df1dad08fe76081c50e9507061fd84011daa460c769413982723b220bcc55f0b1504fe0bc80ef027d05e609f918126ae007c76989531e0904fe6f2840107f63b4c76a810b874a254a058c1bd1c5102ae07a870c815300b40468ed70872254c76a4023826a059a009c03108b63b540858ec3002610fc21c81c11db5004e0858ec301623b0405580f9004600a400481791db609cc05480131dba08fc065813f1db20ca494c8ec510de3b320e0ced7036b13ac20b4013815205e476d802302163b0c0098ecd25323b6409fc45b0e89004e22d8ed503823b242c881791db602a42da827301623b040558023005234d400981b91d8a34dc9bc893c815309cc0e08ec908b63b540588ec101560d0c05483991dba16446ce8ed105960b447668ecb1a6a39ec3a6879d1c6e24d476b91851da502a613981c11d9205e476d845b1daa02c476080f9015202b40a58ed91d9a0d3c16682c7027e3b7476587270b2206d21ccc27303823b240588ec1015603e416c82d31da23b2c0e2832725090d0e13981c11d9205e476d810b1d8602c476080ab01f213ac76b808506860e6476e82d91da2071493b43998686042c76181791db613ac76b84cd04e60704764845b1daa02c476080ab0b2236743ca8ed10b9e0b44765434384e605e476d80b11d8203e405480ad02963b64766834f059a0b1c09f8edd1d961c843d1834284e7116c76a80b109363b020e0c1c101623b0413982c91d9a052c16a8ed1038a042c76181130222352c30a86a92f990d0e0858ec308b63b5426684eb10463b5a0e0c0b11d82116c76a849b04e60b24766814b01623b0416a8ed1038a0b3c7658083015603e401781c084e7042c76181130062006c0118029005e352c12882530b3e5c4a0bcc02f02f23b2413982d51c0205e4764827305aa02c476081c708b63b5424e810b1d8602ac07c85b5247e)))) (q (q (ReplayFast.packedGroup 6 0xce24fdc1c90d863eba4fbc9f707f60fdc1f98eac93ef27dc20083fd1d6927de8a184031d51257e4af912893cb13fc2a549b785aa095a32fc65f055d26a63a291e492c317ec9a148ed8efa0caa429c69907c6155c120859687570eac5d088ed170e130c429493d8c0e1e9a49ac09b01ed23b61d584bd1741216618983611d0e49a2429cb7723aa2102414c24f042d0eae420967d07562ef433f850110a61afc51d882917762d4417988590a3e2e1c28d8b9508c607cc28385fd17562d9422483c30c8a200c3d587bf085e134c047951090a728ec4148bbb10b2141c5df88bd088a214c59d8b5111cb4b1c17993d5106122f60f9875691731a3c30394c52999229646e814e90eb13fc46e8867af864c4c2464853875623745de484da9ce0d8a1d5c84110b2141c1d58bbf0a362e5428f8b8708c61a2cb3e86b310361efc2698171109a2ddc34184ff0d7e148c45c88bd1de2026c14f80cb07120d92426c85907562efc28f884c8757216428387a106ee479c3608b5129ca214c18988590a0e22e445e850106c60d840c1817f172a01bc8ef8b8708c20eaa320c6c72382190242cc85916a2140442948638aae5a22430d32d001248c242cc8590a9920a641493f31081213625d8b86905321345de84c716ee20a49a3485983e62102426c84d1d1e1a7c2de885916ee13fc233933723065fe425848598a0e213428f8bbf0b7a2ecc2df8bab0aae237459d8b51258e20b43ec824516c9213642685bf175521365c3884d16c9214e1b789a8909b16f45d983e30aae1a5492387d70fc6165c51d824111ba2cea1d5c3ab16ed20a62fd967c847356b411c48259e0e115c2a5420b841615fc9be48239046347c3058d22904718143038d1c902f348469386031a49204e03f8063019e514a39fc25b03fa0a4c06980430e7d204635484b08f9f156c30585948a4f30cc08c89d082fb149c0be47cb8c0a533c94f47c78bde17a416986348f4f3f7c31e479d8c0e03123acc0830eb10eae34186ad08ce56fcbfb848b04260eaa3cdd38324751e6695792cb02164f923cac2570edf0b541b047658502085a3afc1832b891d5e28085528e9b160c2e2474b88165aac2e847498aae09123a2c4672786122c02e83d5074a05542584739954a0de4bd941798bea05e239ac74f04c91cce40287298fce5a22393c3dd09611c4e86083f3217d1c362aa865b1ed617aa376c3551d1d1b7e28181b28cbf08cc11b85fb24b9193e95492fc8c930f141e18c8283cf06e40f346198c921afa30ac5a52f5d179e75684211d5516d67728fee842b16d410a8a668bc3023c1458f1e842b0f0410a45b5878a08522d7d239253d16b630291ca8b4f03ac9224511887614ec288428988760a2228bc1af00aa06b228ac05b00ae06c2289c06304be0ad48f844ed817203040fc44d587925872254c1092a19129e13e984f004e548a22dc10503150e7602a95488733420c82281911e890e06072835180aa027a1a7c61f26b50d3667e8d1a86930d241a68e4f04ba41521a6c26104b6392a1a4d04d1c92097c82543438bf645fa19bc5f704fa0ab2196c44b0c790ca6bfe86be85f71f643b792cd0ae90b3e5c88a33155e4dbc5c942738c3e1b52125c61d2f15091e31080ca848b0f242b9423f88e20f9c258423ba5ba4d8a11ac51f2a6d083604688288383075c297414b87c6166209ed5630ab656ba09cc5fb08ad036e205940309a903162ab97a48177102cb1f97328167229406540a98c0618f2038c5fd0b1501be231969c8047181480c4013a7660046ba18532801f0774299400d8bee09f42f7400985b223b2002c2cd0c9e0c1a001c013001a059c001806f01e2357c7664003802601bc066800d1bca000c0388005001e0ca421a843700223b6c76e8ec9047e145a002c0091d9a00346f2825f000a3b22007c0131d820034011400580123b34001800d1bca001453740098006003c76a806f017e002407a8381018a3b62038c003001e3b5419280711d92036c0098ec100de00346f28ed9065203d476288111d9901c6192800f1daa02cc0098ec100de03340068de5000a3b1c0088ed901ea3b34be486f50e3e04f424a92708023003c1678ed4801f004c760806f001a10cc1948022800b081403780bf04a650a42d280111da9000e00780051d92000c6a6806f017e00346f2825723de3b1c1308ecd01ea16ac3b28ed8800701c400780051d9202a40098ec100de03340068de500c647c4001803d0dce3b1c192814a800b003c054800500e301bc0098ec103723b141068328800b02ec766807100263b0403780cd001a3794031922923e251643a38005092a091c1f1858d07da3b5205dc071001e02a40098ec100de03c476281b901ea3b64066800d1bca018c8f88003007e1dac05d8ed280e301bc0068de504be01c476640bb892a0fe49408ed48153020c0408d3c801f04e4007800d1bca02a4130825f01763b1c1028ec8815301bc066800d1bca004c7608ed1038a02a4a2e8ec88153003c0068de5015200f4763814b840a01bc058c0bf04a102a60098ec11da207140068de500c601bc06691f1001e3b440098ec100de02fc041800100163b2c0548ec7040e02ec05886f5242204fc4308ec8827f0c9c12240bb80de02fc0068de504be094476440b180de033400680771bc902a600780131d823b440068de504c2) (q (ReplayFast.packedGroup 6 0x1ac05f85a51c8d0816b688c41097230c2035c051231e02fc72382051f1e01448c780bf1c8e01ac10280b10b3e1aac0778dcf0e0602f405c83131b2219f4766916b19661544b9183871a250ace159910d057e43b2159c2b3057243da76bc1b9038a41ca76ac07f010a3bf2273c4e72e552cae59582e518f1248635684b1124219ec7664bf78d162fda769c08300fe02147904ed185e60bb44b84ecf89fe124a766d6612e213b2eb9096b69cf734dc2474d918cfa362623b8475006916d677285b51dd210947fc4d83826a06e47da81c72019344e36a8534886710cc21b843122a5269e084923a934b3624257483f8aa607442a547c78abe360c3e3483b8dae153469a854a8c2f48ec6f0858a89cb0e1caea95610da9044e3448616814720fcacf883b04fa028c27286790ce2157c2b293bf30c6044ca4e932b0c3e1b4c9918a9f261621a2272c0a32b3e09f49cd8c830c4e39ea051d59f133209f4a4c89a5132e0de434980a327361804363882f0efa1394c31830d1b22092c4d38d1312e53646acf80a327363b2ca4e8d910c6913964cc959f01464e6c7659499134a265c34983790c021b1c417877d001a09f441f883b0722032c1b08365061a19bc18d831903161054c2884e512e602646be8d130c3253ac6c8949c9d9718a43108e7b82265272051c9a52b3e09f42fb86790aca0d84c3181130722527416c82fd0bda35f40518658934b567c13e883f10760c4ca92836107063b3cacf827d06260d841bb9499134a4e6c73d86011d992696acf827d2a4a20fc41d856d0abe1594089949d153e35f43bfc057046d044e4d3959f04fa20fc41d8639022619e42af836130c626943bf94e11d96181ca4c83892b0a0864767c869066e039c0654ecba9c2567c34488bb2b0a0b74b42477f9332567c13e8639134e044c33c836106ee15ac335855512e60bcc3bf863f100a20043f3916f2d12381c4cb95d529311dfeacf827d0bee180430385ed293255b435f84dd082d044e4cc959f001a4e6c30089a704fa17dca4e883f1076044c4d2877f0c7e200c40287d9103a4fe410c8869066e5cfc8c580e701960e2cc318ff306ca53840c38ece8eff567c006883b05ba35f4434805704325614a708ecb0efe1054b044d919332567cbc58627293218047688313132e540441886f11332364431f4ed1ab3e5e2c31394990c02159413e83611d960ddc766d17129c1044eacf899904fa5274340855f1c9e18044b982f30c7e2004089916f0c4e5264a8089970626549435593bf282249e48b6411393325274acf89a312e60bcc72786010abe023441d89a7022610543bf94e10d1222ea4d1c869066e05e4073937e8227393c2af868104fa08bc11696092c4200d49df92d702265ba23bfd59f1d9619d4186867b06de0dac73d899727361804006827d0bee3b3c1b28377238a0b644d198111906269ca4e869712e60904179832b0c7e1bc43bf49a386de0dac4d08997080e52644369501105a1efc76889a322ce3b32768c36f06d6268420392e109fe46d4a4184b508c2546c4cf4ecf86de0dac4d0831b0cea19ec0b8835b2646539ca3f949907463b36257899e9d9739ec33f939b001a09f42fb93bf06c2618c16c86bf0722139434d8ec9a2da19f273dc67f001a09f4ad386a10626549493c916d277d355eaa0836b1aad38c61e196249c3307dc07b42bb88a21962137c201057609ba37bc1750dee39ea70bce191c6206e470b4e2d8bee15b413d85ea9afb09f494e40ad9afa16ac01980ad017e094a09fc1c5064e38b409f4c9d8116517a640cc81078a3272688d0971e2a0a2c85045778aae08942bb4ce199c234422e8c41f0ba12f9e1468be6816302c48c74ec7824a06aa762c05307b13b0e23784ae9d834ad42db4e7dac124f9a43fc6d510fe1b5a73dc03b01ae01da73bc083056648a2411c6bd2d5d205e41188169cdf035c0678f089c9f09f4bc74e4b8aae491a71bc6a70a361b5a717c38d2ecd384e6b385b69c131a3c28586c89c0316fc4d4c69f135137feb9f94c29bcb112c3224de388ce4f0cc008d37074a122a6e9c62726d5373e07592229b7b0064bed4db78aba01c26d9c55b2d11366e9c082ae9b2f021c1534d958e7629ea6c8c2f312e5363e5178b792f662dd26c6c3ad27be254cc14414d8062007c0994115829a04526c5d1a1124136260ac854c9b0718a49b54d7b9af61cea6bfd1b52e5612c26bdd21b14dd35d68de8de09adb033c9794d6588ce4fba6afc309054d3576615860b1859355e1b989bc9aab187c965410d821a36fa5fbc68d0d0e2fda6a6d5170d3230326a5c36b075534f6287899a9a0f33f46834d37824e04bc01a4a7b836e29ea69ac0f300111f3e34787ce827f0b0409f4d27887a3822692c6912b19348e341931c9a43020cc0240a381d2028a182c0f50609169e03585a68b6716cc6d94d1f8a86617a002c0f50009347636897de9a1f0364c034175831e05d2641c5f32f190086016802097cf13ec9d64381834a0e025dfc5f32fdd2ef603f97c09777119cbfb4bb387125d825d5c06b2edd2e862fc9436972b1a74a50406183720182173c44105cd008600c8020970f14a4ac44b77862a572a5b2c233046e081c7e94b5181ca4dfa0e0c4eb03812cee02d91d894f7034473e4a6f837e5f6251dc059074e0f52501c0d328d90ce60eb81050342) (ReplayFast.packedGroup 6 0x1b5ab55d62d0efd5aa654f829930c50616018801b269e4b5c13a81850195559614684f2a65f1a94065932f0a5612ba58dcb1b18bd3316ab28cc4ad4b0e2cc074f9f88c23e7a4b8d6a512e20dc44b956a586e60dd4507499586de0db44ca49fb888627eaa86d50d05515a8607282aaa7771a0c9dd569d81d24e72b48cd3727855a160f988232e1e4d8aac8c507088a5642b41c119000559be35896eeacaf0dcc4ba563f898e30a2b1ac3cd25e502ceadd84ff071e02cab10c4172605546e743951aac3b4c540d9561181d20aaab07cd1526ea5982b04c1490965572e2399510ab770e343129426ab130f34ac4535d8a4a4d723afc3130ebd56be2fe96daab1b0c4ca0351dfa6a63b7c8ef485590aa28f2a8dd51b04a556262ae83cf28d955ee0a881f8aac33b742a95559a2d6552669b91b8aa5b1a042af96f8aa4b0774298552394aa0dac51a551b85920aa2a34d469186954463569758a3bb5cf48ee550da73a0aaa9d7c3cf26e9362e2b08d8a871f1a9c1c793aea9f313fc341812d03e63c3c2a994672e1e06caa72c36b2b31533e3009426a987029407b54b58ab20512a50ca5906d628e2670cce119ed05f6237817ca93b05a40b6804f230152462328a32a90f02f4299547980b206caa3ac6830cf951c634184690cf951b6341916b26ed51a61b58b7e998b5aa46625461871a032a1c1c383070a032aa2fc36b14615176520836b14c14a5ea2a9296a8af15a433b85671a6e12323bfc2a90efe0aaaa1bc04724112eee5dd9436a8ab5fd424654538d7a154aa1bc3d51ac908e62348238a86704b436f542d83ee0022a14c51f1075477e28c957a909b13e48ef4353909a0d4a316c62d019508e63418238a84b0dac52b542386de0dcc5a6538988e24e229dec1172fe5005e40c916f10361fbc0c184fd00424b1c28393b328d24ef433d826b080e5a7c9f3938d039e145c00b8d4a9d87146476154178c52032a760cec126d5503e15591a30efd492618981d706c546de18985fb12c20d841b18deb1d0e539c1a9434f88c63eda139c61f0be60d3c13992490cea19c48db8362a12f25843418503212d502e35285250dad500e43483aaa7ab18c436a51cb8fae1fb48e553cd88c660e29ddc46727113e6e8b5848c9e671af4157483b90761b4a797c0bf08ad139635384e4884b4eec2128421083e3cba212d11f084a3cca2f3c5e71bf33e6c20f84251bf14eee79a912d084644829d7c5230dad4a2618983872d665a7ca3541eda68a032c0f69289250d4eb6096850303e606cc2a9970f1e1d4e9e34d883b2ad912d60ec84b4a74b0aa415693a381ce0c22709c6770cf6384a9c7c1d52c214a1e28092869ec3088c9b782e52ab1005e00b8f60993b005c64e4ee9802e3ba2490c0171241362600b8d889077005c41d4e7b802e39ea782c0171e09378e00b8de29677005c59d487f802e21fa69bc0171a6d39f600b8e7c90c3005c4304d35802e34d2327c0170c9d083600b820c8953005c254497d802e25f29c4c0172d4102ce00b80b2848f005c1234da1802e36826b0c0171ac102ae00b80aa8013005c0045385802e61529bcc01730a54dde00b9712a6eb005c9d74fff802e3ffa9b4c01729694d6e00b97fea69f005cb10534b802e4dda995c01727454c7600b974ea637005cb8b5315802e50ca989c0172e6d4bce00b96f2a5df005cb8552db802e582296bc0172c1d263600b898ca52f005c94b5245802e49126f3c0171bcd199e00b8666921f005c4874a9f802e2a7a968c017270907b600b81eca59b005c9bc52b7802e4b42954c0172635032e00b80caa2d7005c8b552a784fa49ea0e0c61f273609f433c867126560d9c0e086d2a53b0e1ca9b8e150a5d4a6e3f787e4a43f005c34d851f243d4a660c195d8a52b478c9cd5287802e5b22942c0170d4e1b5c1c793a4848b1984122527f863a203a7dbc2251f6d49f600b938f29f149ee99591af190549de2b28bbf236a105c0199596a4d7102c86c5263889644b292cc3c908164b0cb3790d8a4a300bcb41523f8aca189c2f8521f907648c290bc6a328c1484e0748456a40f09f4add800ca40b0294824805702f1480ea9696cca3eb19ecb664035802e36248fa8034a3f713e430f85f3274e47028fbc67d23c7005c95451df802e146c7d3883b23814766313978aa383146c36951b7838217a28d9c3890c561b528d7c56b082d45f628d854c9d8f05fc7635167802e51a49d982791b11456e3139328a28703c4a4345e78bce37d287bce730b223aa2854c3f521b5217e120885ea12f4f8c0a8508b8bee17aa841c3e321c141561fa907ca09b13e49f1504b89f64f327e2c25d1f89403626684169ff317f49a14fef8d12180c45d4fb58bfa4fa27d7c69d0d6d3e3e85290870b2242a27b5c62729d93d8633d8d891ebb0a041b34f5b80ba595a7a9c5f727764efa7a2c46922d93c56b4596470c7d3c3e28184929e1303ac9ab84928ba3174431e4ef78d4e3bda782c6812bf252d2781c40b28593bf61c7980e9def0544702c38704e5047e702811e9dcb3b947ae4eef9dde064c0c88f709ddf000c0c78f0c9dd30224a484ee59e06065c0c78eee9dbb13e427f84789db7130450c4ed99db23cd40708f269db3034c06a91009d9b0abcacf4d918bee4daa558caab09862ac2381c437088610f48ad459f850e3c3a035c051231e))) (q (ReplayFast.packedGroup 6 0x586673f8eb10b9e3aaa75fc3ff07ea3fd2742cebf1d76173c742543b88020fec9b082612159257e30287a691c3257c470943b1d39580e1fb8e98ab6f114c4fb559194d2102c5455587888e32b2470c8e107e23a5aa09c3ff20d11cce399832ca50b147c94253cba6ea4bbc9925377ab0e1aca9a9ca6325765c8c2a84e37870e38da8bed41312fa4dda3dac26123e1005e00b87b52d7d3c9630293cb2bf5271628c935308de27123dad17d0f6a005c792980f157d553e8ea9746a2fb005c8be84c72e9a2f228bec0170f6a3c948ea812d259e3c3cb0c97170772580c3b34f25af265f523dac0170f6a5e4c3da80171e4a0dac59784c516693c963da801723aa0dac59884bf16691ed600b8b2d295e2f3c2628bc923aa12fc5e540178f6a005cb3e4ca389f245f24e1d2dd055d26fe33084828f6b1ed400b88408f6b1ed400b8d4a8f6b005c4df89c2848b09143da49c3802e30f425f8c57301e005c61e84bf18ae4b3c25d8c2c937f47542638c2c913f022c04382ac83e307c4424404b86e6270a00bc0172b3e26fc0258017113e07cc2808f250d1a431cb4995910d65227e00b959f0096005c4df868d03e61404792854d0a0e227c359881922de4b1c863489f8d625ca434696752b6e474a1dfc55b0c165a2200bc0170bfa012c67c93472c51005e34683bf0d66206c02589bf19465a644df804b077e1a34359881b1946227c14285011dea459c00b836b0d1a1acc40c916f2a9e2dacb288b66aa9f1a34359881922de206c3ec97ed2c7e59445d6401786d6005c5ac4ca38fb24754aa7489f877e012c4df889f19465a66a418d570d1a1acc40d87d92fda5212651c68d0d6620648b7881b0fb207cc2808ef522ce153428392c72e9e58fc95f8ca2ac7f1a34359881b0fb25fb49d8489f8bf64d1c02543bf913e0efcb14c4c72905227e0258501077e26fc346889f2bd21acc28081f31e4a58a4ac884c7186558a62638c2eab2320648b788210de21814b2093cbab2218f24e2cedf29ed227e1df889f098e303a44fc3bf0d1a56dcb1f43bf809626fc6b283b923aa5a649e594b08097012c1df86e3899255321dfc04b062313244e2404b937e475437186b12dd5005e1b5868d0d66206c3f7889f2a1615643b3917900960efc00b831116dd005eb19801716f91b8e4df91d52c510c4620583110dc55d0e2fe8deaadc717f4b5286a52d624c64117822d0d022a7c98a80cb2636026c2b0966903560d7c1555319a6322a7cc1180caab5f17f4b7146e3a72a5b149c682bf0dc554d62639758937f5fbcba189bf2d3660b4ad7836f2a6a520aad7d69b0d025d6425d95af2c2d60b6ba3836f302313044cf569b89925a6ac07c5fd19f1601e96e9359055d5d662608b6cae875fbcbac9743170612e45b95743aeb21a344df86b310360dac3ec9742a59f04b49675805825a43acc01d7f71a6d5d66bac97ceafdf0dac4df5759aeb25fbcbffd4f92b3d5fbe0c2975992c21a34bff86b2937f5fbcbac89bf06e62d1425c8b46937f270425c89beaeb35d648b297ef2b3e4f2e2fe84ff27955d66bf79758abe315642b995f10dd15d6634686b310361f64bac94b0afff206c3ec97592ae95fe61b989beafef0c6413c836730c6116a967c1f30a0206cc04e93a1259e3c3abfac01b029d5fbe8b297ef2da25d1e28081f3025a06b47879409079e581cba357ef8d1a1acc40d87bf0fb24594b68850103e64e8409693d108ba06b4787817107724a7c6239175182d5fa66a58c3cafbf2d1c1b88ad2afb70f24935554f9aca0ee494f9484a2270dac889554d86de553a4e2d54d13892dc61b58b70afb30dc41d54abfac322afc59657d5a95e2cb2be9c36b14515f361b58972af97157469157c985ca2c0abe1c2e915a55f069c08658af6f0dbc4b957b5a6be5ebc32c57a5826204a49ba56c3a6be095cbd796c2af3f09045a7548586d65212bcec36f124d52de1b994b6ab3b5674a998223154d5e4e1b7836b132d5e362268ae8aeef303c2058c24aedf11340545767a55e4f7c9ae5761a80e31aabacd09f1aad5d5629580caa96352c45a6574faa160dacba1498b86de0db44c55715968e183e1b989c08487156c3078242a8530fbc1d7848a830b0544acf4029805206126c5c55d1b1549261c29248a2cf1a94a145015a02a459a6a6c68b1a994f2627e93c8a70b1484c304ed580625c521a3c0811da904361a3810c8e7f0ad439f51f180c647c2289c0d90a2504f6305813ca4eb021c9c24bb381922eca6cec03b24e9178616e85e08a2306f42884d7381ba35ca58cc2c11b390af62fb984a84070af41014af795ee2c629bcd60d26f14d3eb06934eae87427c2638b58957f0dc455f4af7898e132457b574195a20dd44df4995932a27441ba8ae2ae6f19cc709572d8bf64d1ab90c05d07b15c7e33e926d090e5d92501c07f14055c6e2b39668ad2f0f9c2db4cbd8982131c65e561587160e243335599ad2e5852a72d4e52b865662b8bd57717a15c4e5c1836b1871542ea858b72ae23314c1b58b9cae171814692495b8a3e1542185c965272a256a0b6c2a10615040e0b681031b7d5bce351884ca73f4cb49cf9230add35ba461f5545974613145bc54eba9d60dccaa2410382de040c0b65575a84655d44e356e986d62e22670c3f120d5337666e8ce0ad930de451456b380b606aab57c1db03b2) (q (ReplayFast.packedGroup 6 0xa0ebae86ab02de059c0a4833f1c25093e14191b7049e276c254959f0ebf4eb40c244a98d0261340bc93cb0c4e5624bea87828507276c8db855d049e0a0c18a86ab062651c4acf81850a0204b40f98f0f28f24d4c9b14315a3aa567a141c24f13b646dc2ae984d02f2562418a97bc849f46dc3e389db2b3e093c3558151253257544908e2f0505093e8db87c713b6567c35585b90aba1a041898151263e504428081f30ebe162c411854d0952093cc3344a9af8a14040a489c508ae3ff4bae96072b7a12a23afd47926710a0eb118282849f1aac340831302a21d7c0c1941103e6093c8bf975d1c251f1eacf89db236e1aac35881790f8e3b0c65981f32c413b0e0bc91bd0d020c4cc4847c782f246dcb1b89db0d5616e42ae86b11d861f1cb0f837115ed3b0e0bc868106265c7a490c51f2462168cb0447c7829261342fa86ab0d02629476198952c122484290918500a61f1cbc4c0cb03ee059abb0cc712ec231e2a8dd237193938163538e04849b0934a8d5479825651e2254c12b095146de8db96298d625ca42e45621b0925d94a2152efa03258943009788a36f626c4ed92ef236e1a9c189956f870e509cab793d4a5df276cc4d86a72c521a04c2681790abe0f3c1e692ef0cfa51c48b582812c4146de4ed962931361a9cacf8387236d4f2ec2681792a5a4f2ac4dd49913b6626cc5758b588ce39ea889d1132e2962ce1b5899eb15f62bc8f358b1870e2162c57c81b10321fbc8b7884129325634a7545278a4e2d5ac56c4e70bd162aeb9585e8b15324a4c438e64af4b19dcbd297f2aa23119c1e6951127970f3c1e693ca99d3132467458a790525622c4ed56b0c2d51b613c946c90530c5441458938292362abdec24f0ec933a62608ce8ac6b4754b4d554f8bea4d0a979c26b02253dae2af98951ed5276e00b989d004e276a67cd4972c69276eacc89db313a33e49798ff902a14bcec4e954f13b533e64ed989d309a05e42af83cd079e624c97949db802e276c013989c93b7005cc4e8cf913b65ef267cc5f519f1607e96d981eaf7b005cc4e85f52686629c358961f313a009c358989d0a020d5c7138179060650f40f997bcb14f1ac4b94989c99ab090466a5859851a6162c52c6270d46374c8e09184b1470dcc4bf58a18d0217d49f849dd888e2772c4fd2dd26b20a9ac4ec017313705e4acf9899857a016419b58938632624ac4bc1ef03ee091a0e6c16f02d607340a753a5a6ae03ac0b4424d9d0e09349d258958b4646d43fb58939c4e1d92a7ec09b29f962462fa855f109d623e32589f6b10b1934c42588d8aca623433e4d5f8116021c05c80c31abd62368ad84e7247d622ec26987ea46f02f4297426fa46e09bac44d16d29ce12ba512c98114d202445125887925239d412d8e8cb10b192c07b932ab107187c3518ec18aca3b028e5d1cb1f5149f62fd86d124f9620660f8c730816313a9a4d1a3269161fe31580ca82db015c0b653198bf64c62c3ec55b30f7180c20594d09d2717cc749577f8d2e0904bbf936eb0f3102c94dd08f25365a2ac3bc4170fed61d625b8bec9da33b444ba571984aa5ee41088c82aceb45ac8dc4cc999920f2464d406dae3201b4b3a551f88de547a427c84f0b155faebb58630876f0fb41db49d5889a11244ea5621ac420e9c9814ef99df25fac001470787921c1a1c0c381073a154a8d7c5eb235e17b2c39c2bd00aa0cda427d26d109d61c612385eab0df0f041e289d6ae83345420a864eadfb3e24ba05233adfa0aea1bac37524662b82ba0d1e328e148ce1ba9740a0ab48cc457c8af07fe4152c36c0c90506618a917c601245d61ae1b09863072161a625c89e8ae1b5c349695867af8a14d22edd1e30bb6022cba7524d9ca249348345849830613f423a841509e9175e23885d6876f19cc33883b699fb0a2c49b45e3817e18d22edc62f23c6178c2ed80c319f90c1e166830691db1a4c36388ed105d5d061b78992a82733643028cda9943612415449cf939e33441e083c51941273e1e183c51909262e4c5974086eb0dd44e7524d87ea41aa7edd4131ca134069268d00896b19d433d81dd0969135623084d4927b1a3c49e4d079fb65c9267ec6352e9d0d3667e834d1a0e142467a585fa68212c2c2dc3c3078a2b925ddcd65074a2eeac2acfe722360c9c86858538d5225f42db5389a7121004a59c40322094e2674883fd1d1519562a980f50caa115a7cac2c90f4904f634b824102793db6ac88aa0827b102c09e4f639df637a41fa8ef900063db40c88f629edf52cc9c48d1480db0ffc1fc9102809b01340368f949edb3db41fa8f6eb0a31124532584b89161af42c54815ae7a2052b67c5f90ac6162a75fc5f30c3a3b02713d7b90c2a5e3a320c6050c81380eb678ebf1c06389ac20c05f07a960e673a83f31ce560b6c168e790802436ac16c40307fa39cac11c01f07dd5fbe31a85eaafab4ad42d187f691eb3abc47a8eb6aeb3462cba7c5eb0bda02348f1574d87a227daba3c58713ed018621e8060a827504c8375717a10e3c5c14790baad7f10041fd911cad335a6473c83f71ce95a661fd840321c132de65b8cf10972335a854d0a92d31580614c96009ccf467c4fb4e5d9cce39b42e78e5cad335a6473c50c3a1863ea2b4cce7307e239d2854d0a907fe0fe486b50a9a1524382b3ace8b07e23a32b1fc0d703d1) (ReplayFast.packedGroup 6 0x37ce07593569bdf37b46f9825b1bdd4de6117937883bf106c9f1808d1fa609dc0ef80caaf9b193414c978eaf0f09f414a5735ae6a161c2dc93df0b7e105c20d886b06ae5e1c3259778af0f16fcb9488e11c1e620ab9ac5f92e6a46140bc53238afe5e1cbe68031031602f49ce988326460a32c41c5f91c9e09f432682aaaf9b4d4c20e5787a3d6105aa99c22f045a3452275c4f909d6620c2a754f9af9a25d2973c5f922fa162c8f493590cb145f695892b30cb14596072939c9d3f01a404284392451377e15a825b1bbd1cfe0fe873f04b64b9a74dd59d2a662d341108ad89a1b318c50081e31a19340634185031a0253e4bc34e3b86d6089452d4d03a63e45f2680c6830a064f8a677c36b22c92ff674d8e9f099e38ea545cd0317fa09045454cdd9a02337467758e9893e209ac73c37313754eae9df8679001921369d5884caabb15648ba955d0f8163961e19019204215eac71c183287e19bc1b358e187921f2ac6fc467079a0f3c78258dd84ba096c74c935921f9636e09681f326c5128e251849f2345631e971920e9c43168c1f64e1d894a502270dd2512345340666e8d0092af38844ab8e1b04b6621c24d8e1c9c37399424d8e1a92af24a4130825f12ad3f160e781d128fd3ee606498da95fb2bf417982e915a12bf657e82e5185d3886c63849b1f723f1471058db817a0c22be4c27705590a8e1518302af871a746b34ea59d4a0fdc7534a81af86286452882ed15015f0ebe497c3187d6366a1d98c707e63a2ac6bd421082e63568268418b1a748dc22a498f8482263ac68d7b926be0a9aba5d74b06c561b6a108416af2f03bcbcb55c5b0da062cae258cf817e1152c66c9f70d6a59c2c65c2cb239d63261fb8e90b18f621c84e57c985e65f22c62c9b72f5e473a77dcde91dda0fe477d578d80c601a474c4aef95de111c2248b1695df5e3457751c9862e472258ec5f531752a5654a82e516392a5650f82ed15295fae25c8c8e8ad309e42b455d1afd655b2805cd7502d53bbe77c8efb07e23bb6777900b1dde3bb47b343318bfa3a1c1298331017e543247ad5d111ea0fe41ff9144b18717f42b1822d0b15630633b949722d55a86b50950cb15f468cc57555989fe55648b583cd091562fe27f8552b17b3d1422d91b8822b0c5c08a52838ab64a0a817c55b205d62ee2af97eeb173017c68a53afa75e5e92b25c25324a2043aa48ca5f06de2602821c11914e9264e57f8119132540f628384b29c8b0bcc1728ab896ef119c5bb8de288cb52442328223155d0fd6821903d07ea39127adc50302623d6cbf9448f87aa123a2d7c5af27d555be224968e9fbf3f7cb255239862662acab74c6da47224ea4cec99d17492ede636836b176d5d46ba88c30b16f31dc1b58bc0ab0f32c41e48cda990f0f0c6434c818ae20f0c640515fa2be561c68c58af84263282c55c313070e242a014c3830051629e64783e31949629694f83aab13703d406555478d0e551a8bec31322f956762b8959cb0e352ec1d553a58be661c2239c0092e9d00d613d8034822b11cc08a416ba74a05aac4cc2792c5962461e283c3181d07c6281812d03e1623633796da8c6f032431b4d978116365ac41c0f11dd161ce0bf8366b05304ac68a403589fa060401a4b3ba94e2ceac12c5710b95604611283aaa94f00cca535769aed24c72bead4e702d55ef6acf86010c0e5e2ca754997965a0dbc4cb574984fa519cba4866f30d55dfe13e986aaed30a049a756238ae25f3a62ec27d2f1618a4c3549fd98ba0dbc4fe554b8062062a4edcd5713b60dac4ed801701470dbc05149dbac460dcc00b89db2c460c4410c8b572b0a552c8ec8b4eae3f1804bc5562393b60c4410c801713a256144e491d92b3d276e188821913b6479ab10c407218952c61b789d68ecb0c643b254858cee62aa93ac24117510c46188824f290a093c18894b08dc7187c91843119aae0c441b5836f30220c4493a86e286230c442609714828b143c0a24311862249d6acf962124ea08d442094990d0e1d9c1dc83c91aca520aa30c38f30fe5184a1344838792120a93ac313066e242c93a8868ac43355c00b959f0bee21a413e82bd05ba520c1e480c729d66094c14824b293218042c794c0ac3b13348da560b8be6400cbdc9882aba70ddcbbc55038b5a540cb1c55cb974e13145be55bd8c023b02ac4c5572ba554a60778456a8db1a8cc4653f18aae5dfa2ebc67f0bad1d962b6876484871a5c12148298062572a2b4c569105149de341960a9a9b12546a641ed8a0207b230ec61d24ed4d169a2961c93f71a0c05a44a9858a27ea01ac4a900693c260ae8f08a4eb039c93a515b8a3e456a9e5c27d200a54a215ec27d057a6264c39801b003e412c9a986792a424efa9a9c417001909163ec8244a36f0894bb4517f8d1a2fba717c6831c5d3c3e341850307b53b0e1bb86012ef1174630285d09c5f17dc9f84e138c0e40624edc81b07865da2122c3c90489213e1e28b5890470f242bd47c7a3d205842494783842217aa254c089011a13ca141ca2106e228e2127c9db236e093c2dc8d5f0506157403883cd292e51b4c53432980b20aba141d1b70aba093c03885fd237a276c35585b90d021ac4189941126725c7cc038059066e0ab4157827522860c2405e82832bb20ca42549317196512a618986ab0aba1a04427814902cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39c20ccd3571ce10576a7687050eae0664738815d21960174a7681b51f5a1404447d2bd2bd2115a382c1f329d906660ae95c9219505760cc80cf01a20574738419983323f1c200953883cf46d425541998332125424d90cd29da01140c68537111e0254382873d03ce07cc82b488f8846223a0ccc045031a066438283f325ee025486690d10846433c76f91b529da06d46d7904d08ad06660c694ed0a6e46a439e8a6f03ce405c0cc9056ac1f18e432b864b217a435415c922cabc70ac4065434386864b820cdd0cb03364b22aebc5bf08a5572602e81b5231d53b6a76957baaf643420cdc1b5033555ee0da83fd0806432c738805d231d54e60a98e7087d74d449f283eaa9db06d422a415d82ba415a59dcf511675507e2669184911f4ad486741b5836a43446d7840307fa0fdc73890cb219a03b407180eb074a042c85e8f1720ae467c86a863b0a7e125415c888f21a6507c0de882729da12840328fc6911f06d486884031ce203b485e83f7219a0ff4865810b21aa0ae421b83a5233e125407590570a7e038c78b807f0c76033405e93511f8e01940dc844f24164b642108f7b111e433aa0fc1b521a20ff486584031ce2014c1fb90cd074a507aa76c1b521a210d403f80cd089e54e421084cd236a433a905c19724165dd2a0fc0b925b506d60da90d501de39c49a5c40107f6432c08590cc911f06340c89017020a223a0dac1b5219603bc964c4011ce106d60778e71036a3eb61fd90cc836b4a0424a83a507d2460c07a90bd057203bc73880e91e2e00e403f80f320ae36bc96493511f8e4d2c21e90cf230a06d42668519202e114c7d685b92b6a3dea9a5c1b9092a0e9406680b923e221bca1e80f9094662e2964c0ef1ce203cc82b849501ea42f415c806301d23c5c03f80cd017a434c29d8443037a4b64a9c818d03221334c4490169a27060c7a940358bee0abc964809d006932766f38c9d1a2518d631a988b0c61496eb9f950c990719e413983591905402e0748d7c9d9b09d41554a25a31654320c4c1892e8126fe2bc87b9137d25c634886052bc516868c2845725c60f44bdf941f27a10c1e06b92d885af154416b81571d4a024460682d70a96279435b85a10bc6488c33885010d7a1714805858a85af303435b85a11d4a02442a596490cea18bc35e867105ae25c42f182cd2efe0c1a16bc62f05ae45a4bf74971981a1adc2d086710a96140435e80910aa22894a1e85c50b162d441578970944b28944f2946d13ed30362a8854b0d7a14040b18a251d9a496c4fb8b511819289651285509d9b2794ba64ea593ca152c2a88a250a0246540b186bd13ee496c5a883d1181b161c7664abb8d2e1a3c6064861a6963a92048c54b0a02024418889e528da15440fb85510a961af428080910622373c4f28abb311e38844a98033003e168c430864d04625a84849d8970e1d2aee00c802d07a6254cc47409193ca15440488abb1b9e424ca36c58707a1424e512988e9577152c28094e08123152c280809115765382209d4e70826229255dc5510a96289432689e507a213e428086bd13ee03ac707918f055e61840b1801d0032006c12386b70cea5712512ce2112a63a3c34f84711327056425740918b7e279484985b92e0e152c28086bd0aa21934a368b511aea460c6f982af23de53b44c98a3f135a2aecc43809107ee0fec6fd4993932629d44c08a252d05264e8f7988704425a641fb899304b63e32a76ca6916d20884578546d8aa227942a586bd0a0213e4849864d02f2162c33c856112a627dc0758e0f231e0abc00d95c48f1b1c141b8937085130e7c21182890f1a02529bdd37b07f60fdc72c537ba0fa100c72a534b88064a8e1fd9138a46f1254296c4cd0a5932966528cad299a32c2733c9931575342ebf38d0b2fca572455d4d0b952e5f9458f4cf78d6258d4b0f4ce383ba379a64bc6812c1d317635b869d0b892e5628189a89623118c28793349347009c4d14a95a7aa009c9e54a7f8b7e5ca23b7c0172bae044a316d4a726a513b646e862d0b7613b4235846d08ce11a433d8677162229fcba581cb03164c545ca97a10edd2a2654a8a8894ff4dec0b1846708d6467c31685bd09da16ec58884690cee114c4fb925b0772631c8f78c5d097a29fc9a98629262a567a53fc6012eb65d740fc8151054e09ac53f971298bb4dec2dd846708d6467c2de862d08a6058c4fb98c724b618042768b1108d219ec91b8c5d2e960a9c0b8826b19c6337464b8cf722f6342a671c5bb0c5a119c235919f0b7a114c9bd923702c6496c4fb98c7054e09ac2768b110cf631741dc86011cce5464671523782c608cc08f91ee9ccf16f4316846708d6467c30084ed0b762c44236975b2eba053c0fc95f502a20f54029805f24b61694153826b12ae4a8a588c5bd08d611b423384690cf619dc3418fc5232a51ac0a7816307125f0c8c68b110c0216949a58627262a399c7a283b906ce631c13591ef246e12f44ab8a8d254754645475237aaea29fea8c83ab044a29fa8f7d81d08060fdc7324b119f8a51aca76956d2f7247bc91b82a728da55ea316c4ed03de07dc588862d01960e24b364b1188ce11a49518b109f9f0a9cacf4b118b7a48f44f24a8998c6295c1748ad890732c441728a8889db16ec41c8fcf09d920e62de8019005608dc6af93ad003200ac11b8d5f1071) (ReplayFast.packedGroup 6 0xda23c9c7f70c961fdcc268793270a091a3c9c451017a1a042fc96db0abe003490287f70bde0a043d185bf0dc661349a393e30f2603dc3d283572d961f2430b97fd06c620dc33a97e1049e564a3e4c01b00624e0c5d047a58ce611c403c93688f471a042fc96db0dc6157cc2683130d5a19f4b30931726a616e4902980d0bde1fdc1408e870c961934683926907064f8c3c980f700a601442c547938a8a02423c8ceed07fa3be23c7c68120991e36aaf97a30f9d1c76bf18a291422089c523429185222a64590822117611c6e493870b823e078c74d434b8696043a384c5fb030613f4a3395d90cde011ca4f969f2c2a4714a7e86588e0b060c30285ad2d8a09ac20386fda3ea0d9a37bc08f1a9d1baebc583aa8dc3505cbc546ddae7a14ca288cb3d048228f2063c0c72a8a2d4cbe796930bfa5f3c34096db0a2116262af800d045a08bcc2784151a29031ea6080c723aa2e22063c0c7097e2e8a063d6d70b122eb406384ff0d0623048ea8b7713b51626b6b824f09fe1a0c6b285890d7d031e27f88c1018e093cb6b8d65079a5a441169692818f2ed427f8bad018e0ee4ae794c08a230dbc4d54491845a5562211c3772861103e1208006879719dc2c08490873f1a249bb859483cf60340f3415782ae2a72170c09d05550b16bc08ea0851308bc64b423b96e2309a10fc4fd1a25087630182f31e29086e2009183213507fe9d6959e83a728c41118aac833338cc807825f2021063e12b86a30f4905963448aba82af181c3028a9a82731094534824117c1048e53b8cd517dd02861b58a32800f02848658007259102860cc8007036a1bf422a40078f1a432c14491e9000d00567e19220800f001c82b8157219606d49119087245a02847bd80fb00ca120444790cf073e01240039057010a108c0b283cb031e005437086e50dd61c8438d979b0246434c1128138831f223c867839f084602847bd8481009205941e580fb000e415c10f821d02461c5438e871f0dd65e6cb07919321a505960508f7b01f60194240888f219e0e7c024800720ae02143c9878f0f221bac38f86dd0e365e6c09190d3043604e6b079192823b3eb47384007800e066206fc42311b1001e44790cf023a432c00380a11ef606d409c90170112037c0e980cb319e0474865888f219e02847bd80070272405c2008e7101be059426694e703c208ea0b2c0a11ef6223c8678007023a432c09c901708761004738839f036a36bc06f818f0a221f243d18164831f36bc24a8497281243348cf83ed075e54ba0b2c40f0846378209cc0fd031e133c77092d502e904760f080a1023a47a40b2411d823a47a47388139202e02240e98063111e433c003843b037a02140da853b2bc60c1a09cce7101ae02847bd8063023a223c8678007087606f404284cf0dee05d49008709016e1cdc15881e505c2499485e411d81423dec0c6819727023c5a003d0d3111e433c0038439219a10f486a80df094a388206fc0a103c205a2003d0d303c2001c94590d0800f001c86a934b1ce2037c8f490ca81bf001c86a934b1ce2434c1f990cd25ba388478b8495094a04747e3400781423dec06f8f17032e034400390cb03fe432416281bb21a6223c8678085027239c403183fb245243346ce93511f8d04e606f8f17033202847bd80d1000e432c0ff90c9058a06ec86981e1111e433c042816926a24334034870b0e024ac46bd937081bf001c86581ff21920b1486981e1014206d46d79261219a01a406f90d12e1e04e48c3845481bf06ec44790cf010a06d406f853f25b206349bf4007911e433c0508f7b090210047388705000e48b42118fe88e0b223c867808503fe43240dd82c5080239c40508f7b25ba3c5c06884231ba21c2a0ffc1e1014205bc0508f7b0e0a432c24090d3111e433c0da81ff21aa3f2c95b8f170112108c7f480fd202d07fe0508f7b0e0a432c02490d303ba06d40cc8de72176078444790cf057e07fc9548089010e405c0d588371e2e20d4211882a83ff223c86790bb0b9e02847bd81b51b5e42f4958908703fe4bd46f0cf1708aa378422b470583321c1486981dd036a379c85d888f219e02140508f7b01ae0fec9a590cd21aa4a049a882bf092a5ad47e3528b81420ff41fb90cb219a49869a88168a45b4b7478b4de19c1e2424b824a63899a10724a6c0fd031e5194955488f929a02840da8daf0332223c86583f3219a0eb48da845731aa11524a6ce71129a06d422a8e71036a298c37ec6fd08ad298e20090ca8dfb39c46f09087036a18e432b864b217a50f486a80d9057201ec37e86eb245a0be478b828514c537862c3805f01420f446de92e32ce9317662e85ca9af7023cb8b9087052642f41638285033206d49304a7b88aa29be27f83d0929b100c8684199a1a206641fe90ca833343440da84030331055e0ab8fc68f1b06d49ab4717894a4ad208ec0a11ef603ec0cb80412eea1c848d487170f1a0472447c3a700a62532413c0dd25150a261fe90d083374fbc0a640a18142066a0d2cd7b14f50426082923a8143028486683f707f61c1486840a1834a122405081091bc1069614490d1034a29ba144c1a507ee43320d2d57b00ba06d44474109874a04240838daf104d05760c88288814353b40ae8f17014206943ab40a182ba3c5c02a94ed036a36bc050890908ad29be7d68705a3d2)) (q (ReplayFast.packedGroup 6 0x4cf203dc0631d0e43d46908e770e7a1be4b1f807b072a42cc8f6913682bb018c29b80851eda098412f815d217243948f682d33101057615c938704fe0c1a022c091036a195c06b80090836037c1e985b90b7e047429b8e551d6e3ae47598e8d03860ae4042815d2b22173c7408e87315239d42c380671d524b640c6804482bb021475b89671a0a335c96c84cf0972063471f810999be539c25940d781ae395406e8e8c81bf047404880df02120574325865704e205b406bc0d901ae4192138c2710876110c8a94271a2a210f48ac416d8d02093c084815d066a195c06f80630b720474048853702da09c483f90e3221647b489d81bb072a35cc39b963e82db1a04127810902ba0cd406f8537012204742c3864b0cae05b401f8009057e070c83f81bb037244ac89d8ff70676005a19ac07f010a02047a0903f2d3a5fec0d182a4838702442fc8681037a070c0e390071f625b6ca7342bf8a264d82138c53701220474127858701be04240ae864b0cae05b42bf81b507a616e42df8681057e3a1c97582b32e525a74138833f066a0d0433e89a702cd0afe01f806321be416c86090e5010a06f415c9387060e47c439b818d2c7e5a7417293651e3505b60319141228a440c83a9147010a10ec06e81bd05724e1c1838737031a58fcb4e83951e7644cc88e803924a6144c86b415d8212037c031824f0b0e047404885f90c7249cc0b6815d2e5e19646879291057e450488190d720ea021412f82b5037a204c8f98f3b050a559a15fcd0f2e5e00fc15f83ff2212453c83e825f056a02140de91f0857f0ffc870415d81be093c2c385b900121934b008a7102ba37f487083ff21ad0576048824f0b0e037c457811d02da06f40ae416da28a0ffc8aa415d8122037c1278587115e037c03185370212093c0b680092c023b4c08e864d02ba0c1c0488e6f0faa09fe39b836f2c7d0576219972f22a9042608e80090519037e004841b012206d472a811d1d6e06f412785871d5216e400486390a6e3acc13f808501be195c326960102da29c475a8eb91d0237dc6fc8e7501aa0afc22740df836a3a3412781b51d66024472a80dd01bd01160de969d0089037e04881b51caa047475b81bd0b0e3aa41e985370aa215342288501273a01166fb804501be057470681091c7d09c679891272f1a41ac89590ef21fa447421d81bd04e10f4e08e809106510cf61b98b98866728244f9840b13bd0ca627f854c836b047404881b52562154209cc139176d06d62df81b50c964b9cb9485f9230219e400d801d0cae4b7400482af2b8906d608e80910aa104e609c8006823b047429180090b7218dc2fc8681036a1e3a169d081072a44f208ec2d3023a14d20dac3330c8d047619e83330bf22a7c194865926561a042fc8009023a0b4c19e85bf0b7219640da86d10d9a189448493472c960d4e1898352836b141c00b83572f5e2edc0da8a8b268e568465b902f0d5d0cf62df952b2bd21404004811d0a0e005ca268995049e57a428095670a860b4c19980910d02148cadd86a701964e0c8f58edd17560cf407b42d38666158428f8521001217e454f82d30b7248ca169c521153e5d142fc86810196543435f82d30a861962199c5f90d02006401680b9231e4d1c8c383d30b7246844fb411d8b7e0ccc061802b0182151429a85b904a600b48cf80b90032463c00495a506ae005c473811d12c6090443945458a8a0cca3c7d1870cb115162dc85bf0c02147cb9480090bf21e3c00b93470a891e3e4b1896f0c1625a2357d7eb19090cce1998647867a16fc30bd72929c115162dc80910bf220a40a498930c2e4b9c0b3433d8012093cb0080910d024acc19e8909153e076c0b387ad002d0cf62dc824f23d6468495986572e8d0cce30085f90cb20ca62a195e883df13ac8f591a0812317e419495e90a92151404886590012580428084f90afe16fc323835703de1abc3408333067a3b241b34647abd214042df864729c11abe1b0836506365ff2323c0090652373caf4850109f215242fc854501221964b0080170f5a0c4cbea83668ac316fc2a7d7292b3d113e033844e865316fc19444eba342460c2754329849e0ca2275c3b10b150ca60f994e0841b15842c541df98e6313c6208145183d00260ef820d00be16e4028800907da623c0ef801f0d021fdc8268416841b16fc127972906ea077c106855f0bf208bc194858a83bf077c106918f23023a4c340800909d64134b9144eb83be46042af809125cd077e10685f903be57a4256c5490a8a024432c41dfabd208342af85f90a0213e4256978f0fee196415d91852f22105c2a181df309a16e400483ed0b7e13aca308357026d13ae2df85b900126134340838306b21abcc6b41df8bf246142c5868123d64c8c0ef9734895b13fc27c85010b7200241f6861f0c96024429a81db02ce35d40a68369b11e61da13fceb708763aca106d7030d024134106400980125c0c2af85f900125cfcc26827f27da061cc4d84ea84ff0024106c55f0bf2105c8c2886b2f9a162a004c6810bf25b6c3c980090f1e105c00f886b013e620a004c0090b721e4c9ef86810bf25b6c22882bb041a105c8c2886b3106383cc47420d89f214642a740098f2660340fb85b927be157cc2685f900124e6cbc7865910d609fc966928f0959002631085e500123ba4106928f0c8e) (q (ReplayFast.packedGroup 6 0x2d2c179844906790ef61218b9f08520eac1758ba316be2d2c9218ba5002e0d045ce83bd146a208417986f1302510a65a5954d16be10a411d8433173a0f241218b9f0aca490c1758ba316964e6c0068601080e28d4179863f1fba200c10c87ab2c260cda219c027248510a6787924287a75944a80971f07550e4e403950085d70bac24e961e85d7090c2de8b9e848716345a58243174e0bac5d28a5d103245bc1c98b352a024b1c30085072486005c2fb827d1c9e4e6c5ce867713b64ecc8d74393a4860e4c5d185fb0b1a0bac1218ba514ba206c3f78ba7169610a41d583d322e2180492188b1062609f4727939b277e2e7433b866b0ce2561410c82ad2a9a05fc04e91f68853156c30585d322e209ac9ff43938b1a0bac1218ba514ba20648b7881b0fde2e9ca4983d30626501c1d542eb84862e9c2c68b4b05d62e8c2148d8729262cd41e983130756501c3f78803072605b2214c8310de20bac5d18243174e384c5af42eb85d62d2c227843287a7490c1bb977c85d72d2caa68b4b166a090c5d38a3502060eac24e823b0b7e2e741e292430bf65eb403d827d0c0246ba121c3d308522e8c9218b5f0486187c2df8a35173a0bac5c092cb254d0bae2ab92470fae1f8c42988dd1669090e2758b350756156c5af83d30d3610a45d188b10a262e7492387d70f7a1de43f187ed048628d46d98853048218043068b81239e55b496596b106ee5d545c782eb019a5dc4b2a451388522e8c2df83d2886708ec25c843289d723741e9c42917462d2c5d2868909d608ec359881b0fb22d7c3a48b9d07a65534af484fd0a2611845c743d3974a163400b971907a5144e92193db09fa2e3c5af8513004e0eaa289c7bf2bb645d2275c429174612765a5844fa4862584aa64429a486113c5ce8b5f0aae11241e18e4b2f4e1f7c3ec86010c061ec440183ab0c8a17dc13e82dd0bda35f4203808f0851113e9218b4b16be112422780272a99113e92183ab0ab6180ca68840b171e56bca5444438d3648e2218c6970c0e10c2219c6ed170110c61bc8fde87a72cd451a8357081d0ef6458855d0d021ac4359868b17025be4127953307ce6004b0f434196be0cfc3008605174e0d041bdc387239d0d065d28cf72a990cfe2ac97a6867b2d2caa6924316be0cfca9b95d931560e1c94c95d5284e141c0b883ab171e09ac19e433fa48628d434d8639166a191440188050fb21d443f3833f173e4584b45821907560cdc43491b327450cfe5af924323b20eac84f85bb2e210cf6300917a866b0bf47664307a7b25cca169c4e9308d0afe2c489a285672cac551427f85d20bb45304271844a15ec7ea832283bf0bccc0941c392761f6440187d722de181ca49879d299a361c1bd863e836b08949fa41938c0e163a0b6ce830c7d0576b798ca31c6e05740b681931f4e50b20b6d1fb0a3613e40b691c0832705748fd851b09f21b5c0b6c673051a13ba0aec15d0a3605b4a3f85c282db3e9c28d84f902da34d42a5416d82ba146cab685c082bb146c27c884d0012146c0ae956d0b910576004868109f2177427c93db0a365dac31580172a5501165cc8045171504f6c3f9294808b01145b4411d8e1a45e2084c9f727de4f947fe40df8c0e5624b23863c81af13fc4d44091ae7e4e8a03dc86327ee24ea036d6472d150116b9983aa80131a042fc953f00125d14420974500f6093c02283d3023a0244004855108a2195c03683dd01be035c00b831306c6539c25983732a69037e01580191fad035e1c1801680db01ec06b806d0012005a036d74500f6093c2c380450b7206d408e80912a621a9c8f686d30c9a192c03483dd0a6e01b482a88e111ea42a4c0582b5067610fc0de895b1c064b6424e884a81af01ec1e985b90b7e5ca406b89d313ce278478189ea81af131c03dc3d30b7216fc08e809100122edc06b972901be28244ef89e913e60ccc1e095630fea1ec403d40df801216fc06b85b907a62edc06f8109132205746618a75027a2fb20aec3c1067a182c2ad840b2ac65a1c0ae87f50326549a084c0090b7e16e402280d7023a04220aec40b2c4e0ef4ab14109976e0f7408483e32c1233c2084cbb707ba156c305836f2c12077a081c60b077e5e8ca8040df87a616fc6428c9508c216e45db80d7001232a4305855b14d21a3c5b480df17c2090418790e681bf16fc02285b9314e0f7408e960881af035c2df9729141a0dcc5e240d78b7e06d408e80910aa2192c36986d924621a9c1ab810280f755cc2228550808b01142dc83d30b7e06d408e80910bf20fb427591a1006211c4b9493b706ae48ec0b74045823a0024022841b04e2192c2d8972f08624552022c11d012201143258550808b0244022811d0aa101162df85b901be0f4c08e8091001214dc20d8657008a01ec883910b20ca3db40e180d71d0e24a42c3936081af0214886910b00c60acc87683070b9e06346828cd7099e12e4084902a80f701140318091036a195c06b80090836037c2dc85bf023a18e403d907b20fe42040428f6d03860ae4130825f0e22414482d87cd23da3a1c83890610d86349a03dc0450012106c06f85b90b7e047403d91511eda098412f90b721c647b489d8395310101ee0228063012206d432b80d70012106c1e985bf01be16e45db8537038605748a982b900f6437c12f8a7510e22a8425c80b70c16) (ReplayFast.packedGroup 6 0x14ac3cc91951fc61a942b084670d0613ac5d9820b2c1a1b544f08601019a063c9e3845b02aa0d94258826b22e6168c318815f02c218e42df82ff0c965f5c9c4982d060a08a412d825f1cd20ff47314229856a0a1417c87690e8208a41cb8974860b29a41fe882a84530a1442983052a32472c1e381fd0a4208a2182ca5703c62a320c7caa10d4a082c36a86012c1a1e642758bb313c2144435e8aa3232a3f8c2b084670d060ee408591ad29ce05640ad8a9d06ca51dc0c7920f04d6637c182937b07420bfc35743a18ac21a0c2338aa10d4a1e642758bb30a22122410586d50216063c8ca960d13c23f8c55191ad02b6539ca3b98df0d7a2a7490783052d322184160815926f606ec8f7836504d60ee4066860108361254318858d0d5e4e8c77d94f904ba0e844ea8d0d044a26aa1d0c87f1d763ad43cb83a108720f92357c6af10a65464aba46afa3de5a6412d825d319262a2105caa10a221af43528abb0b7e21e4357820a95772aec105c20b278d2aee5508aa30ac24714352879909d62ecc28886bd0a56119c6de98c7265e2aec54782ff2f812aee55084eb29823f8c550845315461a943cc84eb1766119c6de932f0a565efc0c58683232a631c28884890ac2471435e847b031e601c2e28abb235a5a648f7985302b200dc02c937b1df62754a7c825d1c2225347214abb894a46940b38359231a5a82288d3db1351082e2b0868308ce2a84352879909d62ecc8ca81550962063c0b0812f2fee045c55d821926fa082c93b830d06b23f8c55085bf154615848e285bb0f32106c595845304860eac59a844d0a2260b259ace85305a144459a860329d52cd6200914c96570c8c3b986f129822cac42080a929d52cae226844913aa0dbc60a4abb88ce122c35e889f194262d41ac83b10bad2a8e8ca86a508ce191c2578155278d2a865508561002d2a868ea94e094d329a47294a9d8d4a119c00e802f006657e418c848f300a4eec27d976695334d3caa58364951f17ec54f82ae9517497415748e7a9c221ce4ed95748adb21cc20788e682730d5c09c427b806617dc2b6827b082d29dec0f8d1493e743ac4f98d1493f756ac11b45618ac229dc18989fb30020f9c35684670d06468c7a8930b1ac262d24fdd8010d0650d48d0456193f647540a483130d5a119c34193c7091604bc35e889f194215841098d3693f760040a48a770626119c97197bf1b7a0e946f18d371a2a468435e89fb00b2014c93482af121e059a53bc31331264c9240acfdb249a633c40a4417882e17ba182c3051b3529c606c82b52362377a534c4031055260652f898103c62a4a52ed0fd222e0e548354a4994921494a9b4a49949256942dc8efd2b76161c52e93db263254442824a5d949206146aa91852ef52926add85b914920c4c52e4a6184ba42ba52ec38724d129261298e472d9d291e9329610947b62640a84a358926014c7cd4a1d83a2032a506d5171a9a33d2504cebd21d2097c88849f38412081ca9091ba93d75ee49af82a88d3309e41b046958d2a1a6452448f591ea28c24f4c1b92415279e112822115d52786baa947e8a2314445da4795a2d24bec3ca49df88de45b24e9c467278e460c25849bf8b0a4f7411949a79f020ff47be4991844a0f2419187730eea1f744df497f9cda39a431d8e5e92c715942d191b50bd1074e4b181d31705258e11289628e4f0c3c34b87790fc65604197859708ba04d43934967855e01445b248f586e625e2457d83908020fec86b48a99152451c1fd8eb091530fcc2008eb890ff3ad474f8eba8ecf243c43f41ed92ce23d400b876702ba1a9c1c783132bb257fcc5e812d03d91d9e260896711ea13fc4b7868723ce206c40c87d92fd222bcb8987672be23ea41dc831d27ca4fbcafa8ecf1152585c2359802915f5fa48f388210de223d400496e9115e181480c8d5692df5c24621496986d62dca4b3d53506d65b424b1c2211601256e236846b2a66093a47accef2d3522c635395d9070e5754a9b81d72a361b52457d1e710422064378916f1e49223e99580cb0daa0b2c32c4871833238e412d8e3490d70ba41798adc90a7296c4bf81e3151d213616698ca909758541b0483785e60b9458b4835ac862872415ce59080241da414c51f2462192c606482784b6398a312c5fb017e5dac17e86250cb2150c22a481386e2090a403c55f211662ec2f1925a8fab1af4acd46fd83061bf23e4cfa907551ed66328bae8f5b4d84a3747a58b564baa3d1c50122cd1e4e9b790212cc51e3e179965e8db34d8474646cd86e628aa1d3c5031f0a060c1d384191ea65962357c57d31bd191ea7a810b2ad918de3369736857f613415f462b8376209a306c5f72f910c5e97598d082830c5c0a045dd925e4e920bbc0f302ed176e083923a8b83031c5e0403d807a1ed22d8c52324f91586238985e8a8b15942ed452186d652da28dce8f0a2723742a9854d2e1a4604a4e801b03b6053a275c503266e4d0c2c18b94893b102cbaf920d2971113e0d18d7c886733ec60144298ab63e821dec58d0b890d062fb86f10f5e1f7492383c30aaa4bba19ec5590c0a5e9a0e1c07b0385090e51a8243173a10a41d582eb17460cf45d3860516960bcc1a0863f166a20048b7965084872d2c19e842905d62e8c1d58ba704862e7c51a82f32cbe16ec5d2433d946a0ef41758ba316be)))) (q (q (ReplayFast.packedGroup 6 0x2d40f645b386d602ba03cc079015d02d6361881b0002005c353814906260e1c9348781016a201c29295950b6653ca403c7bf0f4702bc1b5830a816b1a0cc00846701691b0e00080af002e1ac4359868903da22dc31683130d865f2cb7546c3800213244a5462d8002005c11a81ec8bab25249c589328a7b021403f93ce89bb137414644d78ab61762185c081010a0c2a114c7bf0f56021403f84d7128a057411444d7810202149c584d708c624b40c78938845308a44a744778c5e10b613e8806861722849c588aa84534e4448e40af912e5114057822883470004042808329b102be18581a3122200040428083085a206c40c87ef22de11dc48a85d5121a5df41bb9171292602ba23bc42d10361fbc3df830b03462444000807d0102021418998ab2baa4a64486876f04f223f49ca88b72716241447898c1282110b6000830b00fa479c35989150d1623dc3d1856112021314478430b912e5114000801706162414013837310850c2e00088cd0d1a005c040808513b61acc40d87bf043e23f49c584d711e2118c8ea88f6834700040d188430616225c216801706e221f44b08477122a1b8cb68447780021b04185842d002e068c42185012e9110b644b830b0346210c280807d085a17cc1b8887d07b662340238d7d1216026c1c1442d912e0c2c00489050a6e068c4218001010202144868371272a21f43f887f512c220743e288f123ce4e2c41e430b9202068c421830b000213140f691d511e10d1e7d493d727290c2e48081a3108600041858905106a13ac43e83131c0a087c485891511fa0ddca55430b912e068c421802728890bde37688b0833b576426f9536800300040ce82299086068e1b98896833b00041b58438815f5c7c45b400180022314000836b1225000643f8000814f21ec1b8889080174464836839521fd0006000800b00f30db4a22887680170004a2288968003000403f8085015e020c790827904fa0d1c1ae835f02f609d4005807d014e46740ce85310cfe51ac8e793d5019608a4b8d85bb0b46114c98d80792e99067603f808501063c8413c834706ba05ec13a807d30ae06840ce853128d6473cb719319046e0144c4240a7815e021403f800101063c841a3835d28fe029a057c0af04fa002c20d40af801600045de817b034602bc20d41a386b619fc20d986d1afa1a8434d96c0815f0cdc0139779282a18b2053c00100fe02141a380831e420d7479b817b04fa002c03e8531014e3d1cc2b8a9f135606747958f0b072a23f42858900814f01fc04280831e4251ec2988f491e8e1b0c29e896c8017000403e808100fe020c27e8183035e3bcc13a931480030c2c0d1809b013a0a1433f80a700160004057807d0102021404195d90f52214c20d9023053e0a7414d842d24de404c2dd902d0ae240248b4901b04b608ac3a08769072e0bda216c07d0cfe068c1858853085a11da429c09b09fa2e1ca1f829f06ca0e24065442d80fa027404d87a90cfe020404280830836408c14f934324de10b23d4d3bf04fa0c6c1b2838b027910b604080850106106c8119009053640b41cb88eb11fa23c492c890c8617068c0408085061617ec4b097ad135616fc216891b123223ac48b93b50a161f0c3e287f310664e54963891d11a20c4c9df442d88ee0204042807f085a250411d938b07924f4a216c42d11fa0dac455442d8102021403f93b50a161f0c3e287af0fe620cc2169395079223c449692c7277e0c4c46a4477920a11ce1b588b28617068c23b830b08e614f6040808512aa2524491893f272e47543d494a5126511ce0d184770616026c04e847312020dac121447380fa02040418853277e17dc13e831b27c25d3c812836508e64adc800853d204d214e04289e1122e489c48e430b810202144a8891112da251c9da850b0f861f143f98833258e238c1899431277e0ddc1858e0910c111de0d1847710a6244448f896d088e237c1bb83792862238a46fc4fd27c2026c04e80810106409481b82d1202a236e0ee8ffe90a7027427e807d043e405476a940d0a0e29dc23a95a711b623ac48688531229236e46480850106236c48e88d10d260de4a4d48dba72e214c3d494ad11bd11de27e81a3013a0214041890112a2255423b821f202a50344a784e70c0a1754ad387f311b620c4a80447780fa13d423b847514ed2786040808500fe4e4442987a92e7225122a2c545001922fe488836b117d24fe040808500fe25b44a4893f27224e6492749ab922a23261b588c8852f026c04e817b02fe09f443486e12eb1068e0d1867f052e1afa4afc15d083521fe14b93e890c316ec45b4853810a01fc04193b9272120f647e891502ba240241ac9db002e59bc341850307b613ac4ed966f09922b5c563868d0d6620843788d01162e2bbc32282f3106920ae33b846908d64d4a409c4c704751e661b58b5a8f2f34042e546af898a090a288cd55254d004e23498490306004c7ad92da874f0e9c82544eb8992204a22dc5910e7d10e61b7883c87cb022c04680c31ed10f1e27f93db06090e861d295b4860b15848ea88e6857b1a4c4af418f831e17dc9a186830d4a119c0c782bd23460c1427d9267252e4d72182c18f0ac2079e13e85f70d4a4f2c8d7838b238a62240f393aa8453063c2fb856115464d0c6f5827d279647148d7420ba81e0aa20c7caa11546) (q (ReplayFast.packedGroup 6 0x2b4a43dd8ab2c2d21de8f38861197a21848f386b30d162e341b88b0703da38bc674486190c221be2b0831490c359bc437892110c121bec588861a3ce131cb5d4853845e093a427ce0503d9211e2268644908b1a04c4e400180024bb201ec0010079210e00092d889530004254483d8002235a41cc00110dd1fa600094488f470004a2c46e780021b9a3c1c00124391dae000876a8dcb000437240b7800202da39ac00124511c460008710856744842c390a684ff0acc13f8ae305e6289a380c5651d7d1b0e2e380090b9119962268c908cbb17dc8d7462d879208944c886630cca15e4a7884828c4b0024af4819d1161045608a8bb68b674bac4f54471b04e2eda232c69f08e212c2175c3c3109d01b6036976e859f142c2878bf084370bac232821b05d61b04025869b0ae246542de864d0ca6195c1198bf92412223c07691ef07da46849ef8829076217a40c2421b85d615c42d9862516922abc1198465059e28cc3f082e50eaa09a410d97dc8c4b0bacaa145e18d3619fc6d645b38d8216f402541d783aa075ca3f42eb8d82012c1759195105216cc360804b05d617542fd85710cfe519c2de84ff1fb20fb4ba68a9f0bb117567e285230aa10bae360804b0baa178431292a705d608941c5947f239e075c300836504d6472ca8242eb96fe12f4175462594f212f454245e18c4a178447f88ac8c4b0d548ca45e18d82175402585bd07da16cc2b88a9f0bf614bcbb5946b0cfe519c2ec89f72e9a5efcc6384891b7e0abc96881668bb34b744b345d58d82012c2d985fb0d3615c40c78fd930ae189428293152d4a223c54f809b12ce03da2d9c6c1009615c42d9817782ee5cf429185d882ef05dcc6785d508a91766325956c8bab03a407980f5017217ec547864b148e615c54591cf06ba3d9428241778bf61a6c33f86b71212114446e88290cae192c8e7956d1bce05dc2a185d5054e4b741c0809f2fea059a2ead30b22fa48ec6df81668b671b0402585fb0cfe063c325956d230e634a055c0ab0096135ea8a8b90815713645cd88dd0b760fb4c6280ab28d2135c21c85b32b3255fc5868371172516ce26c84d7087223745cd85bb0d361adc5998a4517f62b141f18221213a12e42c38be51d9e058436c44d791ba603c2ea88dd173616ecc62869b0d6e176426b8a330b662e4a2ecca53189209041f184b9184a13fc609844921c21f1c4578587315116ce1f1824105e64302055c5bb07da13641818fb9301e3d540558b7f06e627b2055cb9b0d361d9c05598bf11ba631425c85b314da2f9463e83e30482112487045d5af262f32055c0ab26b516ce5c9837313e111ce1b58b92809711cc5cb836b009511ce23985b32a122dba2d9c04b06d6012c2d98b9b009659ec2b885c523b20eac95f87d91006604c5ae404b88e62e6c5a495090972012c61a96bd09863112239c57108e617542ec92cf297d1766239836b173617540c78c35097a31122ead54308e71364a278b490ae2175412192cf08e517565a48a3305e619fc226836f0c8a268440185032bea0f6c3ec83b9314916ce1798a328b1320e4626453daa0a0eaa26cd513172d135e2fe86812db652fa253d1d9002d11ce1b789a08873599c50d8ad4877f09040da82250e690d1e9ef87f685170a2c149909486173c7c2f0828f21310b7e4518d6a83cb0eb41da85b6837b06f40cb893700820db49204093800206e407d97750ed61c8490d87010e76024c16f81e484531a6c50541c38d360dd20d1d043147d06266848a8d04822ffa08acbf5081e2a0a089cc29186622e461540b582fe0452057c27d03124efa053c3c927a658ea042c001038501fe743878304a901f69c98f8680f30efc3f287e90fde20c4a034001815e0db4000807910361acc34488b70d16479c03f807d111a22148ad84c9110d01f6042807f3156000403c881b00fa02ba042c085000201e440d8fcd23ce23a2042c00100f2206c7f988b700fe47647e680a680fb479c464407980f216cc03e80af00020214121843923aa12fc45340859c5e01fa041d2db1eba3452040c2bf094d01f6041807d016a021404087bf271601fc48b889b06e6087c42240b5815e0db4440407d816a01e404280810f7e020c9c5807d00fe00041278311043e250a03ec0af06d61efc03f807d1166162418540b58f5614f43df87a300fe02bc1b6836f1106087c4234083815e0dac450407f810601fc40d40838226068c05a800080ff1eac04181a3123a021403f84d88227068c00084eb129e044c44441a3810600049ca83470fe208643ed8311253e07b41dc82292aa2068a114c00101064e543f887db253e0ee400b881d03da479c3fa87c5010202143168d6523be17520d1c001015e0dac35788a08227000400b81ed098a158449640b5a3ce18b44b540838106352c0574083816a0004040808500fe020c3f887f5103a1ec43e291e70d66257432e868903da22dc49185b922ea25b44a49391138a2552041c0b5015e020c0d188c8810702bc04188b7117e16e42394083810a020ca2d40b58002005c1c385d9016a22dc361881b0fde0004057808309ae0db408982291111135e26b80850106516c4b244d78002005c0049531284e29249248601253a2104042808309ad176605a88b70d86206c3f78001002e021404189590ab60e1ca6785d8900f09e4c6040b58002) (ReplayFast.packedGroup 6 0xd4617806d022630c443088210de20c9447782351866064c2c7863d22e2513415b814b81c210d40e4814a832759e40548c2b006a30bc30086050719044e46e806c815358c401a8c2f0152180c61681130ef230a2054d63100da0c4c0c98c310d42079c619811318520bbc703882f10621f9c378832f015230b2197c55f092102a60f38c330d1e00d4617855b0b260fdc05442ef80da0c4c1bb890b185a0cbc15b82ee865f00d4617806d0626079cb2d8c3285df01b41928035185e079c619831306ee242c616855b06c209ac2e987f3106253340e4837f0f0e1fbc40188ef0c7a09c607084350e21064e0f38c3300da0c9401a8c2f11de21dc8b8882106ee1bc4189819315a2242c1b092f31859064ea7481c9032657b415b82ef086a052a0f3c1e718621a240f382711861079e2c6806d006a55c40f34271806a30bc45d834100da00d461798ab0ede30b2089c06d064a00d46178557168a09c461888610d125614949837110421bc4089839f0c7e18f40708ddf056a1c92089c11318662d1401a8c2f00da0dc45688603315630b2138c113186601b4138860106f509c60898c3300da00d4617858d149e1e4c0f3c44315a1044e01a8c2f0ae21634360827103ce044c5274271806a30bc34786071c0e531452741e7806a30bc30381e704e218f20f3c035185e181c0f3863f04e3200c3ec8b45298e293a0f3c435039201b419288ef056e03840a5d3670e2101b601a8c2f04e230ac0368c290aae052c61986070ef5052e1388c2b00da30a42068c3111362f22036c27118562f240368241149d01b66078271185600d4617806d1866384c40287e70efa2f2434b844927f6141c303814b0b2a1664611866307ba538c197406d806a30bc6078449081a30c41388c2b17922d1452798c504820dc4568806d1f6a15d4be381e718460fb41f19529315251b4457468daada5744805988a83cf05740f3939e8aeb103461885750a3e3a94918457584e230ac61183ed210501b601a8c2f04e230ac5a28bc9149e0dc4568823b00da1de4616440d881a15d4614440d84e230ac5e486970d66206c3ec989112750a563bc801684e32f2401a8c2f04e230c43468c0f0892103414a8341acd62b4214ac035185e0a54614827118622f243468c0f0d6620841a08016852b09c42ba8c3084e3293c01a8c2f052a08ec22685bb18522f24a418b45061e0894607845307a26244c728d4f215e09c43009631011e529c08b978b08324f24616977722910a56b1885bb052a30cc527815d185247646168b45006a30bca6487df0f62303cc4897772c490a562dd8c290d3a19fc44b8c2d2cf217dcbdd88a10c5254fc2fb80350d825dfc13e867b0636082c7dc8294914316ec6148897185a5e2cb3c4897806a30bc2ac86050ef75e9c60745759122005a1c6d78b185900d6527877b185216fc01a8bc9149e1dec614838d185630c41ab80171c4e103a01ac0350b62293c3bd8c291492189201ad6790b6230cc11d88a10a0e142c6128035043215d4614822f168a4054bfc40358b6208ec61988a10a1a308c2858c250a0e225c61888f3006a229c1278c28914f0e346198c2d112e30c42d88c2b106a3fcc40d881902fb1fbc8b7958c806b0c4401a817d153d228644b8c3118660e34a2687a10c02574c6ae4897949e16fc614877b8ef615d2448d6310ef3009ca414575912e2f241c68c2b0aae224461685750fae1de43f18b452c62293c34b91d11d865a2244dcb45036a293a448c5cd0b6222440a8898a912317ec2d88897106a30c433f838d1856519c44d8c33290613f4448489b8b623ea43eb916f04760e34615955f0a0e142ca41949f1849225e1c68c2b0aae2374ac18c308b6316c4527477b844a2d122d8c5b118620024614838d185624945a245b1ac6217ec33f96db2905129e3bd8fa8871b16f45a28c31112e002461488f3149e0894ab88ad1071a30cc8f3881b04961f647d48c2c871b1e049a685b1071a129a44bc8970f020e1c2dc8c29106a16f46184897968a225c616824b2aad225e6198b450b7230a42ac85bd0ef65224618477b844a293a0dac5570d2e06d43bd87e523a25104b4448918476303c5a285bf185254f4bbb8c2d06e24a9c568411586ae0452447d79f165922365db8433048261d45fa488994ea12e45414139802e04e2443c64b31a61b4a442c46b255900fe01f8f3a90f70dac43d488390c2206c8e988818fb20dc4175901f098e28ba43dcaab09762ab2321d8c10ad308b42b444918d02190a1a2c3130aba1a0435581ed068a1244b69864384fa003493c986c89230d140f6984d0d02157435583130cfa256c76d834503da6134340855d0d560c4c33e895b0b72124412782190bea218441086f10ea607b42608a8104d2098c201823d2b7a190a248c4c116050d161b8834506da13045a34345868a12442608b8c8923220443d8491075522062608aac89236134a9a969b0aba093ca4b849090f71a1ca9a969b0b72031c2ae824f10c220648b788210de257ec9f583771102525c116887b1f125562440c023155121fe127868110fb161435f4345ad361aac1a281ec90f72a4443e850f10f628c243eca3310f71e3cbbe83aa8fef0bcc5ab4345a42e057431386810fee3dac1a2986c90c321f4359868b10c207b443d887690fb21dc43081ed0d661a2c1b8836b3156))) (q (ReplayFast.packedGroup 6 0x11c2cf82c90b560fc4076830087e31a041eb86831a8a35041f8982a87af167c04a828f0d0219fc34185cb008e08cc2e183d107fe0f5c20fcd0b10f63a6a1ffc28f0cfe1a0c57284c715e10a3e340828504660a3c2cf83ff26b24b746ac83fd1ab50ffe142828f0b3e0ffc340867f0b9619342e3866b0cd234a469985950d020a1433f8d0b0d0608a414891e71036351404a92b5305e350c69f82151102107c4f38b6087ff1a0434185c31ab60ffc1e88d588b871a0433f85c70d06100c6d585c30b5660bc6da8dd904ba08522e1c6810d0637522cac5b705924952147c59f050a0a3c16380950d7619fc34191cd0f650a3e340868307a20a3c340867f0d06273c14288830b290a3e6d3828f1b75167e340867f3085025604a8595008e53ba2cac5950cfe0d5c3408683046636946858e9b0e3a08a4b60829106f2371a04ac0950b2b50dc7dc40958cde025416582c924d1025619284950d0253bc023947324aa08cc8e6830117f235dc0668149307a16546948d331a6234b46a28043023e1c2c0dc844730ca02522cad4ef008e1a0411994730d0616546d48daa8b2b4734a39983d0d0219fc341966f1a150b7e24a815305bd01f603e8f2289bb142c26e458f85e619022bac7f10adb1184aef442d804e10b226ec4611dc509b691a826c89775df42538377066e1c3481444a781360e0cbbe44918cca090a221d5c106890ede30283b6886704b49a2440d8452063c1a285c8876f1fc44179404871f4804372437b86de1b321a0c3191eb90c2e00b86b1004e47642e1413d810e026c04e87a902fe05ec09e4229845259ba177c21f254d0a5654f8294857f5a5406342958bf65bb4065422984520afc14a86b10a024f6c2e542bf84525af4b1884bb2c2e0dc4b274295857e1ac414a8016857f56941149285109d08a6114959e852b1b8cb0586c2845308a4c55829504520574040838717661b5431885a506a50a560048fd90bf608a4add8081071e057454f80cb0576188c1888e47070e0d4a114c873002e47647138229002e476471386b106ae001c051839e84530dac3588357295e0dcca75840f12e90206114830b0101070eb6d959e8103070c04082950d4a12ecb0b41c38d3608a4185952a81030204263829481030afc11482ef0bea19a433a96db0102070a177c2ef09720a52177c69b0d4a0afc0ae95a10d462edc3538bf519da3edc54142298d4e005c11486a30d36171a114c2ef0d360afc00485c116521a6c00485c1301e08a2177c341057e1a6c17783ab164e603ca6d42ef8d360afc0ae83410d4a56843518bb70d4e1a141778b3f17322da4c3c8a3e85df156c0ae82ef159a603cc7343418d360a14a95433587c64a0a14ad631066a1a9c14a82bf066a603c34d94de866b0afc0ae869b0d4e1a8c3528335176e56845bd8bed19a23edc53a4335866a0afc353801713b6140433483db2c610cd6353896908190cc61b58c16861719c433a890b0d9e4e6a177c30f0ff2203c3f887e5211e5a2cac842bf8d4a1a6c65942a19e3e0c2c2cf8f26838f4b749598fd2827303ec41c41159c7e06446fb40c1838e1daa008c0090bfa1a042dc85bf068215fc15f800b05de519c9758357002e001c00884dd1bd600a444688888053502ca8f835b1e9d00462df82bf00160bbc1a085b925d60d5c00b8bb7000e15b400484330d02519c2c3857f045a08bc2fe84bd022a063cb5286a50a0a2a7c9b496b1083659a4065809b055604e41ac864b0da9002e0048341001600a4189857f263e08bc340822d2e4a004415f85bf00122f9c65940298b720d042c3822d14fe0cc415f85bf00120d5c00b800706f600a495892dd1b9e04e4837906927be3382014c5bf06820afc00b85b90b0e08b453f833106ae001c004837b01820a848b2906300523942060c5bf06ae16e400480c123ba04e49ef88e0818316fc00b85b9176e0d5c003856d00120dec7288029102a418a014c25f2921002e2dc83410b0e08b453f8331057e16fc1178009005202fc05e82ff083603041ab80170722001c54c837b053a04e495892210015030601485b9068215fc05c822f0d0208b4189972507da0afc20d80090b7e32cc1a0822d0b0e110a014c5b90682161c1168a7f06620afc2bf822f0b7e0024340939d066a0304b9e841b02720e14189802906a65c941db9532866b17f41a08a7f273a0cd491185b90b0e08b419882bf0b7e08bc00481f909220d5c00b8391000e2a64b9a837b0532002e728906304be002a248c5fd068229fc9ce8335263e032a221d8c1110a39ea15fc341004e0afc7279883309e4a9c310939d017a5e1a21ac81f0ac25b7a1cfc88f14550dee1bd8980871b20648b7881b0fde53aca4c940710810dee5db843304822f640f189ba868316fc12786168017297c7b6800a84df09bc962432f98760dac5c242ef8c4a002452441e786d601b20c9c5690aba0c4c98f8681068a214cb92406d91e601b40548c2b2cf2044c61880350d0215741a2824f10a608b41898f6e806b00d46178c0f00da044c618886110421bc440d87ef2cf202a46158c292906079c11d832d0c02064cbc58c33185a575494c826b2eee4e320f3cc2900da044c618886110361f640f38c23168a0bbc2538c2c85df01b4b3c82ef315630ca177d67905de087c61242ef80da044c6188861103245bc0c995ee83cf) (q (ReplayFast.packedGroup 6 0xde451997b30b762e4a1f8c0a1172216ec01a437f8bee09f425d40a186d60284599827191ba00d2050c36b0142486211ac6050755028611a836b172e028401a821b17360de41b597b304e2180430286eb08e509c6bd89500846b028401a821b173608d40818d4b2cf617ec11c823506d64d0c13e8b6f16ba19741e4860100f508d623985bd006902ae5cd8035015608e208ec4a7066d02aeb5e80aa806b08e411a80351736541c6808228806b047411c8235006a0a14b949652806b047401a951504e20dfa01ac37f023a541c01a80170472009c5c8437f823a08d411c97291615047601e9507006a005c11a8239106a14049f14035aaaa08d41bf801109ae0474a83886110361f6411a82391a0200d4bf68c50806b00d41b58b6e86ff00f408e85cd2a0e218440d87d9046a08e4bb685f915ce2c2cbf68d0115e9047608e8b0f007a08e408e9507046a17ccb6d84eb2d01047601e8235047209c41bf8503023a4f8c67f411d84720dfc8ea8271023a07b4a83437f807a541c11a823912120dfc03684c518890dfe138950710c2206c215811d19260fc41d5411d846a08e47ec85fb2a0e218440c916f0d0e09f4253977d055a0ddc10c811c84e3004411ac3ff0a7a08d413884d8846b10e4a83823507fe005c2068b9a84e300f411a84392a0e08e4127822f045a17f443c83ff002e218440c916f10421bc440d87ef064a1a1cb2f95fb27d657cc1bb82710f1e0c4ca03931d08862a1a138c2b7039223ec1bf878704e110e621c950707fe005c430881b0fb20eac5c8909f16b910e6a8383ff002e218440d87d906d6311c625909f182508d62e5944f2cca0ffc21c8b9b051e541c00b8b0f1fde13241b88b0d161208d41a2443987fe5994a838b0f051e597a1ffd82507fe135a215c36b17210ffe11c80272cfd0fc61228cc087af00f4b6d43018c02181c23842df84465cea147c4390b1108e611c837328f908e6a5f89a081f308a443983872a62509c3539249062203e411c852f2b7e063c21595d4847300f427d9467047103e6ad280b280ab0c944394047807a0c4c35395d5100e19f201ec0f9007a01540b0828f008e46040ad92dd006e058c16f8da31aa6167c6bc8d631b26034c29b83d7032e47fa16fc0f9007a058402386b925ba1aec0b181b3051e0abc340867f0622342a02ac055008e1ae432c94ee81f300f41808dcd01f2372c1f991e91b9103e601e83011b9a03bc07c8dc925620b7c4f1919e85bf011c6e08da5007a02b4003825b03fa0154340866b0cd219bc33f86830d7219b424a91e105be3604257813f1b8e07746f385eb055236e400b8287163e0f1457f430187ee0ff46e580f91b91015601e80470d720a3c4e18054851f611401e4055807a4b7401e805502c2056c180828f0d7619fc34181b307e20ffc2528d931aa6065cc3488a2894b0a3c340867f1a150ffe0238d631ad20a4c00143f1807a1a04334867f0d0619b458f8aff1cce0f146b784b900a64ae42588b04860301540b1803c851f015401e81630d761a0433f86832cde154c32585ca83475dd49b992de81f300f4340868330610156a77864b1b9a03e402a8dca81f3042c1fe8dc880ab0fdc6e6403d834653bc31c86810cfe03e42008055007a076c2529351260a1c5c8cf9271051e2efc0198031003e36c49b681ed029e097c6d38a3f152e0c941138a7080ab0c0407c403d80aa03e420081a329de1a0434183f10a8e0f44325828f1b0a376c6cf80d9037200f41f692b5233e49c42c68dd70066059c6d8937d087a20f46d3403d81f21004340868300aa53bc1f883d11b0a068c2a38d9f03720a3c3258ddb0572036433484950a3235fc6eb843d0f461e0c01e8db1064a1e946d343f1808e1ae41f8405581f20fec0d194ef008e19a433f86830d7219b465983ff096201541f8c659021660ea02ac6830cfe03e41f886812c3e1004a7783d108aa35bc074837115ee01542e143ff87e21a0c33f8cb3094a35c40aa8dca81f303e469681a329de1a0433f868307a234fc1f989cf1a824c1438b84a5177e07b207cc59529de1a04334867f0d061ae4ae68d3f07e6350432580f907da49c476081ed139d03e60238d3929de165409a864b1a920ae403281a30cd2125430b85370a8e60cc28c8d311afe03740dc8d43087a20e4bb8884301f20ffc6974617ab9a34fc340867f0d0659bc4e745c3808e1a0435c865e80ab011c35c805529451656a7780470d7219646a283f707fa35040858d3e87ff06340c543018d021a0c1ff41a38d021a0c18081a307ff0f442009834834716541ff830129de1aec34086690cfe1a0c33685c30a9a0f44200861724e20fb495a870102be07cc6d884ef1bae07b46b7833304be068a30bc6bb0a9a19a433689928b870ffc18095cd0cd219fc341866d080232cc1f884af02aa35ba2cfc3f11ac51656340868307a20a3a20fc0fb01810ffe535830087af12e445143018d7619a433f86830cda351c1eb8d2d095e12644518d2b19660c042a643d79a761aec33f868302b205542a683d71a550fc633f868307af1d0c451430182be34ea164c0f324890a3e0238d390802370a04ad41319ad011e02386810cfe19342e540478d0219fc2e383d7051e0254340866b0cd219fc34185cb008e08cc16485b70602107c6994301812a03b48c7801f233d0b26340867f0b96) (ReplayFast.packedGroup 6 0x383c2f7815d01ca02642a8851f0b3e04342098d970ace1af428084ff0552383c2f7839d01ca02642cf8166821b04340b3459f8aa2147c8ca8e0f0d362024083859e821b154428f91950d3604342cfc59f0d7d183e0658de72d190e762808e0f0d361524074839d0a861b5cab6930f02cd17be2de85bb07a2484c2e8c69b13ee0cf42d1859d0b56147c8e7863706b2129a2b3cd97274e148c21c80bf0ace012c22b88bc8acf365c0ae869b274e148c5d98439a5a25a8c06543cb915e62a4c6c943b07e6209a19ec2d72ad908e65378552843711ac2b3865c833748c41f6919f0b564a0431b819a83c30784bef85fb168e0dcc4e083d712c230dc102c4c300d90786b8a8239187a08145a381e11796086c62192890796294210dc21b1872304419e8c3e83c32d1c10d8c39047230f42ac8c3f1822294411285ef2992200c3eb87e10fda1ddca87811703c2310c30287050ba249ac01a41e1847230f410d8c39187e53243ef87b10bde200c3e88c11040a0f2c61b844b065a1804ab685070a820784a218035078655ca1e5c21b187230fca6487df0f6230440ae8035081638c211cd7df040a17dcbdd8c3704fa087c13d8b47043630e461f97df182229443bf85ef05ba200c6f2421bafbe086c013971484375c546088c3f043630dc2258c3d040a16ec197855b2ede180cc3d880329a200d43f784070ba609ac37e421bafbe17f49f48204836b16f40da832e840b2d1c307820510421bc440d8c4111f2304411c8503025a037c10d8c43087230e412783cb2bd630fc2248645008e2a0221ccb470bde294210dcc41047204b4102881b0fb210e461c909f099230dc10d8c3c8873310411c80df040a20843789729068a30fc709832e847308e462042059882218421c82048bdf1f642f794c7065d17be3808c37044a1efc3ec8fa906e230f4569827d0aca47642fb85ef1886202c203866106e6431405589c08e031c0462082250fb23ea41b88c3d15a65eec3074701844a1f642b88fa906e230f4569824b04fa47642fb978b187e310caa3860122e222ec1bb82dd2d5500f601e95e0805300f401441c3807a070a105c03d04151b9601e98ae85a700f4169434b807a0d2a367c03d1a051b0e01e98e8894700f425146bf807a633235dc03d1c351ae601e91c8821f00f408746b3807a2cea1edc03d07b51a9601e96dc8d1300f4a9f4685807a4d22341c03d28411a0601e96708cff00f48d2467d807a3e5232ac03d0ca919be01e943e8cdb00f4b92466b807a359a334c03d27c5186601e86188ccb00f493c465d807a606a320c03d2fad189601e98208c4300f4bf04617807a605a2fcc03d2ed9173601e93068b9300f45d545c3807a59822cfc03d2671165601e93168b1300f4ab54577807a519a2b1c03d1319084e01e82128a9f00f49a0453d807a1d72152c03d054914be01e92e889d700f493644d9807a468a26bc03d230d12ee01e9188894f00f433e44a588ba134a221c03d2e4d0c2e00e801f0add05be01e918902dd08c61e0962481bf037c1b4844300a2005c95992dd1afa08c206fc01706d2081c06f8563006617d4bc7841706d20c2c10486b108d200f443285c888e700cc016955888870da406f8587088511c6248837313aa27744fc4443807a0da406f844309fe21f2221c0df06161ac422980170bea27dc9f289630b9110e606f954f002d103608b950e87ff08a48f3917f0d650fc601e86be86d3093c06f430b81be0c2c114800b0d62153a185c0df0bf20c2c2dc80170abe093c8f5858723420da4a0e925727ca105a1b4c58723d6157c2fc904b082e495c02883688617004406fc0df00aa00f441a89db002e5b742639630851f00f495a919f075e46941ac923e8473131c036421ba742636cafa8ef5259e5a1433b8a3b00b217bc140967481bf015401e883513b6005cb6e93ac80ab086c02a84c918a501568e980df04362f449678054843755dc1b682390436037c02a90970616132458942718c3e1b4a11cc03d00aa005cb6e91d28437474caba957701be47545fb801704360de49d8421b8d6620648b7836b2e26087c5d880350a1e475a06fc4c72a1502ae10f80348143060c01a404b807a242201ac0a1006a012c2df8c4d04e22f3411c83f1188a4fcc45e80ab0b76141c222869327f63122025c0a10472012c22288bd2dfe3112025c0a1188e012c62680a114a600d41388bcd0436044c1e280df0d3e16f46248b490aae09042bb87270fad086e13880a1179a00d411c93a1169216f422e8fb71891037e05084b91869012e0508c4701be0ffc1dc8b490142012c624803504362e6c3e58c4b0aca18e4529822518265a3cc72983f051d0ffe05080350c72086c11c95f50226130c62293f330ce22f206fc0a1188e012c624803504362e6c1ff8113078a1f2c62585650c72294c5a482252d1e0b741479353294e21a2025c639006a086c5cd80a10472037c025879d081a30d2215d09708a510361dc95510225012e01a804b078a1e721ffd1d504710fc605083f1097a30d21f8c035014208e426191d5022502861f8836b172602841ff8b9a81430dac01a80a1172216fc5cb827116660de4bd98a3287ff0dac1ff8b7f006a02845c885bf0d8202ac25e824287e30dac1f843ff86d608e41ff8b9b2d7a090c8ea96e487ff0dac01a80a1172216fc5cb82711666))))) (q (q (q (ReplayFast.packedGroup 6 0x5ab4229973d230a062c1888427177e3b942de833281874c9c2d580c3213501ae11283c30ae208cc02b8571044a08cc1e1806b022a0f442b88233300247541b48374822b04542de8452822b035c1e8805680d708941e1857b0fc21d543ef87b10f3e11142b882330212043c7318e6504d20994730970f07a25efc03482dd047a0ad42e385c50d6a192c6f6846729ea26a406b8b950c7201ac73680d30962222c27d973d03164bc4724842703321b040db8fbe821f171c1fd869f215a0f442e2865708ce035cc5498cf021d042622283dd2342460c20283b12146171c2e286570bae426c97d80c384be4222035ce6d1cca164499f405783ae398a01fc00509fe2794c5f883f1e120422016cabd14822d045ab8f6117710096891911f099e40c200dc01b143d00160028025005a0f442c181c2805b00940ff401b86da295a002c8dd003600fc012802d00ae4cb4a3f91cf0a0e1804002864b0c2a38841e587ad150201ac2e28a890c4e030c04581bd10a1030e012815d006a045451194b5142901ae0ae803500ae4cb4012802d239e192c00d80051c421eb45408463007e237430a83cb0c0216ec0bc86950c62030c08a8a0f1422288c510830f0669015e02b802d004a01ac0e3864b0da2168c2a685c50d7a07ba0e3c025246255b41f685bd0b760a3c2ff84d680d701ac01293f32b3d01ae0169195267600fc00d806b11ba00940ae869b0a46147c2a18389087256641e582510c2e4944c6d959e837f21ac592411580361eb401f869b022a03a41ce93a7243e0c1c0dec1bd037e071c14381d787f642b20e3c3fb21e106fe20081bd837a066c14383f31d0106f673182871cfd04563d68115037a398c1498df4837b066c14983f31bed066e1f98e64822b10041fd810da15a0a4c79d406b8f5a00ac0458087242a0f2c428985d07f610041458f3a80af00b446e801b007e009434d8fc501e622742a385490dae55b49d386151b420f2c428837110ad00b600d85d5067a22f44fb851f038e38840168031239e066c45283892f11006e8ca8163232a015c8c0816125ba006c03581ab004a567a035c15d03ae5ff445a4057804a514c0e14049809242bc1f990b480930fdc1fe90ac807f4654012869b270647ac1198587007e06fc19e89f70a3e058cab08620807f00fc0129195046616fc18185870b0a16ec8f5938302ba1a6c95891a10f5a4d1c26b84bb27d21b5cbe2818b0f36494c7b18167115e0cec0248ed110a9012602482e505d22732024c98f130d00fe01282330b0e16ec8f593831ebe015c96e8d150412178495d89f6804b04340358025010e0e74152402580d606f4ab6854307b606f4918956d239e0774086919503e24c2c45294a7038e057403591972676494c024869b0d821074c2087ad004a016c0b340259c3e22bc45482c326160a1429b823703f6136410386370b8a18e4025818b022a097c17c87690df21d1c03b8d6d004a00fa08ace1f0586602470b82e707b21c4442187cd260204521ecc43d08823aca173ce4d1cae0b9c72a41f180d606f4ab6854327b506f603581bd0a864f6c0de851f021a4c2ca5381f102ba1a6c1ec805b0d6619ec8cd943313e50f6608681bd0a3e148c98588a503e201240b341bd83e21534035869b0dae4cec08683d916ca00dc27f94a72afa254c35e8a8b26fa3f4c209850102ba0d749488049050a00d429b88af1ec60fd40de8f9307f6382a1fad86f290506f60de856720f20fd49848f3e8acf0fec71e84cf1d5506f683a86d91d52451479d825f03790f66035869b0dae4cec32585bb2f8a1a320f8c06b0c9604347e285470a9203ccbb593a71ea216ec31a406b821a01ac0df8f5100d604340df94a7038e55b42a8869b285a1b5a0e3c51f233d06fe2dd833d0a3e0fb2035c04913ee043402f8587294e01ac086815d046e082498594a703e627ca035c55309fe0f62024c10d232a0a140ae869b0a6e01ac0b180512562154c2a894530a0213fc28f8e0f0d7608dc2df85bb0afe161c1f692b32446071c42288dd02b602fc0668a951afa0b4c368895f1dde07c402483f707fa41d47f690391e764b049b8404988660124033903b229a452483b8ff1037e0b0c21e884280930fcc02484812082253483e44338866436c1f990e088670fdc1fe90d683e3269c02689b312ee09044ec410d821a07c407380f501e203b405e80b9109a46ac94394530a3e0ab421983ed25021742219c55309fe27dc8de8d75114a059a0f8c10d109a465493283090baa16fc2de8829153e36f41f68019231e27da086c69b1b2e04341538f33243e07c441d830782ba148c64e41f1821a3cccbcb810d1e66365c9d3921f054e1a6c358856701e62374bdc859f0b7607c48e7863706ba0d6433f94fd094e515c1e883cb11ea12e4a4141f1a3b20a9cbdc8507017a02fc1358f3302ba14dc30085a90b36168c0f883b92f7e0f440a7847b08660b4c18383493152255c1fd84cb1bde21c43dd8d94860f00d44209519060e29f20f8c2a72f72141c1358f3302ba00d41e585e503e208542f7830707560dac52d45efa8be07822f2c50704d60b4c1b1867b0916085447a815d006a0c1cc5183aa860f54641838a668b3f159c228810d1e664f6c2e24567821a3862209c5e512bd04362b386bd0552365c1ce85d50c1e365c2b3839d0baa1af427f82a90a02) (q (ReplayFast.packedGroup 6 0x218440d87ef016a0d140de81df0b820eacb268bb883bf00d4430881b0fde0dac63c8c6f2c9a31d20deccab195e329c7f782f3184102d6037824f029608bc1168023016a011ca4c40b580de3bd41898c97024a02d20a5c14b0a0221fc037414b8046011c4ca40238046005c037814b23ce011c18981930719052e037980f0047052c8f388210de202bc0de81df0f1e008c56741dfa3ce208437880af15da077c56e41bdac5e5f620a5c06f00125a4a037c0f9008e004caf380af00de052c00982bf0f1e352a0a5c68700de005c430881922de20843788325002602bc630890318c6597caf993eb2bf60b8c0a5406f80de14042bb801323a501be00b8047037a2184189881922de07b403780351c2a13f40c18377278255920f6c0132bcd01be40e80130a1601bca6b963d03da4754645840b19d507b6666840b18fd06f60a88961102502de17f8934808f004c0238229016e06f44b091d2837b011cbe740b781f2011e00b8229037a063c1a28047016e0c420ded59f008f005c1148313070e56941b1817f275e011c3af40b7845a0c4cad297431d9602da07cc0132ae902be264837b29f2004c6ee95230a024f6cacc40138556218440d87d9002642440f680af050e06f441583ab015e19ec14381bd10560aac4308469006a119c07c836b04d60784aea806f18e907b6155886110361f6484f801281f3004c1558861050e02bc2348035037a20ac40d87ef1032119c22e80f90ab2099207ccf8707560dac18e81e10d161ba2057c287037a02bc00b8e2f106902462fb82a901220ab2057c0f906220a1c09681ed015e0a1c07c831110c2206c3ec97f307724a7c132ce3b075507b60de80f906223c3c14340f990c2206c3ec801304324242057c86110361f642bd83b9050e3ea43e482fb277a2102009c013015e005c4308313103620743f780f90ab20a94272955a81f30a2c057c2870ae21ac40de8305015e1e6460840af837a17dc1439347037a17dc143883531560c4cbbe93bf06ee37ac9a18171006a534c25f89fc80270a1c0de8013015e276c2b08c1d2e5a304425f8c14815f004c60e828712c206f2009c013050e0a3c0de857112c203e2009d6e7050e15c435881bd060a07b414385710d6206f418282652efa0ddc3d091710c0238b471782b9002600d4a558c8880270c4c98f8013015e56b418842b9991a12fc64c4265837a20d4b968264850f0a1c155c9db002e06f43528834854b1a1c1db428f997e031a145cd4b18350a1eb1181bd050e012ca41828710c2206c3ec828b043206f4411804b1aad0a1e430881b0fb20a2c10c828f1046218440d87d91f5220648b781bd0ae2355c1438fd906fe1f241b58c1a851f218440d87d9051608647d481bd103245bc03693f929060a1c1b5892b06fe0eaa145c4c70516132411d428b837a012c188428784520a2c1b5806d050e3082145c2292b950a1e430881b048a1aba098cf511abd04a6277803480270c4c1d39299002604a409886ad2df906f62b886b12b3e0a2c2808287037a005a143c2870452431c343963110c2206c3ec828f2cfa156494f97ed1f52563c23e927e851f0a2cacf85010ae21ac40de428b850e58c42629242850f567c2b886b10f2d09961b580c6849b2ea41b58c5e847b179c6ab41f1930626ba0f7d2af0bf6063c7ec83f1153e17640bb974c83af302c60495f717c1071e155835d0355070e2318d25074620b40b887bf2c424eaa0dec6690b9506dea218034833305fc13e8545001a17b41708565231504f63c086d70daa2edc2838601205d04562fd866e821f17cc1eb827281bb04f419b40b7808e160498f86a7008e0e1cbd28352816717f4189822d04f20934b02406ba63e0c4c321941080c7121cb904015844a0f0c2bd87e10eaa018c1348265056a08f43ef879f088a0b74202801500d61ec42b880b70b8e172c328864b01ba47a41e897bf1b7a37ac01a9185021e55cc5df849712ae130425e8e6b03b6053c68b80b30a69043e2228035230a55cc5df81ed19e103768518e63216205840ad84411ee6058c7dd904f093604e205bc225078615ec3ef879f088a018c2028015016e428c731815b1f76126c06140b7844a0f0c2bd87df0f3e111403187e10eaa09a4132823d080a0b7400a806b0ae247a4bdf80b701870dac0f040b79cc2125c4ab8e6b03b60d540a7406387f601cc11283c30af61f7c3cf801500d615c485690a525c64c9c84e98a900c6171c1aa825480c7163497183d1214a01d4031807305ba62a42d29215217242ac05b85cb0c7219443c084a9216e4d1c36e40b785720f4423d86b10b7a5f1422985a110ea14dc8598fbd087a071439a80b70f761cf42658499216e464c828839528c501ae22283dd07da4a040618404802b08941e1857b0fbe1ec43cf8571002a08941e1857b0fc21d542b880dd021201ac0878e6304d239841e882dd0b8e1ad48ea874527023cca084c49500e647a496e80ef231e09a48518f11009e056c0b180d31ee63eec82784550372066206ec495044a0f0c2bd87e10eaa0424851811500e605840ad816325ba03bc1348f731f76413c7888455037203740ccc5372415045611283c3088a15c403581150b96194432b86f7055d042611283c30ae247a41e8806b022a0c1200ac44507ba042420280c307a25efc95e83a108ce2eec02c93d1002a) (ReplayFast.packedGroup 6 0x1b4c36b838b26550606bce8e9a82db06041b7829880530fb48d093df076200a2088c18b22da04440b6425980223f620e3c15f02b2274a0b6d1c7094d054ec478658823b149401a40a7814e16f40128780821b043488140a9a5ba054c0d940a78b7a0d4a004c00500120b0c053837105b5029e00284c480130014054815d006a00140eb840b023a029c1ce808102da1b4c28384d10f821f6c004844125863ea40e3828a82db00140ae803503ae102c00484410c02188cb62816d082d071e112814a814f00140eb8009088248c40538601218505b63f887db1c95047600293470bf60d4a054c0a90c3e1b8c0ae80091c0a047404086d524f60e241ac82810c3a096434084170466104c1ab8f8e823b17cc9a340a982ba4a9a053c1d7043215c40ae92311fc600d430080a7071a49ac161822705b5029e91886011fc6075c2b885fb071a546413596fa80b74894b398f9e804b0094262847a804b131401281c1004a0cf410f805b004a400c20b80a9134611042ab85fb05520bf4156889f098a0ddc14d811d013a193cc3596c1236a12d40b640258bf6016c05482a9055a023c17e82ff113e13140eb80110882071c14a82d1006a106c19e809d004a0e14990817107ea130420580a6804b00d4c3596c106ae0d6ca9284b525b60e941c6802485a30e0cc3596c106b60774c2c4295838e17ec02d80a905520bf417f889f098a0a541c1986b001e19ec1ad828d09ed0a5619e84c5038e016c1bb801103ae11042ac816d06ce02a43ea857682db0c34189816d0975071e2fd805b01520aa444f838b153d02a602d80a907160e240088fd9052a0cf20e0c511038102a602d84c506ee071c00884bb2006105c220855704321a3c168836b057202a41e48579067a1f5c10f916f06d21b22168c5570796090c2bc833d0fae087c8b78e090069071e19e805b0bf6638c10c81d70022110401a81c702e20fd4260829d88c21c1a0e3c33d00b6125c1b381c7013a5aca14dc31b30e5071e0088319046d05b601a834d06f61074771405b80b60a6c13e81d706ba125c0088441067a06bc0d5850309fa045c01a816d05861354145416d86d605b415c862d00d9016e19e805b006a0d7424b84fd053a06ba02dc27d0022131413c84970bf60cf484b96df0882075c135805b055e023c0e38286853b09f41ae82d1098a1c2427e809b11b655920e3c55908161d8c7c3405b853a08dc02d81c6898b17ec2624497839e125c17e82ff00223f6406544c587ae0cf224bc497067a425cb7744c1850e0ae225fc4031d2d12ee0c284ad86d607b2254c5fb0cbd125e2fd84ad0aed11f6071896688f7425c19e428786d60b0a0ebcd4b050d004e00981d6812b004c04a444180261ed209ec01302790c0600983008873004cb78441d80262832022c0130089105e0098bb68827004c685441180263292202c0132b0d0ffe00998b687eb004cba843d9802626721e5c0132e390ede0098cc8874f004c8af439d802656821a6c01306990e3600989ce86ff004c40b437b802632ea1bac01329290da6009962a86a7004ca9543458026571a19ec01329c10cd600988c68667004c679432d80262fd218ec01319cd0c460098b8a860f004c62d4305802630c217dc01318ed0be60098c8485cf004c5f042db80262bc2161c01316d10afe0098c8e8573004c60f42ab802632b2152c01319350a660098b54851f004c59f428b80262dea143c01318e509de0098bd884cb004c5f6424f80262a4a11ac01315c108a60098d1883db004c63d41df802632c20dec01319e906760098d1a8327004c66d418580262f120c0c013135905be0098a3e82db004c52f414b802629d20a4c01319b103e635383872a6249243c0831306c600442bb84e9033a1ae40c540dfaec6032a063c013178a08d42e040b5830200d2037c46900690156bdc8255136e58b2023c50b0475004e00986b10b8e011c0099628808f03e4acf8013008d005e00b8b2305e62b6a00bc2e505d231aa009c06f0026005c02a40af8bee159413b973f0c520b6a00bc31300de5f3c06380af00de005c2f980b504660f5c18840b58d5615942538bbf09ce09c4203845d10c2206c3df801301be51c405a40df8026331205ac0b50069031e00b85650d56129c006972b001a09f433240b599ba1342057c0170aca165435584a700de005c35885cb2e562efa037c0170aca61342fa85b900de0d14a96824f015e348c2e18595262254cc20b9895040e495c3fe8051029227dc91e8166815f0c4c037c0df2cde037c2dc8017015e131c1ff88210ea61ac41ab8369043215942c3806f018e5e3c2d196bf04d202d457e40c78b0e037c00b85f5015e131c3588357040e02d492b87fd15fa01440b79388816b037c2638779002d01be2c385f506060a640378d8d260501beb9f9163026d011e00896e080470cb4b1c872a802f005c011806f0022061200bc047004601bc05780b5018e052c00b8193293221043c294ea82973fe4ad78035002e218441086f10296090c1d594cb03260c4cbc287f702d9052ead7801710c20dac036803503260c4c0de97850296315a0dec6b10821052e40c916f10361fbcbc2940718a9031e03780b5008e005c430881922de206c3f780c706d6064c1899760816b0614011c02309f201bc9ed814a8047005c03780350046002402380af0d62))) (q (ReplayFast.packedGroup 6 0x12e41884093881640642ef823080af1a4c01481d70aba170416185fd066a112480c87a72386200c1bb85070f56024c12180570a1a00d418886a9014e36dcc6f961e814f08bc11693791b120f9ca7b40938d124d1c01a828b078255ca011c417058617f40c286390c0e10b40eb816f0046090c3449347006a02041454023882e156c0c286070e66008c147880302fa2002040c55b0d1e10a420584610fe25a1ca6a95a880fb0034903856506ee524c20b405782da015c0eb855f099a0cd413d84c3051620ac67c942a80af57dc1614049867a0a6400481850bf600941eb824308f60a2c0249203006a015c1b2836102e20c4cb7a828e80af00940249203006a002414c85fb07ae11ec145824303ae00442208559030a09ac02b828f0d260de426e8ab72b71015e0128049240600d400485fb07ae11ec145824303ae00442208559030a50c40b8807d0585012601285fb07ae28f40eb8011088215640048185080e106414683b5075a141c49895a306c60d94a1884170cea5e8414795970d2648ba014c33504fa00a42e08025067a481cbbc8365282a05ec54f804901363d5a014c33d0c7217dc02b87d90052020420381992755015e14c86390e9e015c0c291d93156037420b828f04320dd48b0816e80af200c2fb827d0602476c0b74029805200d43ec87bf01020614aee805706210206013844123b20374bc1841680af4754145938b297205c412185011ea5013e2248185203220048b783c30f96075c027829906ee5404bbe828e809f1124bd3865b0f4d00de1b28183067900a610f833c80370aac0ef850d1a4a5c2c20886012f16075a00cc00923d223748c0801d0032007c027801b1d9e57d473d973d0cf63d149f3401ba3d2237401485bd112a195c9589181003a095496e85bf00e6006c01b80570b7e12e4049811280af020425c811305ca015a040c3e32afe5f8c84e405795822be41df8aaa806f00dc1f184b9142e08540864037897229ca00dc8dd005216f444a8037050616fc10a801b00ae284c1b88a2a80af24ec3eb916f00120db450c8a11144e3a3c963815b207900de00485bf11ba00a42de864b0cae47a444a92b12302007402b853704aa194401b85b10126020434f8e8f02b612c425980f9016e029cc2d837105d502de6668cd302062fa2049cafb1996088c1728c81213500de00485bf11ba00a42de864b0cae47a444a92b123020074027805704aa00dc96e80b7163604245808ac915d62b645908e8f04820f040ad81630e2643747be8f191f92416455982f10c2204640494109a3d22afc120871305ca3a6c60b83c1211102de29b88dd005216f432b9181003a09542df83c529ca029e8c0804f25ba4ac48f48073014e24ec3f08755016e078416f8ac2816f1c7408440a780e609041df800726aa42fc7be8f1902b6058c55382f11f9227a482c4081996a2bcc7b08be280af03bc22a4049925e091a014c5fb0cae4ac44e1400980ae00a40408709009216fc7ec98570bf61a6cb588009212e05dc053956d0316193498a847d016d029e014800900ae425c02485bf01021c240bb869b1fb25ac405393150229029e014808100921a6c00485bf1fb2425c1e896b1014e027404d810e822b00a40048057212e01242df80810e1205dc0e0869b014e3b1c08a801f02560c2c8d081ab02f607bc23c946b06b6129a08ac02900ae01242df80811fb2002484b83d10d365ac405384a905fe043ebaa918f07da27da040c0490d365ac401480a7318a16fc004823302a217cc30f8f4d021e09c464186690eca5eb4a4284a724f615ac1ae80811d2649548e68ec7305206aa040c0490d365ac401480091a3e221c966931b025606aa02bc057009217ec01497ad00120bda024c0490052002484b808106a6004408a802505de110401a86d703ae141c1fa92c3050d01260248299027a0dc411a413d809200a40049097060a020415c8115004a0bbc01a81d708c204f2024c0490bf600a4337803512c200240368153254e130c60a925918ad066e261824282a700a4024896100da16fc00481118986314a02bc02900123bda024c5bf04661a6c01480a70012054484b96b104e6320c8758e9b04e20f442f080572f32012202bc0570802066a014c0292b3d03e633b98ac805300a400481c08053004401486a70d36239a014c0f92d6209642bb80110bf600240888505034e00a436a940b0dae192c326852909be032c1b1847d01ee0c6c04c814f0266059a014c5770012044428296b104b200442fd80a70716032c54f847d00520f440a9825907162a7cb5880cb0aee00442fd80a70c9603a43698f57055e136c1ac94a70d09069e08880a704b200442fd87672d42069c01283590592169c2f0974c834f17ec2bb80090222141412c87672d62004405386d528161b5c50e81a708fa0abca53957d07de623a088c0090bf603e46f5818f052a221c05383ed2d62095c2bb801103a2193417f86d5071607e408882d113ee383c8c7804f08661e440da84bd12f50b46bdf848926ae053c0b341d1801217ec6f5818f052a221c05383ed0aee00442ec865903a202f4a35988f25c60b441ac877e85a31214275856f28e9074600485fb1bd6063c4438659002215dc2ec80a707da5ac412c818b01960744b57988f0912059a14ac011014e171a0dac9ef133e25e40da89b48317) (q (ReplayFast.packedGroup 6 0x61a05ac31306b25b04153407d801607cc0058501009606bc04d84570aa100962e98f8703dd004e00585011de2002c0108501013a026c00d801302a6037a009c00b0a02008404e801b0136004a00dc0b5006a045453b40138016008c2808f5319c6006c256400b8016044c050802107e2004c1b28275053e4c540d740138026002c08980a1028a0ddc00d829f06b206bcba581cf004a4a840bb402583ae101cad484170d561a0c20c401b86ee075c08980a106ce19ec33a8679062605bc01a84071dbe05f48e295a905aa16dc20b40138156002e0058013003609f41b2802507fd006e0058145002211040eb801b004a008c4b0807d081608c203ec02306ca09aca18855900d64e3413b857500d9006e1ff8013828a002c008844100fa075c3028013054a102caf296c5063a1fc48ea87db0f6e0edc11d92252c4e0c84011401383ae181400884410ab2142cafb801b057e475417c8461002609ac8fc86cb08460b9a009c50b0c720d941b38377061a0c4c77186930025006eafb863908c61a4400d882d0fde203c270957880fb051400585f704fa4eac9df8365060219e4189939b0046403416c91c504360eb443681c311a6030a005c0f9049e00440a2817102ca03e4005802304521104152807d23aa067418e80db11720e8c0eb971f082d01f615283b7047646dc2bd829d105a1f5c0eb87bd2cba01f207cc16502e205140088441045e008c11681d70ab2075c28580130d260c3c07c95f70c0a59041d1882d057e1efc8ea878b05f103e6155840b266a03e4230833323aa0522116c023045e05142858171045a481cbbc84070c024ed43e2836b10661b143498276845b0594011822f028a05ec1b582b9045a5b04227422f80460dac21a422d87fe0f6cafb81d682cb05c411a8025028a0044220806b060e05940eb8559045a1f043e187f31f0e09ac1b0802312c20c4c1fa856d04ed059628580250496481cbbc977d082e101c300816529f64ed2116c40b276a5774b1d831d23aa08ea0c5c1df032610140c5421f84fa0a6c2fb863d1bca180416e82e1252905160f6806b86d6008a008c0270022008c035821f028a3fe425680230462075c1fa840b074e0f0404381f90a1608a20a2c21f00d60044013814503ad088e1ff836b0c0a07b20a2c02304620ffc1b581ed2bca078422481f9078e0f041fa4081882e0dfc118855b06d607b40a2808103c20f1c036417d86ce0d940ee9400810f0f0499993992ae5011e2058081008e568a035c21f010e54dc1ab806b0bfa05f411782ae82fb17f410f808700d608b4013817d0022088c1eb809b08b2032c0bd83a703cb0794896422f8bfa004410f802702fa0f5c01181d71c8213041b5840b05f6498c183422d87ae02fcbd083890552212c16686750db501ae10f85fd07ae004401381d7004601acbd095b302fa091a035c22f045a004410f82230bfa0f5c011802703ae05f411f855d048e0c4c035866d1965091e1ab836b05720c1c20582fb0896114c896423f845a087c0438023082e094ca9b83570872103c1b58276844717f443c4087802217f404383b90a0e0f5c011802703ae3fe4118840b07fe0fd499987c307b21ebc3fd417f88c20fd2043c02703ae08d420598c302fa17f41eb801102fe021c04e809b08b20e9c8a483c107ea45aca15417f846a009c0be85fd07ae00440bf8222846b008c118c36b057105fec6185fd07ae004443c835704620c4caec92491b6e05fc14488c284630d5c1c3924910b2230a111c4530849087e08993da82ef0284089817684370dac18340d59c460fec7f240d381aa034c7c641f9aae6177caf941ef855618140ef41e5a25e133c81a41d190ce059a0e0c10f0251002e22082250016104a0dac06f021e12320d5c0a106cd06761a2819d0a1206f20d3c3fb1251062e230955c830f133429a4185899a11e20c1c4cd0a6105f6266841a806b13c401a417789e600d20b7c4f5006905b60c3803482bb105401a415789c600d20a9c51d006904f628c8034822b11d401a411389fa00d2087c4fb0069043627c8034821311bc01a40f98d222c42063c53d0d8502ee2c398c6816f17d421640b381a2482a053c5bf25c5028e2b480b28117022c307409386d6028a031cfab0dc100de01b89b680af0024ae8404f8752018a024c01f08e50116354823e80030194000403785aa0d2a014c6c102ad008e01481d7001600242e082c3004611040228243089600dc01a804915420c4428480bb077257d419e40498586075c01a85c108960f2cab44037801600dcb19833c806f0c4402282431b32002c024804f0c0200a419e84690d465b3494c84191dbe079410d97b9006d013e00580090b820b0c01481d700460cfc2204049801600242e082c3008a090c225802903ae008c2208559082e180c062987b29a20f2c01a84071f0a0cf2022c02308820b0c01481d7001600242e0815d006a102c02284170c060f0c86c4045858600a40eb800b004611042ac80090b82011430097a6808b002c01481d70012170401184410586057401a840b24624ca428380450f861ebc71840238bfa008c0148049154212f4188404989860a2a011c24307ae05b2005c00b0b8200a4024400b858618e400584410052031c027400b830a0b0c00585c10046157401481d7018e015c147831300d60a2c04980350b2a) (ReplayFast.packedGroup 6 0x4fbc0af80bb00dd067600580d70f8e1114022922b0d3a36f497198c72502515c12889570b6e28a4515860106f21e9a0ccc00b0d3a1adc06b8553007e2d440af84ed2371064e46e800a831f090c0c5c4bd06de07820c0c6ed001505fe0058e8f0d3e0434084813d1349022e283850b0226022a0b7c68f0d220cba0b6ceb71d66133c71f41658b7a002a0a9c5710b89052e00485c48293194c1f840db81b6390a0a3d149099e40ea0a2c44d30a10376b0685f701ba09f419b977910d20d943ea8619052d050e2dd800a828316ec946412f9c463a64162849b065d049e74a83fb0802445cb639114822b002caeb83d0821f002c9f484528217002c2de80f99d1e0fb206fc233060662a44ab8a8103a60fec72f40d781ae011428184bd2225035e27f82430a06523a067c1e118a629545e7834f18a9030e8aa83fb1d7902ee00580050aa65f1401140258112009205ac7190241027e03781c08017002c19e409983ba060a04ac1e517fa0fe48959033099e449a031c27d240e0d942fb83e5012a018c0b6809f003e4032031c27d2ef217dc0318a24812b09f41b0831b06ca481c05e80992fa2057496d40878816021a045c0a100690206ada848a80c3072cbe84045808a475419e4045808a4f0c08793c71f86020434f80610b8a274c00481472306060ca7a4061810201149e397bf2786479405d810f08ce5ab47e185bd08a60184408814702b60564be880c3031e4124181809501ee249c04580b529ba2612061c04508ce0184408814729ee3f0c9e18183021d01860228fc30b7a114c04093c7278602ec08783b90d7a119cb56810b074a587433f848f26d6014c02c80612b3e0ab4157826b06be450c16e80950186033c0f894c10a42355c42095030485033ea60956f1aad030e4eb8a05140227d44ff844703f1023685084031cbd018602293c708ce02041d2848f00b2014c437810b1f86114c34f91e50176063c32386d506060fac1ac816702021c7405a96771549011604080d7062a011409784672742020434f886f092a02342fd8e010b7a47947ec85b3021e1224372815502be058432098b5095e12c4650854f075a0ce41ac827d03061c3c05e973d06a208f4a4595750186100c200914921b640ec8a68f3d20ee01847f840c3888e16d41e18f3d20ee44d48a490db019e10243f4408d88ce030c06f808d1021037e0408315018604c4093812f08ce1a7c1f3808d095e037c19c8563266d037e0408315018604c41f38127025e29da06dcebb099e3af2061c0810b8901f603e9041080638fa03ec3f700f9011609784672742020434f8009000a46540c7803d02aa057c0b083030b8a12bc25880450b56168c29580c306921c6c06f83f10912114cc0c97ab01ee374c04580b501b642bc2008e6881bf020435e89a881b7100c29f8e5d162902d605a8df08187063c04080090b8a168c0c0800910aa063c181800508a6606407b897f01165a9c05ac4031a2102062dd84670d3e020499b93c3079a5d5c046c1551d1d020623393a10d3e1af404083cf079a161c24489d302860234acf40959bd2100c776408d913e1b9468a40818d3e47940e3810f0b7e13fc2298467274212549e3811702aa12bc2588d8b067246849ef984b094e08648f5830d2756063c0c180bd06a202340408490811b02041d59541081616d41cc925f2089020619187730de2523ca608d57297a58e4420407d87f6390a035c49f13ed0096046816e8047061c2a6401380de05bcafe93ee80235e841b383650cf25e52005c3530016004400485ca8017002c00986a503ad004e009800b0142012c01183c7004a052423080da804b002c01183c7002211042ac8013014205c40c586050982102cb4383f48047008c061802506ee004c050817106d6534c0f64025801601f41e3801301420094231806b03c10096005807d078e004c05081710a02012c0088441004a0d84b16867b061a0c4c20e809503ae27ec04040958ab21fe405a402580160f1c00980a102e2012c008844104d609f40eb8559004a1fd43f987c5106245d415f81df12e20aaa03ec0130142002c0258011088201f4485836103ae09ac04a80db802211042ac8013014205c4005804b00460dac111874b057102560eb8461032601b40a480950b5a1fbc40191db029501f600980a102fe002c0098313014205c4025807d0f8220bc05a81d70bee0664bbc84070c024e2c0c9806d2a02099205ac82f0f8245d40ef81ef05725404173407d8022008c1898441016a075c2ac836b00f902d63ed877100160044011830d002605ec280804b0882020410c8323022e4fe420b81f31092018a040c5f700420a5c19b407d83da577c13b40138016140402580110882004c03e836528620d8c135827d00460c340eb8559004a1fc43f987b7106202d41e381f3010206b205ac41d0ff2118c0de833303c259441964081822e0fd41b5846109060ae203ec00b00fa02d40ee80130042020433d836727ce09e422181868103002c03e80b503ba00840408031028239f205ac1dd0042140404e85150a2e02d40fa838327cd0206005804b0022140403e8f5303ba34742838377002600842208a7701b6037c9f383910cea19e40c382d500465a5c04081d681bf075c2ac83130d9e0d9c20b837f04d6009436587f1080a1f6c49d40db801601f40ee8013078e)))) (q (q (ReplayFast.packedGroup 6 0xf600585bb07a2003200fc00b074a460c94085bb008a3b12006c00b1f2e10041f98e111f3202b47c0808b1f1a00342df85bd01be085412d8f7700a2529c04c400d801600a47cb83f31f32100470880ad1f02022c7c682b525ba000c06980670d6a007c0b1918f02b63dc405f8f59037202641d883af075a3e7402680971f4a168c31885c5001a00f40bc4097a70e10f437f9365012e0a143108f768133002c0148f97080238440ad8f59231e02f405f80b907e63e640568f8101163e3415a92dd0006034c35a8953233e46847d284950b1a16ec39f8f77261608dc5b285c909464d14c0689df0e065dc47b3401f81163e347cb84011c224b7400183f31f3202b47c0801f00a23ddc986873e8117002c7cb80290802384496e800307e63e640568f8101da4acc0b1919102b61c8c7b8801f1eb23e9406891a10b7a0c0c18482cb1f22467c2c684950c1a106458c843d1f39020e20083fb1f2e460c7cc406583ce0126005802906aa003e0248083001d00e6bb48a3c8037130c517400f8092003c0088f9100363fac07d8039092a130ca408b2f031a048438a871f2eea5e6c2a087d323ad00e6b7b8048803700a40ac8065031a003c00880490a6e006c01c8083898605aa01cc6c100523e44839913f03b6056c753803b010640dc0c1803881073874951403981fa562c0ba401b8a1606da007c049007200a400786c106765b2c0ac886d05aa07646f396c1026a0ddc00880490a6e056c00d809906ce06b433d830d0226022c0c186ef0105026629b86c102e2028428595b90306020e5048a28803700a400786c1067607640ad96cb02b221b416a8de72d8204d41bb80490a6e2cbc51781030a7628243778099061a06aa007c00b009200440078065003600a41aa800b02e20ddc29b86c1165e028428580992ebe534c4168b6d0f7e1a7c25284ae8037002c0ea86c106ba05c41bb8537005212dc1aa839101420ac416a850b013256e47d18ffb21d243e4596813b06da08041368720801f012401c818d0022012429b86c10052003c28580991f463fec82380fb24be05cc25b80b50e5d003e00586c106aa008429b8113271e06c40d693e70cf600d40ce800f02020274b0d40118016012429b86c1005205fc0aa8355020a0044032812502560084089800f02ee00d400d83b301060542007c00b001e0774950869f021212c41d68e7c80cb012401cc4c329010046082817f0d8200a40af8155009214dc2858011290212dc04c800b1ff64214823925f03c606440f08f4b0d3e46642c488088023002c024850b020a05fc360802906aa5b2c0aa818d0022338c7fd9047097a497a008c00b02fe1b040148355004204ac0c680490a160414b65815f02c2055429b83670cf619d496d8617073600440d4834300720e44b60818305620b645048ffb1b06411c87490f922ba215407f82010c0a1cc201cc10502fe00a40b08155009207747dc8ffb208e282492f84b7145d00460c681af1ef200440ee8ffb1d7a3d2c82390e921f2019401c80ff02e608041c7401187225b040088fd302a1041600586c102fe00a41aa96cb02c2012429b835b06ba075433396c105aa04140c680a1033e142c0c18ebd1e9644445048cfd21f10416005817f00520d5436081d52d820d74082923b10123f3a0e0cd8f00d906fe0508364832b5b24515417f801600a41aa817f02d6130c024417f805205840248ea709860fec2009481227244d409592e48207417472c825f20cd0126005802904860d5400588bd290206546ab89970d26040c4cc817f0b7616f41e09423298216bc02487a68207002c4cb869306de024c4b983ab0b1e53042de810329d5065645e899700160ddc45e948106f205fc2dd85bd169a2d4c1e287cb0756567c00588bd2f16401416b417f917a52040bf84b903c105fe01488bd02fe4e141cf899929021e545a183c121b635d48de8f812fa2065480e416b80da0de4597408181ae01bc04081b48153035c022812d2bea4e8423681cd1e1202a40b5419d801e00d20ccca3114fa089c50c402980163ebc01440f99d1e002a014c00b01f244a41fd8e9d25ba002c1fd8e9d07e644849ac9101232a3b6401485bf1d1e1adcbdf93571be61a8405f80bd20de08e4b6582570a66053c88d912f1fce615415b843f09321e0a014d1211e6a4d5c8909359220202fc2f185c522620acc2c3829308b6001c743989f163a09fc78081bf0051063e4cd8045097a25ba0c5c00b01ae011424684930cf611ac23692e307aa28d402c84ed02ce50246df836282df4b6c34c408d84660a4413f83030119037e06b80452d8e50a201fc00b007e00141218045031500fe01f949880935ef41d5403f808a063c00580df0d8213fc0ce81c10092178c22b803f0e9a4b82024c04507da141c024987131421712024c00b0332237402285c5009205ba0ccc00b09fe011478480bb0a2605840da416f82de070c75c83f70332470c1f18bb4838710041fd840322ae451c8e18f2f2f8e4a9442a82571251070627f81bd8aee567a0cec4ff13ca14bc41240858c0e02120ccc1e116622e2419783791279037e00585bb001616f400581930d3a1b0402280d7031e1adc0cc97c51e5e1f1c43381bd1b7a4b8c2d0928128ae09442db8633033a003406f419d81ae0114be288672f8e3cbc42a819d146106f606b80451d9e) (q (ReplayFast.packedGroup 6 0x23433d8143005600bc00e897d02ca02fc11980e501fe5ee4c3540e5817e16943b28632811b27dc0b2800508a500fe01f899880bb00cc00e802b005e25f405892db094d00460fb803300ba467c07280f101e603ac8d081650b56050c022928d0b1a004405f808d020e0824103818130d5041e07280f104f20a9a046c08d0466041c08e83fd0806398c6fa8e8b0e7e39ca08ec00f00ca1204095410790aa08540a28f3d220a436c39f90ae80bb03cc07589f72c6e017408381f7033a011407980eb13ee004405f94ff031e030c08e809f2bfa0a0458e40c38186100c1fb8eb6823b040c2859836820f03cc07592e313ed040e2848d3c80bb03cc07589f701ca00cc017802b003a02c40a1928d02d6158a008c0e501e603ac09a8011028600644fb928d01ae05ac0af848c803300cc015801d233e254c09092db018d004607980eb006646844fb80090b8a161c07280f1017e00ac98a98152b3d003e014800d02c2057c081800f117a62fc0a68d7513ee46840a181232905003e00680190486003c02e858300220f42041c11f010620dcb228c5880bb00a4006800f0032055404c823b00ba051a008c12d291d003e00c8243005200340b080d3020605544fb800f002200240bf823b020e060c1f685c5061a5ea48d08495023a06a4106850708c2063410c83230eda1dd43de87b909a6589c92f81ac820f00a40b089f702fe08ec06981430b4616ac090806b0c82041c095417f808a035c0c8848a801f0034014816113ee040c00781650b5606ac0d0817e83573ab486d812b04be0a8c882417f803208ec0078143020f0f14b884019805200340b080d30206057c26181ab02fe27dc08384011cb214ec75e806b003206c40074019805200340b080d302fe27dc083840102be396429d8ebd00d6130c0d5806d03c605540d684bd020600640d8c1432a1619041e18e69044a2d6200cd1a1003205320bfc4c3035601b4014800d02aa01740d84107805200340b080d30206057c4fb90770a76452c0358107001e050c2d586410255041e006802902c227dc0af90770a76452c26181ab0386031c083806d03c605547f884bd02060044295811d02fe497cbe8903a838701b40d8c36b2ded01ae33d806b0cd506ae00681a1008a00a4069800d02c2121c0d581b11cd20fec94090b48363003424384bd008a078401480d30206057c02181610386071c1fd8261036249c488441c79cb23a4412d83951cf2189475341c3801a121c25e804503c204b401480d30206057c02181610cfa06c472c81e3316506c61fd825d250243820d5c5870c810646235919e8207040c0c488bd2a46130c0f38a2e831300f4bdb8a2a82070034096803d0361003e014800d0086040c0c481ab036228bc0078191036f0024a2e41b1825a00fc4b941ab820600a400681610362037c4fb81ab0e9906c60c4810303ce06440d5c5fb2b3106462e288550e9a17f418184c32c8a44120c4c103005200340b083b913ee037c10a85fd2b31040e014800d02c2010c3ca81030772062420089f7048639e406f84c316ea09045974103805205844df815f0256160c3a683d10742194c2fd90973152040c38d83fb1cd10626014800d02c226fc02183b913ee037c3ca81e707820f142008e791cd2130c11081890bfa2ba2091c9f70aa61544280810d06720534b0e83e92342467c2ce85ab018e16242ed8809025610042f38dfb078a3964721819113ad0046014800d00860684008819d0245068601480d302c227dc02280d7091619ec3354123805200340b08155008627dc00881652f6a46841f694a7029a1254095818d035a100400cc3f124be06847214011805200340b0812313ee00440a180d302aa06a40c6802902c227dc9ef83f1034200640d581ad24be100472141ad880238aa0d5c49507d900661f8811303423fc400c923702fd06a60a688451b160fba0bfc18d24be0fc40d0903a80230034014816101a6048c4fb85c50b3a16242d585a3002248ec095802102fe01940d2cc872a1505fe1e283c129610086010806c82573ab453090da80430f141e08c16802300342c4812b00420fc40d081132c3a17a42fc8a7707ce14b400c817f002201941e283c1066105fe64395e682470f440a1800d005205840aa805d2d8e58dc12a817f00ca048c465417f8986051e25c983680bb0174972817f2ec900660a3914a8017006400540a7814e002a002c0050015067e426800a833b16fc00541838bc2002a0bfc465001505d628d800a82e7144c005416b89da002a02bc05700150506b24800a827749640054135a32a002a092d17700150486ab6800a820b569c00540ffaa3a002a07ed1cf0015034e35a800a818b1a8400540b58d3e002a058c69d001502b634d800a813b1adc005409981ae0fc204bd08d26be4282045d275166d020e1818233214101a6122836b1499010e1aa800a807b0dacb2b400d8052003401e8f9907f638446f992dd26ae056c7b88003017a3d6424d8043008a035c0da848d317e1b7c23688c32fa23e8c7b3853b0349010e0058029007a3e641fd8e11001a056c7ac8df31ee206e49ab80cd25ba000c1aa93591f1a01a41dc804d1f020ad4a368f770086096c22d829303fa1cfc1f0873514061d04062822a809b002c9ab80bf00a602c40a08256807b003400f8e110106003401e80452501) (ReplayFast.packedGroup 6 0xc9c1fd945d059e44aa01bc1e1026a50f47438037062e0a840938ac306f22c1a030c05d00af114c0178028809f026465c84c319c901065dc836b18dd00ce283850f021a1532018c3fd224900be01783f72d8e50e2017c3fd097d00aeb878028800715442a586bd0006058c008c0eb013a37cc91193a88007000c2a5810d0a02050c2a880050022050401789f7005646f40e7806127cd00be07c814107de00c40a681cc805727dc8de806106c5004606980030286004400cc54f23410046001854b021a15444fb91bd0afa034c25384eb2ea60612001c54b0aa2000c33a809d02c627dc086941f0006152c2808551021a27dc06191bd00c2004406d807d07f6133c8a7401187ee100c0b640038cea19ec2a8809d02b212bc0a183ec800307ec019802f0056007405f80bd0022008c07780ed01c6000c004819d02ca46840c996cb04ae00640b0815b00823b1404092db01ce000406680a28083008c001801902c2035c05384928033000c0ce809d0ce6006406b92e309150066008802f017a064c07c814f00ae05a2001c193000500361fb906a8007013c01180ef0022000c052800d20fa0fccb1b9076801b006401180ef009e015c001800d032e0294020801d017a004405a802f006600ac96d80e7013258dc04a81b901f65dd4059872109864bfa00cc02301de013c02b8003001a02f400880e3016a00bc019801d00564b6c0738f0d1dd60264bba87210e5a4aac77f808d2342467c33f801901ea277a046c02301de000c07180111e1a013c02b800d005e02f4019801d00564b6c0738099016a3bacbba87210e5a4aac77f8f4307e63cf47628587009a4dd410b808d06ba3ce2001c0bd0022008c07180ef009e015c05a802f0066007401592db01ce0294078800301d20fdc29f80991dce090c11d81b91aa25dd2052c0bd0022008c077802f0066007401592db01ce46848cf8953018e19fc09081092d9605bc05240b5805e053c05a815b0139015e01780bd0022008c0778033003a00ac96d80e70266015c07ad6cb007103c601780bd0022008c0778033003a00ac96d80e7009e03a429f809907ee0ff4b1b8fed1f2606e405940e9809e00441fe83f72c6e41d2066c3fd07ee14fc06640e7800a154cbfe93e6819b0ddc017801d0132090c11d80390266033407480e7009a3e4a01cc0330056007401c40e9847603340738f8b1efe0e541938bce81cf06ec05981192e623ca4925862a819b58dc7f640ad838a03ec19386e681470ff41fb809920ea41947d8905b027e51b412d90508003008c07180ef002203340fd800d011a3ecc82e8f0d20fa026476b80fb058201043b583df0001023601180e301da03bc0468f1d1e5a3bac193839500da027e2618bce811b008c077800d011a026625c84bd0475023602081970376008c07680ef03f60234b1b80952e6203ec000921b07761cec3159104812b3fd41f98ff0811b06ec0d188d91fc2130c1ca806c8103020489c83f3226902061fe83f72265015e0b08134809f013c096804f022e008c077801101ae154c238800e809f035c249945125c6008c06b848b092619cc0b0809c8047004405e8033005e007402791a101d2011406b802300ae02342fa834101020f54be880bb085627da046c09901d1015e0118281003a00ac01791e301ce00cc02791a1002206742f992fd01e2192c4fb8a3b01ed008e07480450066013c8d08011017a00bc00e8057004600240ce808d212e1064299809f2fa24b5a011c0330056007402b80e901ae011496d804f002202f405f863101fa025451e83630046028204ac01d005600bc04a937500ae013c05f863101fa00cc0b780e901ae011407392db002202f407a802300de129c0698174812b013c2e24057809e03fc2e280ff01d2013c02b96cb0146025202bc045017a02b40028057288e57e204ac01d005600bc9ba80ff01d2035c0228033009e468405e8387020a01bc0c38a631e0e05447a2804308a6025207ac453298503c6017802b003a478c14085ea81d303d4019804f2342067494689f70ca203a4008808d01ce02f4017801d07e212a4083934f25ae0a040a897d101e2055c109410781ea03fe00481932d9503d602785c501ce00cc02791a1002202f405f802f005600749ba963713ee630c22280e901ea162c0bc86bd08a60014783850701fe3de49b181710142045c0118193016a3c1412b845d0f5a134c13f87c10f861edc378810710aa62a457e83f32c4d041ebf895f3002e2a6a07fd6373186567a07ac04f2c6e00cc8d089f731861614087959e81e302f405a80c501a64b4a073c033009e468407a80e713ee03c4946819d0b0e160cad8830281e3035c0a480d70066013c8d080f513ee1d341f840e58806580a052c033003a00ac96d80bd017e00bc9f3986b2fa20a040a8408d88a208e44fb404f811a013c0a18165006600ac00e92db02de0d8414085fe811b02c404e808d00865b2a046c143006600741ea8165000a0064adb404f809e010c02ec14302ca3172027c08d00220594072830301ee0174019804f233e127c2a88953005600bc00e897d014a60342f4815081cb00cc027919f00ba127c4a981212d966262046c01100ba00cc027919f09420114017801d02ca059c0878132809f01740a18011017a0234946804f008a035c0e8408d93ee03d40748a8b00ba))) (q (ReplayFast.packedGroup 6 0xf8c1f9801d0422008c0648e630b9a17740228bf2803300ac00c40579cb616447324051b0223012026c19317ad00f6026803d0c0e2d4c30583ab0c02013e0ce8b4d11320c942c686c114560e7c0278041154d013e9aa83fb27e101361b6803d0c16181c30083250d820eac049804d009e17dc04988c12ef209f49cd829b0cf2478cbbf82cb05c1013e0ce8fd900810136b4985f307ae4d0c5584043807228da008c0110efd00f61b580430ae216342e28043007a3edc1b88571064a182c360860114b6284c42e8040807b0dc40218571064a182c30386c10c02117401e806d008a035c0f0848b077224ec026821900a215dc74d403d80560dc402185570c16180422f81e1007a164439387d700ae24ea01ec45f03c200ac2ab830f0d1e00f439385970fae1fac379832b06ee013a01ec57104820f1449d87e10eee11fc261950f1d36296c01e86a514a9015e022989080a331c401f8ade809f1d2460d9779159d01363eb87e1279a1ddc20681b480870dc430586070c020dac2c686c10086067463880b715bd010e19286c118c6241c6308ad9008317cc9cd827d007e19dc33c86712d52082a01fc8692ef24e6c13e96c10cf2618a01cc19d10a9000e97d8002806f056c001403582b2000a019c161000500be0b180028057034c00140218006057c0a1802b25c636f401080d7091a00bc7cd402b8006008406b815f09250086001803302c6050c0b2858d07a200ac4fb85ab004200dc01a8039060646347aa890f058e0a1415880af1dbe00fc7518e7f2c3209bc19381591c4900fe0338403229a44d4879914904021bec2e7843d0ec21ffc137878900ea186c1be8758807352cc7454037a1b6100c7394035800600840b1803302860f440b2802b056a00d47568eb101c218ec42a825b1cc600ec7058039006e3a8a01cc00302c6050c1e8803300423ab40b2802b1d6210dc0ac80ad1c4900de001814307a2058c010803b1c1600cc7568165006e00e201dc15f000500e6001804317be2cf45f584470232300445e89b8806f000c0b1814307a200cc0108ead02ca00ac758843713ee529c0ac919f02be389424a81011c1603ec06080c71d5d00d600182b50042058c019814307a227dc0b2802b0162163406c840304be003c8a6803b00ee5dcc37a8159235248447f8979b285e0924a25914b215e44d403594a70cfe04048cf4021800605940a180210066058c1fe8401001e3a44240918d00ca067c0d24021842a00841798649193e0f04667403381e6059422b4031ac62130c921402f80b205aa015c5a3247a27da012c1ff0055000606b80450aa602ec22b806f004a0004aa4402ba486567c06b95f5025a59640018089008a14dc9d0806f005614b42358677025a57d406b804302a205ec01780392ed228d402c9479031e114c0b5850b01be030a017c39106ba0b6480685f08057000c9d0867b0ce604b4afa80d7008a010c015886702a243ac8d99607019500ae05e81eb2d5e4d5c0b3402980523914507402985ca00ba00fc44d088e307200bc1130aed00361b58490800f0dcc1b589b08007000c07c80170019000e00380031139005e0148003000e227402e80f907da007c018802b07c6005c0ce800b08a204dc53d852e802f005c5108a59005f0bb442a402b800603e454080f90006001c44e809d0ce601741f68141033a002c11981372e1e00dcacc401f8006001c44e809d0ce6017407c83ed028200ac00f90fd150206740058233006e0664852401f800e017407c83ed225602743398141003e1264019850f1fca1524a0480348053001c2a3854302e9001e02e80032b3200a400180f9005e001c006830326b201f2003c029000600bc00392231ebe47ac9c1805100023452003c029007e03e41fb83fd000e0fb488e4007805200bc0a080f92d8e37ccc6e98bf009a001a01fc0f907ee0ff485296c7214500467dc96c08007017407c813500824b7401f804f001a17142fe801102e6035c0868f3324464ac405e81870005013e9599359013a19c403885c4807f03e40058029009e03b49ac83f707fa00fa027c19d00a603e409a804f0019014e9118051000208da027c00b0bf6196496e8d971e660a9c84985528083017407c802f00520fb409b8041033a195c2fd864b001a0aec53d85768083017401780292f8e0174017802901f20fb409b80570b8a603c9c085870e9a0aba017c0f9005d00ae96e813701ca00aa01fd18f3046447200fc05d003d00c61fb83f307f600a487d91e91d11007e09a8041026a5174018801f05aa050412a820f2d6d007e00f813528ba00c6003824102822d041b58bda803f050412b400d826a018496e803f08a600a41fb803126ae37cc00f80b9290e000400690fd1e6244ac29f8053089210840278ce5224e035c51a81032bfa057469b4053993229941798c148063018401f845300520fdc1fe92dd223a43ec95a8e21084a00c431d8c8d097a326201fc13500c2002c014807d26ae521c029809d0ce606741e892e32f7e00fc06b9313025101f61fb83fd0216447201fc1350a5a0184005802907ee02740628165033a4d5cb638df307a25b2c054912b14ba00fc29c80ce80c304d4030819d02ca02740178673018a00a4325865107da04dcb6198cf022a5cf497197bf000e0e4406b94550a66053c11b9313024e04a406a812f287a) (q (ReplayFast.packedGroup 6 0x389c0d3403d803e2a9c5158035169a06745a982e90286098c01dc193111d00d60008035145601b41e2801f154e56742bd87d910061f843aa816516a60ba413484030c8900d62b88b4f006a052c5ab4035800200ea00fc001003e00141028242803f28ac1428b57003e00d40ce8b5302862d3c3478003007a0eac2ad863f1006201440086f10fde1f9c8b795792d123714a4986c5165a0f741f181c90a0e0784101910f08ba203201ec035033a050c05b40358002007c5ab8a2b169a00d401e8165169e000c0c98b2d073e218c02787eb0c961d54024840304cd00f60008b4d00da0f1401a8b57007a00045a985f700da130c12183d72f7900f600080350b8a15940108b4d16a617dc00f8b5700da18fc40188010fb245bc2b9865b0d8e1b141bb85070986090c9f985511bfe018c6be403580022d3400f8b5700da0eac1e2929f0fb2200c01a941b16a500d61d58165169e554c0008b4d145601b41e2929f0fae1f8c2ac96890069007e5ab801f007e2d3c0c98165007a2d4a01fc001169a00ee515806d0006064c59688630fca1f6401d401f945606745a98143003e2d3a01dc7491685007e000806d003e00e6002819a803f18e42c682f3003e00d60c98b2c803f000401c82f3169e000c1748aa700da0bd4171832504820154020801f016e00fc31783ab007600d494d878d1f063f4425c843b083d0106000889300da54ec042403f80020c945a7885f06fa01541208003112601b42e280b70c5e0eac82f929b0f1a130c0f48e290e6d00f6000801b00720bcc596869305d22a9c03682dd0286007c1e28021004600f42bd929f0432500a01ec7d70fb245bc40186c50c7a141c222844d0aa2090a01cc7f71785006e012803928ba0004002801b048500e60008025145e00e451b8855007a283c01f83c51456064c51481950d2616bc1d586a52f6d00e63608025007a00e4507403f804a090c0128001003500f6012836d145500960c9836b004a001452a802780020812012c36b2b320004a2e8a430d2601b442a80250432009c52b8373007a010442a8025043251743008605007e296a020c6c700d220b201ec00112ea01b41bb80dd14b6293430297db07925ae40df40278002050c2fe8a5900060fc44d18a5b06e625d452683d7008e044a012c02706d600f4012945d004e0de442a8041146e050c51c8431141e02dc1d582bd088a11340c488bd2a4501060008a2f007a0094a2e802706f2215442d8a39078a15ec3eb916f07a65662013ca2b06e60004012945d10aa00f4acc828512ea01b4526802714ae0f24122882310061f843bb950f0892046c31e8d4f2d1e18248d3402790aa009cc078144804b2154020805312ea00040028a5514562934225885d00da56640138a57048a01144018024804f050c01393db14b2014452d40538d9a0106002952303120004acc885506d628bc516844b00820eac0228a3702864f6c51c8051b0fa044a022c3c91a9e04ec047811301420492020c44b10ae476410f80271472200c9fa8a36807b00dc0c98a2880730004a2e85fd03120f5c0878491009100de0c9836b148500ce003884129d601e40c4402faf66217c596400d800201b45a18bc718360894a648693061e18142ac91cb0fba1d6c406826b06ee0032012c21f14b5008e30086050dd5007e51b82f31699007651b8ba92f662d3200cc3d72981004e0508113035d003623081be80030004006909701ae06f2006c0d7000215dcbff400181ae00642e28021001a0004a538012801b035c00c81930b8a0094098818b022e114c00e800f001a007a009c0d70032064c2e280250262062c09683db28ae0084015804501760ca432a838100260b4c153401d81ae00640c985c5004a04c40c5812d291500660ce93db0049004600f8c1508923162005c1650006093400194a10032002c001860100221b04a758fd90aee01041eb9343022600741bc836b07562d8c121849d16e900765a78c691832315403682250a16016a00cc00329c900462fd94e48017002c00181650021002e30094190c0a002c001801197a60dac59c400b80160eacbc58abe80172afc360800b06d62f52005ce2d0bee09f400897788007064c01e86070016182c01e81930b1a008c2c685c50006035c3344003807a064c00197d31485000e0c9858d0b8a1b04300801d0c0216340c98003003217142f9807f00e6069c32b974c803b08cc7a880408033163430086070c1600f40c9801d004600642e240038c021634303860b007a064c001801d077a0064011cd4b2e0100669ef85f30bd219e400c401d833a0d1c60340038c0e007401c801d000608640c9803d0c161b043008023149500760018219032600f43058607003a06746038b3d0442268c565401d8006064c01e860b003a0142011c03f0e3900760018219032600f4360871d0c0200fa001c0030b1a181c305803d0326007497586c1283206740118c050066029c0174033980a1634975823700be00be87b83c317b9008e0ce8f5104661804020401d80a6002e0ce94188007064c01e860b0c22181c309802b0b1a000c2e28c071c4e05e402b91e91be600cc01b92dd0039000e0018033005e00dc96e800b003b00747ba90511f7a3c4c07d80d103721b9a00ec58d0b220f8c1fb8097001e414c09c8fc0800706742c680571cca45a412a82570006) (ReplayFast.packedGroup 6 0x281430006000400d800b06e20dcc56d980f13910006005836b000a050c001800109863152002c00b06d60012000c00100d90016000800700da002c0048639078a0f440078013044a0014181823321360ba45678449002a42ba002c00700120014007801300223084000800b00da0dcc4de84c303263054352800c80230004003800900da00141e2800b001e004c112857b0fbe1ec42248427080e353c047862d022e0dcc8db8803004218f43008d9100221af40d989cb31c2149a008c001001e001c004806d000a0f140058013044a15ec3ef87b10892109c20391b7100618f43008d9106e60fc400898e12ae6044c4e84011800201b44e583d70986315a007d2f900130004003806d0006002c004800f18d63074009802106e618b44e681170a02154c1b881b308ae026c56f400f8006002c0b2800f0096570a007c00300160dcc4e440098012000c013816518a90026000801900d90016000800900da001400380030016004422984c318aa3054009822506e6020ca4691d9008a315a003c00100da001c63380050221001e005819317a21a4c000806d06e20dcc56c89c7022200149f988bd0d4a012c6338507088a3184b6c8c628007006c0078007002e000c2c6800100da171402581108033130c62c400f8326005c9ed80010032006c00b8003001e01b4280809e801f00040ce85fd00da163419282410b66603c0088453001e120486d8587300e39e41fd918321c1000e000801f033a006401580170bfa0074120869700160c3c192801b00da16340118025000616cc05b8477108200cc2ad867921ce211423f8f82804b5264011c001003601b400580050986523a00fc0072ae9007600583730036064c4d8401b86d6002a00cc007001600940ce9424802f002c4c4801706e2002a00bc001002e0014005836b00da130c56b4017a18e566400b8193157d005e00391d300160dc4000819d0016000c1878241237e2b7c56784492fe2141c9f98030800f000400581e70326002c00c8007003a007c00d80190aae002c011836b063e2afca638bdb002e1f7434784611019008e2c68152803b002c00d8225003200140048193298e1f64401836b000e2afc00e8bcf009a233c2258045043e2f5200fc00b00360064316801d8326002c1b58bc68037002c01b8019801612e41e2858d0ae2171400c802300061a5c18785570fca20b42c9950107ba07848fe802b08ba4f142554019801251747db8461140e005ca5e401382ca006a005c0190026007c0c9801b145218e40ce81650086002c51c801d18da5402011c7d91275007600082ea8033004c0db801a8027000400c80050486004c0148023003a064c00f80090b8a130c597821d11220eaa011c001028600b200ec001000a00fc1214019806a004c00c8bb10326007c0098b3706f200745d6816500162ea4045950111da20bc3318728803b007c1bc801305e6007400f80230725006600f819d028600645e18bb903262d0410e80b7075500660c980010bfa007c00c8b2f0986090c1eb9792803300040a185fd033a007c1bc81c10986090c00c801f06f2050c2fe802f07ae53aa01ac013003e00d455e8ab3033a050c55c8ab503261ce2014c001005200b62618b72805300040ce8cc6802700ec01c803b078a007c0238041005a004c014857105222af4b4784030079011e01680132d25010601680132d26004c0208001003e0db4acf850115610106000801f007600b4009802906da567c554804729ca010402784530091011e9fe90210e91010601d802d078a008400f8013005215c42a9854d088a141c472968f03265f8a01dc0012c62004e000803b005a01045bc94c116ce0f2400983ab0bee02ac35282430a16011c0288bb5009e043c02440518d1e5b5449d40478c02000cbc58bb4802700045bc8b6707924a7c3ef87b1008e52ec010804f085e55cc0478012809f008422287570921011e0008b7916ce0f2494f87d722de1b0400f90d92a325404935840704d62cf40bb80a12b6605f2020c00105d600ec00f80470756024c35280410485011e302929f2042476a020c01f05e600b402087d91006211a020c573253e15ec2aa83ab043209f4048403b80020bac0008571005a1714010801f007600148ec824307564a7c3ec880307a21244229907709860e5c3228b78807752640008b7d098612e41218b8d27e622f43528507027a11141d5808716d500b60c98001008200b42fd800900762df41e28165177215c45a08241008e1f843aa826705ba15dc02a85d907a239ca023c001007600240b28bb9008e2df2020c0010012059401d8bb916fa0104023c74916d50106004816500762ee40c98b410d2e09042ab87d70fc60fec2cb402d801200ec0b28193005900ee0c9803a807b407c99882de8077000401d85710016007c0b2803d2a0220b441787d90fce218c5ba83c5253e0eac02082430d4a024a020c001007f130c5ba403d800217ec597899707ae066a01dc0010ae2002c0b282eb157e01eca72403586da007e000806d0072007c5538035169a06745a98a2b05d2050c5a78b5727fa20143a8803d0076099a01ec01f154e00d45a6819d16a628ac0a18b4f05d22d5c9fe88050ea200f410c87e700061a3c181825d0f9e16640c983ab07ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40310 : (runProg 6 (evenMask 217) (s40310,get4 s40310 0) p40310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h76 h84 h90 h93 h96 h100 h102 h103 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u108 := (R u44 Z2242 44)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40310 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,Z7295,(R u1 Z4 1)⟩,⟨(R u1 Z823 1),Z5044,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5491,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2825,Z6732,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4211 u102 102),Z7473,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1067 93),(R Z5162 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u44 Z2151 44),(R Z5712 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6822,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4443 u96 96),(R Z7692 u28 28),(R u1 Z405 1)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5279,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u126 Z2390 126),Z5827,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,Z6931,Z3373,Z3373⟩⟩,⟨⟨Z632,(R Z4919 u84 84),Z632,Z632⟩,⟨Z1578,(R Z5383 u90 90),Z1578,Z1578⟩,⟨Z2596,(R Z6194 u28 28),Z2596,Z2596⟩,⟨Z3579,Z7102,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3862,Z7335,(R u65 Z24 65)⟩,⟨Z875,(R Z5068 u84 84),Z875,Z875⟩,⟨Z1928,(R (R Z5607 u96 96) u102 102),Z1928,Z1928⟩,⟨Z2855,Z6753,Z2855,Z2855⟩⟩,⟨⟨(R Z296 u102 102),(R Z4275 u90 90),Z7517,(R Z296 u102 102)⟩,⟨Z1114,(R Z5188 u84 84),Z1114,Z1114⟩,⟨Z2230,(R Z5741 u102 102),Z2230,Z2230⟩,⟨(R u121 Z3048 121),(R Z6847 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z463 u12 12),(R Z4546 u102 102),(R Z7743 u28 28),(R Z463 u12 12)⟩,⟨(R u30 Z1305 30),Z5302,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2434,Z5868,Z2434,Z2434⟩,⟨Z3424,Z6976,Z3424,Z3424⟩⟩,⟨⟨Z685,(R Z4944 u90 90),Z685,Z685⟩,⟨(R u1 Z1672 1),(R Z5399 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2644 116),Z6330,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3661,Z7162,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4070 u96 96),Z7378,(R u1 Z40 1)⟩,⟨Z926,(R (R Z5087 u84 84) u90 90),Z926,Z926⟩,⟨(R u7 Z1996 7),(R Z5623 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6773,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4304 u90 90),Z7581,(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),Z5212,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z5764,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3211,Z6884,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z522 76),Z4623,Z7797,(R u76 Z522 76)⟩,⟨Z1376,(R Z5326 u90 90),Z1376,Z1376⟩,⟨(R (R Z2478 u46 46) u64 64),Z6002,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3491,Z7016,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z719 7),(R Z4982 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1723 36),(R Z5415 u90 90),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6494 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3737,Z7210,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4147 u84 84) u102 102),Z7427,Z88⟩,⟨Z982,(R (R Z5126 u84 84) u96 96),Z982,Z982⟩,⟨(R u57 Z2089 57),(R Z5639 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),(R Z6796 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4358,Z7613,(R u7 Z344 7)⟩,⟨Z1187,(R Z5245 u96 96),Z1187,Z1187⟩,⟨Z2326,Z5796,Z2326,Z2326⟩,⟨Z3319,Z6905,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z586 76),Z4702,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5367 u90 90) u102 102),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u121 Z2541 121),Z6110,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3525,(R Z7058 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z758,Z5013,Z758,Z758⟩,⟨(R u36 Z1771 36),(R Z5462 u102 102),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2757,Z6654,Z2757,Z2757⟩,⟨Z3783,Z7243,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,Z7301,(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z5052,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1873,Z5504,Z1873,Z1873⟩,⟨Z2834,Z6737,Z2834,Z2834⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4239,Z7493,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1078 30),(R Z5169 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2180,(R Z5718 u102 102),Z2180,Z2180⟩,⟨(R u57 Z3020 57),(R Z6829 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4450 u96 96),Z7713,(R u65 Z422 65)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5285,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2402,Z5838,Z2402,Z2402⟩,⟨Z3382,Z6939,Z3382,Z3382⟩⟩,⟨⟨(R u93 Z644 93),(R Z4924 u96 96),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1594 93),(R Z5387 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2605,Z6214,Z2605,Z2605⟩,⟨Z3613,Z7117,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,Z7345,(R u65 Z28 65)⟩,⟨Z885,(R (R Z5073 u84 84) u90 90),Z885,Z885⟩,⟨(R Z1947 u54 54),(R Z5611 u96 96),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2864,Z6758,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z304 7),(R Z4280 u90 90),(R Z7530 u28 28),(R u7 Z304 7)⟩,⟨(R Z1124 u94 94),(R (R Z5197 u90 90) u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2235,(R Z5748 u102 102),Z2235,Z2235⟩,⟨(R u121 Z3058 121),Z6856,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z473,Z4570,(R Z7749 u28 28),Z473⟩,⟨(R Z1362 u28 28),Z5310,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2443,Z5954,Z2443,Z2443⟩,⟨Z3430,Z6985,Z3430,Z3430⟩⟩,⟨⟨Z696,(R Z4948 u90 90),Z696,Z696⟩,⟨(R u65 Z1694 65),(R Z5403 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2648 116),Z6374,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3671,Z7177,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4086,Z7391,(R u1 Z44 1)⟩,⟨Z942,(R Z5097 u84 84),Z942,Z942⟩,⟨(R u36 Z2042 36),(R Z5627 u96 96),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2908,Z6779,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z330 71),(R Z4311 u90 90),(R Z7588 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z5216,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z5772,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6888,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z529 76),Z4647,Z7803,(R u76 Z529 76)⟩,⟨Z1381,(R (R Z5344 u90 90) u96 96),Z1381,Z1381⟩,⟨Z2495,Z6026,Z2495,Z2495⟩,⟨Z3503,Z7026,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z725 7),(R Z4986 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R Z5433 u96 96),Z1729,Z1729⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z6538 u28 28),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨Z3752,Z7219,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4162 u84 84),(R Z7445 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5146 u84 84) u102 102),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2115 121),(R Z5643 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2949 121),Z6801,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4367,Z7624,(R u71 Z364 71)⟩,⟨Z1195,(R Z5261 u102 102),Z1195,Z1195⟩,⟨Z2334,Z5801,Z2334,Z2334⟩,⟨Z3325,Z6911,Z3325,Z3325⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4716,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5371 u90 90) u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2548 121),Z6126,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3547,Z7068,Z3547,Z3547⟩⟩,⟨⟨(R Z783 u12 12),Z5019,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5467,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2766 u125 125),Z6715,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3789,(R Z7254 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,Z7309,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R Z5058 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,(R (R Z5599 u96 96) u102 102),Z1894,Z1894⟩,⟨Z2842,Z6743,Z2842,Z2842⟩⟩,⟨⟨Z267,(R Z4255 u90 90),Z7501,Z267⟩,⟨(R u30 Z1084 30),(R Z5175 u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2187,(R Z5725 u102 102),Z2187,Z2187⟩,⟨(R u57 Z3030 57),Z6834,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4459 u96 96),Z7724,(R u65 Z430 65)⟩,⟨(R u57 Z1251 57),Z5289,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2423,Z5842,Z2423,Z2423⟩,⟨Z3388,Z6951,Z3388,Z3388⟩⟩,⟨⟨Z654,Z4933,Z654,Z654⟩,⟨(R Z1604 u96 96),(R Z5391 u90 90),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2632,Z6258,Z2632,Z2632⟩,⟨Z3637,Z7140,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R Z7354 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5079 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z5615 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2874 u103 103),Z6764,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4288 u90 90),Z7545,(R u7 Z314 7)⟩,⟨Z1129,(R Z5201 u90 90),Z1129,Z1129⟩,⟨(R Z2239 u108 108),(R Z5752 u102 102),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3071,Z6862,Z3071,Z3071⟩⟩,⟨⟨Z484,Z4582,(R Z7762 u28 28),Z484⟩,⟨(R Z1366 u28 28),(R Z5318 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2451 u103 103),Z5970,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3446,(R Z6994 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z703 u94 94),(R Z4953 u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1701 65),(R Z5407 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,Z6418,Z2656,Z2656⟩,⟨Z3677,Z7195,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4124 u84 84),Z7404,(R u65 Z64 65)⟩,⟨(R Z964 u84 84),(R (R Z5118 u84 84) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2076,(R Z5631 u96 96),Z2076,Z2076⟩,⟨(R u116 Z2916 116),(R Z6783 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4327 u102 102),(R Z7592 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R Z5237 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5777,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3257,Z6892,Z3257,Z3257⟩⟩,⟨⟨(R u76 Z573 76),Z4663,Z7820,(R u76 Z573 76)⟩,⟨Z1391,(R (R Z5348 u90 90) u96 96),Z1391,Z1391⟩,⟨(R (R Z2505 u108 108) u128 128),Z6042,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3510,Z7040,Z3510,Z3510⟩⟩,⟨⟨(R u71 Z740 71),(R Z4990 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5437 u96 96),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6566 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3759,Z7226,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4183 u84 84),Z7454,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1047 u29 29),(R Z5151 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u121 Z2123 121),(R Z5647 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2955 121),(R Z6808 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4431 u96 96),Z7660,(R u71 Z368 71)⟩,⟨Z1199,(R Z5266 u102 102),Z1199,Z1199⟩,⟨(R Z2344 u125 125),Z5812,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3335,Z6919,Z3335,Z3335⟩⟩,⟨⟨Z599,(R Z4904 u84 84),Z599,Z599⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5375 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2560,Z6142,Z2560,Z2560⟩,⟨Z3566,Z7077,Z3566,Z3566⟩⟩,⟨⟨(R u76 Z795 76),Z5031,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u36 Z1819 36),Z5474,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2771 u125 125),Z6719,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3805,Z7267,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,Z7324,(R u65 Z20 65)⟩,⟨Z864,(R Z5064 u84 84),Z864,Z864⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5603 u96 96) u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2850,Z6749,Z2850,Z2850⟩⟩,⟨⟨Z285,(R (R Z4264 u90 90) u96 96),(R Z7512 u28 28),Z285⟩,⟨Z1103,(R Z5182 u84 84),Z1103,Z1103⟩,⟨(R u44 Z2196 44),(R Z5735 u102 102),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u57 Z3034 57),(R Z6841 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z459,(R Z4527 u102 102),(R Z7735 u28 28),Z459⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5296,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2428,Z5850,Z2428,Z2428⟩,⟨Z3415,Z6963,Z3415,Z3415⟩⟩,⟨⟨Z679,(R (R Z4939 u90 90) u96 96),Z679,Z679⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5395 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2638 u52 52),Z6306,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3647,Z7153,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4056,Z7370,(R u1 Z36 1)⟩,⟨(R Z915 u90 90),(R (R Z5083 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1990 7),(R Z5619 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,Z6768,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z318 71),(R Z4298 u90 90),Z7551,(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z5205 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z5758,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u126 Z3204 126),Z6868,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4607,Z7777,(R Z515 u12 12)⟩,⟨Z1372,(R Z5322 u90 90),Z1372,Z1372⟩,⟨(R u44 Z2459 44),Z5986,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3470,Z7004,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z710 7),Z4963,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R Z5411 u90 90),Z1712,Z1712⟩,⟨(R u116 Z2693 116),(R Z6454 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3713,Z7204,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4131 u84 84),Z7415,(R u65 Z68 65)⟩,⟨Z969,(R (R Z5122 u84 84) u96 96),Z969,Z969⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z5635 u96 96),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R Z2928 u128 128),Z6788,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4342,Z7606,(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R Z5241 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2321 u61 61),Z5786,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6896,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z578 76),Z4679,Z7831,(R u76 Z578 76)⟩,⟨(R u93 Z1484 93),(R (R Z5363 u90 90) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u57 Z2512 57),Z6070,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3519,Z7048,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z748 71),(R Z5007 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1763 u102 102),(R Z5441 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2745 u61 61),Z6610,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3776,Z7237,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4192 u90 90),Z7465,(R u76 Z178 76)⟩,⟨(R u93 Z1054 93),(R Z5157 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2131,(R Z5651 u96 96),Z2131,Z2131⟩,⟨(R u121 Z2962 121),Z6813,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R Z4436 u96 96),Z7679,Z387⟩,⟨Z1205,Z5271,Z1205,Z1205⟩,⟨(R u126 Z2377 126),Z5818,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,Z6924,Z3353,Z3353⟩⟩,⟨⟨(R Z625 u29 29),(R Z4912 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1560,(R Z5379 u90 90),Z1560,Z1560⟩,⟨(R (R Z2585 u54 54) u58 58),Z6178,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3572,Z7094,Z3572,Z3572⟩⟩,⟨⟨(R Z808 u96 96),Z5039,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u36 Z1825 36),Z5481,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2809 126),Z6725,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3818,Z7278,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R Z7297 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z828 1),Z5045,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5492,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2826,Z6733,Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4215,Z7474,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,(R Z5163 u84 84),Z1072,Z1072⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5714 u102 102),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6823,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4445 u96 96),Z7705,(R u65 Z415 65)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5282,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u126 Z2393 126),Z5830,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3375,Z6932,Z3375,Z3375⟩⟩,⟨⟨(R u93 Z635 93),(R Z4920 u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1590 93),(R Z5384 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u116 Z2598 116),Z6198,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3609,Z7106,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,Z7337,(R u65 Z25 65)⟩,⟨Z877,(R Z5069 u84 84),Z877,Z877⟩,⟨Z1931,(R Z5608 u96 96),Z1931,Z1931⟩,⟨Z2856,(R Z6754 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R Z297 u102 102),(R Z4276 u90 90),(R Z7523 u28 28),(R Z297 u102 102)⟩,⟨Z1115,(R Z5191 u84 84),Z1115,Z1115⟩,⟨Z2232,(R Z5742 u102 102),Z2232,Z2232⟩,⟨(R u121 Z3055 121),Z6848,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4551 u102 102),(R Z7745 u28 28),(R Z464 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5304,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2437,Z5869,Z2437,Z2437⟩,⟨Z3425,Z6977,Z3425,Z3425⟩⟩,⟨⟨Z687,(R Z4945 u90 90),Z687,Z687⟩,⟨(R u1 Z1677 1),(R Z5400 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2645 116),Z6358,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3663,Z7164,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4071 u96 96),Z7380,(R u1 Z41 1)⟩,⟨Z935,(R (R Z5089 u84 84) u96 96),Z935,Z935⟩,⟨(R u7 Z1997 7),(R Z5624 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6774,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4306 u90 90),Z7582,(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),Z5213,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z5766,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3231,Z6885,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z523 76),Z4627,Z7798,(R u76 Z523 76)⟩,⟨Z1377,(R (R (R Z5341 u90 90) u96 96) u102 102),Z1377,Z1377⟩,⟨Z2482,Z6006,Z2482,Z2482⟩,⟨Z3498,Z7017,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),(R Z4983 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1724 36),(R Z5416 u90 90),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6502,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3738,Z7215,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4150 u84 84),(R Z7434 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5138 u84 84) u102 102),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2095 57),(R Z5640 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2946 57),Z6798,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4359,Z7615,(R u71 Z361 71)⟩,⟨Z1189,(R Z5246 u96 96),Z1189,Z1189⟩,⟨Z2328,Z5798,Z2328,Z2328⟩,⟨Z3321,Z6906,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z589 76),Z4704,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5368 u90 90) u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u121 Z2542 121),Z6114,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,Z7060,Z3534,Z3534⟩⟩,⟨⟨Z774,Z5014,Z774,Z774⟩,⟨(R u36 Z1773 36),Z5464,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2758,Z6686,Z2758,Z2758⟩,⟨Z3784,Z7247,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3831,Z7302,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),Z5054,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,Z5506,Z1879,Z1879⟩,⟨Z2836,Z6740,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4243,Z7494,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z5170 u84 84),Z1079,Z1079⟩,⟨(R Z2183 u108 108),(R Z5719 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z3021 57),Z6831,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4451 u96 96),Z7715,(R u65 Z424 65)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5286,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2404,Z5839,Z2404,Z2404⟩,⟨Z3384,Z6940,Z3384,Z3384⟩⟩,⟨⟨Z647,Z4927,Z647,Z647⟩,⟨(R u93 Z1595 93),(R Z5388 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2611,Z6234,Z2611,Z2611⟩,⟨Z3616,Z7121,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,Z7346,(R u65 Z29 65)⟩,⟨Z887,(R (R (R Z5075 u84 84) u90 90) u96 96),Z887,Z887⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5612 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2866,Z6759,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z305 7),(R Z4283 u90 90),Z7532,(R u7 Z305 7)⟩,⟨(R Z1126 u94 94),(R Z5198 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2236 u108 108),(R Z5749 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 Z3059 121),Z6857,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4572,(R Z7751 u28 28),(R u76 Z477 76)⟩,⟨(R Z1363 u28 28),Z5311,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2446,Z5958,Z2446,Z2446⟩,⟨Z3441,Z6986,Z3441,Z3441⟩⟩,⟨⟨(R Z699 u94 94),(R Z4949 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5404 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2649 116),Z6382,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3672,Z7182,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4087,Z7398,(R u1 Z45 1)⟩,⟨Z943,(R Z5098 u84 84),Z943,Z943⟩,⟨Z2044,(R Z5628 u96 96),Z2044,Z2044⟩,⟨(R u116 Z2910 116),Z6780,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4318 u96 96),(R Z7589 u28 28),(R (R u71 Z333 71) u103 103)⟩,⟨(R u71 Z1163 71),Z5219,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5774,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6889,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z531,Z4651,Z7809,Z531⟩,⟨Z1385,(R (R Z5345 u90 90) u96 96),Z1385,Z1385⟩,⟨(R (R Z2501 u108 108) u128 128),Z6030,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3505,Z7028,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z733 71),(R Z4987 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1737,(R Z5434 u96 96),Z1737,Z1737⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z6542 u28 28),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨Z3754,Z7220,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4170 u84 84),(R Z7446 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R Z5148 u84 84),Z1023,Z1023⟩,⟨(R u121 Z2117 121),(R Z5644 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2951 121),Z6803,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4427 u96 96) u102 102),(R Z7633 u28 28),(R u71 Z365 71)⟩,⟨Z1196,(R Z5262 u102 102),Z1196,Z1196⟩,⟨Z2336,Z5803,Z2336,Z2336⟩,⟨Z3326,Z6912,Z3326,Z3326⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4719,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5372 u90 90) u102 102),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u121 Z2550 121),(R Z6130 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3550,(R Z7072 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z785 76),Z5020,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5470,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2767 u125 125),Z6716,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3792,Z7260,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3839,Z7314,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R Z5060 u84 84) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,(R (R Z5600 u96 96) u102 102),Z1897,Z1897⟩,⟨Z2843,Z6745,Z2843,Z2843⟩⟩,⟨⟨Z268,(R (R Z4261 u90 90) u96 96),(R Z7502 u28 28),Z268⟩,⟨Z1088,(R Z5176 u84 84),Z1088,Z1088⟩,⟨(R Z2188 u108 108),(R Z5728 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u57 Z3031 57),Z6838,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4463 u96 96),Z7726,(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5292,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2424,Z5844,Z2424,Z2424⟩,⟨Z3390,Z6952,Z3390,Z3390⟩⟩,⟨⟨Z657,Z4935,Z657,Z657⟩,⟨(R u30 Z1608 30),(R Z5392 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2634 u52 52),Z6294,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3639,Z7145,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R Z7355 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5080 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R Z5616 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2875 u103 103),Z6765,(R Z2875 u103 103),(R Z2875 u103 103)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4291 u90 90),Z7546,(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R Z5202 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2240 u108 108),Z5754,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6863,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4587,Z7769,(R Z491 u90 90)⟩,⟨Z1368,(R Z5319 u90 90),Z1368,Z1368⟩,⟨(R Z2452 u103 103),Z5974,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3447,(R Z6995 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z704 u94 94),(R Z4955 u102 102),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5408 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,Z6422,Z2658,Z2658⟩,⟨Z3696,Z7197,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4126 u84 84) u90 90),Z7406,(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R (R Z5119 u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z5632 u96 96),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R u116 Z2917 116),Z6785,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4330,(R Z7594 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z5238 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5778,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6893,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),Z4666,Z7822,(R u76 Z574 76)⟩,⟨Z1393,(R (R Z5349 u90 90) u96 96),Z1393,Z1393⟩,⟨(R (R Z2506 u108 108) u128 128),Z6046,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3512,Z7041,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z742 71),(R Z5002 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5438 u96 96),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6582,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3762,Z7227,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z141,(R Z4184 u84 84),Z7456,Z141⟩,⟨(R Z1049 u29 29),(R Z5152 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2125 121),(R Z5648 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2956 121),Z6810,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4432 u96 96),Z7662,(R u71 Z369 71)⟩,⟨Z1200,Z5268,Z1200,Z1200⟩,⟨(R Z2345 u125 125),Z5814,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3339,Z6920,Z3339,Z3339⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4905 u84 84) u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5376 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6150,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3568,Z7087,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z797 76),Z5034,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5477,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u126 Z2800 126),Z6720,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3806,Z7271,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,Z7326,(R u65 Z21 65)⟩,⟨Z866,(R Z5065 u84 84),Z866,Z866⟩,⟨(R (R Z1921 u102 102) u103 103),(R (R Z5604 u96 96) u102 102),(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,⟨Z2851,Z6750,Z2851,Z2851⟩⟩,⟨⟨Z287,(R (R Z4271 u90 90) u102 102),Z7514,Z287⟩,⟨Z1105,(R Z5183 u84 84),Z1105,Z1105⟩,⟨(R u44 Z2198 44),(R Z5736 u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u121 Z3045 121),(R Z6842 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z460,(R Z4531 u102 102),(R Z7736 u28 28),Z460⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5298,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2430,Z5852,Z2430,Z2430⟩,⟨Z3417,Z6964,Z3417,Z3417⟩⟩,⟨⟨Z680,(R (R Z4941 u90 90) u102 102),Z680,Z680⟩,⟨Z1659,(R Z5396 u90 90),Z1659,Z1659⟩,⟨(R u116 Z2640 116),(R Z6310 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3649,Z7155,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4058 u90 90),Z7372,(R u1 Z37 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5084 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z5620 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,(R Z6769 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z319 71),(R Z4299 u90 90),(R Z7568 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z5206 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2245 44),Z5759,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u126 Z3205 126),Z6869,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z517 u12 12),Z4610,Z7779,(R Z517 u12 12)⟩,⟨Z1373,(R Z5323 u90 90),Z1373,Z1373⟩,⟨(R u44 Z2461 44),(R Z5990 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3471,Z7009,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z713 7),Z4964,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1713 36),(R Z5412 u90 90),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R u116 Z2694 116),Z6462,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3727,Z7207,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4138 u84 84) u96 96),Z7416,(R u65 Z69 65)⟩,⟨Z971,(R (R Z5123 u84 84) u96 96),Z971,Z971⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5636 u96 96),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u57 Z2939 57),Z6793,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4343,Z7607,(R u7 Z341 7)⟩,⟨Z1177,(R Z5242 u96 96),Z1177,Z1177⟩,⟨Z2322,Z5788,Z2322,Z2322⟩,⟨(R Z3263 u125 125),Z6898,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u76 Z580 76),Z4683,Z7834,(R u76 Z580 76)⟩,⟨(R u93 Z1485 93),(R (R Z5364 u90 90) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u57 Z2518 57),Z6082,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3521,Z7052,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z749 71),(R Z5008 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5442 u96 96),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2746,Z6626,Z2746,Z2746⟩,⟨Z3778,Z7240,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4195,Z7468,(R (R Z190 u84 84) u100 100)⟩,⟨Z1056,(R Z5158 u84 84),Z1056,Z1056⟩,⟨Z2136,(R Z5652 u96 96),Z2136,Z2136⟩,⟨(R u121 Z2963 121),Z6817,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4437 u96 96),(R Z7689 u28 28),(R u1 Z389 1)⟩,⟨Z1207,Z5272,Z1207,Z1207⟩,⟨(R u126 Z2380 126),Z5820,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3355,Z6925,Z3355,Z3355⟩⟩,⟨⟨(R u93 Z628 93),(R Z4914 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1571,(R Z5380 u90 90),Z1571,Z1571⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6182,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3574,(R Z7097 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z811,Z5040,Z811,Z811⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5483,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u126 Z2813 126),Z6726,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3823,Z7284,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,Z7299,(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z5046,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u36 Z1841 36) u52 52),Z5495,(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,⟨Z2827,Z6735,Z2827,Z2827⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4219,Z7480,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5165 u84 84),Z1076,Z1076⟩,⟨Z2167,(R Z5715 u102 102),Z2167,Z2167⟩,⟨Z3018,Z6824,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),(R Z4447 u96 96),Z7707,(R u65 Z418 65)⟩,⟨(R Z1231 u84 84),Z5283,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2396 u102 102),Z5833,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3376,(R Z6936 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u93 Z637 93),(R Z4921 u90 90),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1591 93),(R Z5385 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u116 Z2599 116),Z6202,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3610,Z7107,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,Z7338,(R u65 Z26 65)⟩,⟨Z879,(R Z5071 u84 84),Z879,Z879⟩,⟨Z1937,(R Z5609 u96 96),Z1937,Z1937⟩,⟨Z2860,Z6756,Z2860,Z2860⟩⟩,⟨⟨(R Z298 u102 102),(R Z4278 u90 90),(R Z7524 u28 28),(R Z298 u102 102)⟩,⟨Z1121,(R Z5193 u90 90),Z1121,Z1121⟩,⟨Z2233,(R Z5745 u102 102),Z2233,Z2233⟩,⟨(R u121 Z3056 121),Z6849,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4554,(R Z7747 u28 28),(R u76 Z467 76)⟩,⟨Z1341,Z5307,Z1341,Z1341⟩,⟨Z2439,Z5871,Z2439,Z2439⟩,⟨Z3427,Z6981,Z3427,Z3427⟩⟩,⟨⟨Z689,(R Z4946 u90 90),Z689,Z689⟩,⟨(R u65 Z1689 65),(R Z5401 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2646 116),(R Z6362 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3668,Z7166,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4079 u102 102),Z7383,(R u1 Z42 1)⟩,⟨Z938,(R Z5094 u84 84),Z938,Z938⟩,⟨Z2030,(R Z5625 u96 96),Z2030,Z2030⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6776,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4307 u90 90),Z7583,(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),Z5214,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2254 44),Z5768,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6886,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),Z4635,Z7800,(R u76 Z525 76)⟩,⟨Z1378,(R (R Z5342 u90 90) u96 96),Z1378,Z1378⟩,⟨Z2484,Z6010,Z2484,Z2484⟩,⟨Z3500,Z7022,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z722 7),(R Z4984 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1726 36),(R Z5417 u90 90),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6506,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨Z3739,Z7216,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4154 u84 84),Z7437,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5141 u84 84) u102 102),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z2102 57),(R Z5641 u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2947 57),Z6799,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4362,Z7617,(R u71 Z362 71)⟩,⟨Z1193,(R Z5258 u102 102),Z1193,Z1193⟩,⟨Z2330,Z5799,Z2330,Z2330⟩,⟨Z3323,Z6909,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z593 76),Z4711,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5369 u90 90) u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u121 Z2544 121),Z6118,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3545,Z7061,Z3545,Z3545⟩⟩,⟨⟨(R Z779 u12 12),Z5015,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1791,Z5465,Z1791,Z1791⟩,⟨Z2761,Z6713,Z2761,Z2761⟩,⟨Z3786,(R Z7250 u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,Z7304,(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z5056,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,Z5508,Z1885,Z1885⟩,⟨Z2837,Z6741,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4251,Z7496,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1081 30),(R Z5172 u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2185 u108 108),(R Z5722 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u57 Z3022 57),Z6832,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4455 u96 96),Z7717,(R u65 Z427 65)⟩,⟨Z1235,Z5287,Z1235,Z1235⟩,⟨Z2407,Z5840,Z2407,Z2407⟩,⟨Z3385,Z6941,Z3385,Z3385⟩⟩,⟨⟨Z652,Z4931,Z652,Z652⟩,⟨Z1597,(R Z5389 u90 90),Z1597,Z1597⟩,⟨Z2613,Z6242,Z2613,Z2613⟩,⟨Z3620,Z7123,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,Z7347,(R u65 Z30 65)⟩,⟨Z897,(R (R (R Z5077 u84 84) u90 90) u102 102),Z897,Z897⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5613 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2869,Z6761,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z306 7),(R Z4284 u90 90),Z7539,(R u7 Z306 7)⟩,⟨(R Z1127 u94 94),(R Z5199 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2237 u108 108),(R Z5750 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 Z3060 121),Z6858,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4575,(R Z7754 u28 28),(R u76 Z479 76)⟩,⟨(R Z1364 u28 28),(R (R Z5314 u90 90) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2448 u103 103),Z5962,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3443,Z6987,Z3443,Z3443⟩⟩,⟨⟨(R Z701 u94 94),(R Z4950 u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1698 65),(R Z5405 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2651,Z6402,Z2651,Z2651⟩,⟨Z3674,Z7183,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4094,Z7400,(R u65 Z62 65)⟩,⟨Z954,(R (R (R Z5116 u84 84) u96 96) u102 102),Z954,Z954⟩,⟨(R u36 Z2047 36),(R Z5629 u96 96),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u116 Z2911 116),Z6781,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z334,(R Z4319 u96 96),(R Z7590 u28 28),Z334⟩,⟨(R u71 Z1165 71),Z5220,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2295,Z5775,Z2295,Z2295⟩,⟨Z3254,Z6890,Z3254,Z3254⟩⟩,⟨⟨Z535,Z4654,Z7811,Z535⟩,⟨Z1386,(R (R Z5346 u90 90) u96 96),Z1386,Z1386⟩,⟨(R (R Z2503 u108 108) u128 128),Z6034,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3506,Z7037,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z736 71),(R Z4988 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,(R Z5435 u96 96),Z1746,Z1746⟩,⟨Z2719,(R Z6550 u28 28),Z2719,Z2719⟩,⟨Z3756,Z7221,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4174 u84 84),(R Z7447 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1044 u29 29),(R Z5149 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2119 121),(R Z5645 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2952 121),Z6805,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4428 u96 96) u102 102),Z7636,(R u71 Z366 71)⟩,⟨Z1197,(R Z5264 u102 102),Z1197,Z1197⟩,⟨Z2339,Z5805,Z2339,Z2339⟩,⟨Z3328,Z6916,Z3328,Z3328⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4727,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5373 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2551 121),Z6134,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3563,Z7074,Z3563,Z3563⟩⟩,⟨⟨Z788,Z5021,Z788,Z788⟩,⟨(R (R Z1816 u100 100) u103 103),Z5471,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R Z2769 u125 125),Z6717,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3801,Z7265,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3841,Z7320,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R Z5062 u84 84) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,(R (R Z5601 u96 96) u102 102),Z1914,Z1914⟩,⟨Z2848,Z6747,Z2848,Z2848⟩⟩,⟨⟨Z269,(R (R Z4262 u90 90) u96 96),Z7505,Z269⟩,⟨(R u30 Z1093 30),(R Z5180 u84 84),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2189,(R Z5730 u102 102),Z2189,Z2189⟩,⟨(R u57 Z3032 57),(R Z6839 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z436,(R Z4467 u96 96),(R Z7733 u28 28),Z436⟩,⟨(R u121 Z1276 121),Z5294,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2426,Z5845,Z2426,Z2426⟩,⟨Z3412,Z6954,Z3412,Z3412⟩⟩,⟨⟨(R u30 Z658 30),Z4936,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1614,(R Z5393 u90 90),Z1614,Z1614⟩,⟨(R Z2635 u52 52),Z6298,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3644,Z7146,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3898,(R Z7357 u28 28),(R u65 Z34 65)⟩,⟨(R Z913 u84 84),(R (R Z5081 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1986 7),(R Z5617 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2876 u103 103),Z6766,(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4294 u90 90),Z7547,(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z5203 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2241,Z5755,Z2241,Z2241⟩,⟨(R u116 Z3106 116),Z6864,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z493,Z4594,Z7771,Z493⟩,⟨Z1369,(R Z5320 u90 90),Z1369,Z1369⟩,⟨(R Z2453 u103 103),Z5978,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3449,(R Z6996 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z705,Z4957,Z705,Z705⟩,⟨(R u65 Z1704 65),(R Z5409 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,Z6430,Z2659,Z2659⟩,⟨Z3708,Z7199,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4127 u84 84) u90 90),Z7412,(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R (R Z5120 u84 84) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z5633 u96 96),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨Z2920,Z6786,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z338 7),Z4331,(R Z7596 u28 28),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z5239 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5782,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6894,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z575 76),Z4671,Z7824,(R u76 Z575 76)⟩,⟨(R u76 Z1430 76),(R (R Z5350 u90 90) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2507,Z6050,Z2507,Z2507⟩,⟨Z3515,Z7042,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z745 71),(R Z5005 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5439 u96 96),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6602,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3763,Z7232,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4187 u84 84),Z7461,(R u36 Z160 36)⟩,⟨(R u93 Z1051 93),(R Z5155 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2126 121),(R Z5649 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2957 121),Z6811,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4434 u96 96),Z7667,(R u71 Z370 71)⟩,⟨Z1201,Z5269,Z1201,Z1201⟩,⟨(R Z2346 u125 125),Z5816,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3351,Z6921,Z3351,Z3351⟩⟩,⟨⟨Z621,(R (R Z4908 u84 84) u96 96),Z621,Z621⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5377 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6166,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3569,Z7088,Z3569,Z3569⟩⟩,⟨⟨Z799,Z5036,Z799,Z799⟩,⟨(R u36 Z1822 36),Z5479,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 Z2803 126),Z6723,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3808,Z7273,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,Z7327,(R u65 Z22 65)⟩,⟨Z868,(R Z5066 u84 84),Z868,Z868⟩,⟨(R Z1923 u103 103),(R (R Z5605 u96 96) u102 102),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2852,Z6751,Z2852,Z2852⟩⟩,⟨⟨Z290,(R (R Z4272 u90 90) u102 102),Z7515,Z290⟩,⟨Z1108,(R Z5184 u84 84),Z1108,Z1108⟩,⟨Z2207,(R Z5738 u102 102),Z2207,Z2207⟩,⟨(R u121 Z3046 121),(R Z6843 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4539 u102 102),(R Z7741 u28 28),(R Z461 u12 12)⟩,⟨(R u30 Z1293 30),Z5300,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2431,Z5864,Z2431,Z2431⟩,⟨Z3418,Z6966,Z3418,Z3418⟩⟩,⟨⟨Z682,(R Z4942 u90 90),Z682,Z682⟩,⟨(R u1 Z1663 1),(R Z5397 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2642 116),Z6314,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3651,Z7158,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4059 u90 90),Z7374,(R u1 Z38 1)⟩,⟨Z917,(R (R Z5085 u84 84) u90 90),Z917,Z917⟩,⟨(R u7 Z1993 7),(R Z5621 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6771,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4300 u90 90),(R Z7578 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R Z5207 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z5760,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u126 Z3207 126),Z6875,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z518 u12 12),Z4614,Z7781,(R Z518 u12 12)⟩,⟨Z1374,(R Z5324 u90 90),Z1374,Z1374⟩,⟨Z2463,Z5994,Z2463,Z2463⟩,⟨Z3472,Z7011,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4980 u96 96) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1715 36),(R Z5413 u90 90),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u116 Z2697 116),Z6474,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3733,Z7208,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4140 u84 84) u96 96),Z7418,(R u65 Z70 65)⟩,⟨Z973,(R (R Z5124 u84 84) u96 96),Z973,Z973⟩,⟨Z2083,(R Z5637 u96 96),Z2083,Z2083⟩,⟨(R u57 Z2940 57),Z6794,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4346,Z7611,(R u7 Z342 7)⟩,⟨Z1182,(R Z5243 u96 96),Z1182,Z1182⟩,⟨Z2323,Z5790,Z2323,Z2323⟩,⟨Z3317,Z6900,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z583 76),Z4691,Z7847,(R u76 Z583 76)⟩,⟨(R u93 Z1487 93),(R (R Z5365 u90 90) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2535 121),Z6102,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3522,Z7054,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z751 71),(R Z5009 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,(R Z5460 u102 102),Z1765,Z1765⟩,⟨Z2748,Z6634,Z2748,Z2748⟩,⟨Z3780,Z7241,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z194,(R Z4203 u96 96),Z7469,Z194⟩,⟨(R u93 Z1058 93),(R Z5159 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u44 Z2138 44),(R Z5709 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6818,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4439 u96 96),(R Z7690 u28 28),(R u1 Z392 1)⟩,⟨Z1212,Z5274,Z1212,Z1212⟩,⟨(R u126 Z2384 126),Z5821,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3357,Z6926,Z3357,Z3357⟩⟩,⟨⟨Z629,(R Z4915 u84 84),Z629,Z629⟩,⟨Z1572,(R Z5381 u90 90),Z1572,Z1572⟩,⟨(R u116 Z2589 116),Z6186,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3575,Z7099,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z814 1),Z5041,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5486,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u126 Z2816 126),Z6730,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3824,Z7286,Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3829,Z7300,(R u1 Z9 1)⟩,⟨(R u65 Z843 65),Z5047,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z5503,Z1871,Z1871⟩,⟨Z2830,Z6736,Z2830,Z2830⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4227,(R Z7491 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z5167 u84 84),Z1077,Z1077⟩,⟨Z2171,(R Z5716 u102 102),Z2171,Z2171⟩,⟨(R u57 Z3019 57),Z6828,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4448 u96 96),Z7712,(R u65 Z421 65)⟩,⟨(R Z1232 u96 96),Z5284,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2401,Z5837,Z2401,Z2401⟩,⟨Z3378,Z6938,Z3378,Z3378⟩⟩,⟨⟨(R u93 Z641 93),Z4922,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1592 93),(R Z5386 u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u116 Z2602 116),Z6206,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3611,Z7113,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,Z7340,(R u65 Z27 65)⟩,⟨Z882,(R Z5072 u84 84),Z882,Z882⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5610 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2862,Z6757,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z302 7),(R Z4279 u90 90),(R Z7526 u28 28),(R u7 Z302 7)⟩,⟨(R Z1123 u94 94),(R (R Z5195 u90 90) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2234,(R Z5746 u102 102),Z2234,Z2234⟩,⟨(R u121 Z3057 121),Z6851,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4562,(R Z7748 u28 28),(R u76 Z470 76)⟩,⟨Z1358,Z5308,Z1358,Z1358⟩,⟨Z2440,Z5872,Z2440,Z2440⟩,⟨Z3428,(R Z6982 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z693,(R Z4947 u90 90),Z693,Z693⟩,⟨(R u65 Z1692 65),(R Z5402 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2647 116),Z6370,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3670,Z7176,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4083,Z7389,(R u1 Z43 1)⟩,⟨Z940,(R Z5096 u84 84),Z940,Z940⟩,⟨(R u36 Z2041 36),(R Z5626 u96 96),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u116 Z2905 116),Z6778,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4308 u90 90),Z7587,(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),Z5215,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z5771,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6887,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z526 76),Z4639,Z7802,(R u76 Z526 76)⟩,⟨Z1379,(R (R Z5343 u90 90) u96 96),Z1379,Z1379⟩,⟨Z2489,Z6018,Z2489,Z2489⟩,⟨Z3501,Z7024,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),(R Z4985 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1728 36),(R (R Z5432 u96 96) u102 102),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6534 u28 28),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3750,(R Z7217 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4158 u84 84),Z7439,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5142 u84 84) u102 102),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u121 Z2112 121),(R Z5642 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6800,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4364,Z7618,(R u71 Z363 71)⟩,⟨Z1194,(R Z5260 u102 102),Z1194,Z1194⟩,⟨Z2332,Z5800,Z2332,Z2332⟩,⟨Z3324,Z6910,Z3324,Z3324⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4713,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5370 u90 90) u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u121 Z2547 121),Z6122,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3546,Z7063,Z3546,Z3546⟩⟩,⟨⟨(R Z780 u12 12),Z5016,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1805,Z5466,Z1805,Z1805⟩,⟨Z2764,Z6714,Z2764,Z2764⟩,⟨Z3787,(R Z7252 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,Z7307,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R Z5057 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R (R Z5598 u96 96) u102 102),Z1893,Z1893⟩,⟨Z2838,Z6742,Z2838,Z2838⟩⟩,⟨⟨Z247,(R Z4254 u90 90),Z7500,Z247⟩,⟨Z1082,(R Z5174 u84 84),Z1082,Z1082⟩,⟨(R Z2186 u108 108),(R Z5723 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u57 Z3029 57),Z6833,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4456 u96 96),Z7718,(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),Z5288,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2413,Z5841,Z2413,Z2413⟩,⟨Z3386,(R Z6949 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z653,Z4932,Z653,Z653⟩,⟨Z1598,(R Z5390 u90 90),Z1598,Z1598⟩,⟨Z2626,Z6246,Z2626,Z2626⟩,⟨Z3632,Z7127,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,Z7348,(R u65 Z31 65)⟩,⟨Z909,(R (R Z5078 u84 84) u90 90),Z909,Z909⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5614 u96 96),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2872 u103 103),Z6763,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4286 u90 90),Z7541,(R u7 Z309 7)⟩,⟨(R Z1128 u94 94),(R Z5200 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2238 u108 108),(R Z5751 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3069,Z6860,Z3069,Z3069⟩⟩,⟨⟨(R u76 Z481 76),Z4576,(R Z7760 u28 28),(R u76 Z481 76)⟩,⟨(R Z1365 u28 28),(R Z5317 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2449 u103 103),Z5966,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3445,(R Z6993 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z702 u94 94),(R Z4951 u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1700 65),(R Z5406 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,(R Z6410 u28 28),Z2655,Z2655⟩,⟨Z3675,Z7187,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4114,Z7403,(R u65 Z63 65)⟩,⟨Z958,(R (R Z5117 u84 84) u96 96),Z958,Z958⟩,⟨Z2054,(R Z5630 u96 96),Z2054,Z2054⟩,⟨Z2914,Z6782,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z335 7),(R Z4320 u96 96),(R Z7591 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R (R Z5236 u96 96) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2310,Z5776,Z2310,Z2310⟩,⟨Z3255,(R Z6891 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z545,Z4659,Z7818,Z545⟩,⟨Z1390,(R (R Z5347 u90 90) u96 96),Z1390,Z1390⟩,⟨(R Z2504 u128 128),Z6038,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3509,Z7039,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z739 71),(R Z4989 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1758,(R Z5436 u96 96),Z1758,Z1758⟩,⟨Z2735,(R Z6558 u28 28),Z2735,Z2735⟩,⟨Z3757,Z7222,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4182 u84 84),(R Z7448 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R Z5150 u84 84),Z1046,Z1046⟩,⟨(R u121 Z2121 121),(R Z5646 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2953 121),Z6807,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4429 u96 96),(R Z7645 u28 28),(R u71 Z367 71)⟩,⟨Z1198,(R Z5265 u102 102),Z1198,Z1198⟩,⟨(R Z2342 u125 125),Z5806,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3333,Z6918,Z3333,Z3333⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4732,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5374 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2556,Z6138,Z2556,Z2556⟩,⟨Z3564,Z7075,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z791 76),Z5023,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1817 u103 103),Z5472,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2770 u125 125),Z6718,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3803,Z7266,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R Z7322 u28 28),(R u65 Z19 65)⟩,⟨Z859,(R Z5063 u84 84),Z859,Z859⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z5602 u96 96) u102 102),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2849,Z6748,Z2849,Z2849⟩⟩,⟨⟨Z270,(R (R Z4263 u90 90) u96 96),Z7507,Z270⟩,⟨(R Z1099 u54 54),(R Z5181 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u44 Z2194 44),(R Z5732 u102 102),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z3033 57),(R Z6840 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,(R Z4523 u102 102),(R Z7734 u28 28),Z440⟩,⟨(R u121 Z1277 121),Z5295,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2427,Z5848,Z2427,Z2427⟩,⟨Z3413,(R Z6961 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z663,(R Z4937 u90 90),Z663,Z663⟩,⟨(R u30 Z1620 30),(R Z5394 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2637 u52 52),Z6302,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3645,Z7147,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,(R Z4050 u84 84),Z7365,Z35⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5082 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R Z5618 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2877 u103 103),Z6767,(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4295 u90 90),Z7549,(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R Z5204 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2243 44),Z5757,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6866,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R Z514 u12 12),Z4602,Z7776,(R Z514 u12 12)⟩,⟨Z1370,(R Z5321 u90 90),Z1370,Z1370⟩,⟨Z2454,Z5982,Z2454,Z2454⟩,⟨Z3469,Z7003,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),Z4959,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R Z5410 u90 90),Z1706,Z1706⟩,⟨Z2665,Z6446,Z2665,Z2665⟩,⟨Z3710,Z7202,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4128 u84 84) u90 90),(R Z7413 u28 28),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R (R Z5121 u84 84) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R Z5634 u96 96),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨(R u116 Z2923 116),Z6787,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4334,Z7605,(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R Z5240 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5784,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6895,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z577 76),Z4674,Z7826,(R u76 Z577 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5351 u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2509 57),(R Z6062 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3517,Z7047,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z746 71),(R Z5006 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1762 u100 100),(R Z5440 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6606,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3775,Z7233,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4191 u90 90),Z7463,(R Z162 u12 12)⟩,⟨Z1053,(R Z5156 u84 84),Z1053,Z1053⟩,⟨(R u121 Z2128 121),(R Z5650 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2961 121),Z6812,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z386,(R Z4435 u96 96),Z7672,Z386⟩,⟨Z1203,Z5270,Z1203,Z1203⟩,⟨(R Z2347 u125 125),Z5817,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3352,(R Z6922 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z624 u29 29),(R (R Z4910 u84 84) u102 102),(R Z624 u29 29),(R Z624 u29 29)⟩,⟨Z1553,(R Z5378 u90 90),Z1553,Z1553⟩,⟨(R (R Z2584 u52 52) u58 58),Z6174,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3570,Z7090,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z802 76),Z5037,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5480,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u126 Z2807 126),Z6724,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3809,Z7275,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,Z7331,(R u65 Z23 65)⟩,⟨Z873,(R Z5067 u84 84),Z873,Z873⟩,⟨Z1925,(R (R Z5606 u96 96) u102 102),Z1925,Z1925⟩,⟨Z2853,Z6752,Z2853,Z2853⟩⟩,⟨⟨(R Z295 u102 102),(R Z4273 u90 90),Z7516,(R Z295 u102 102)⟩,⟨Z1112,(R Z5187 u84 84),Z1112,Z1112⟩,⟨Z2226,(R Z5740 u102 102),Z2226,Z2226⟩,⟨(R u121 Z3047 121),(R Z6845 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4543 u102 102),(R Z7742 u28 28),(R Z462 u12 12)⟩,⟨(R u30 Z1294 30),Z5301,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2433,Z5866,Z2433,Z2433⟩,⟨Z3422,(R Z6972 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z683,(R Z4943 u90 90),Z683,Z683⟩,⟨(R u1 Z1666 1),(R Z5398 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2643 116),Z6318,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3658,Z7160,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4060 u90 90),Z7377,(R u1 Z39 1)⟩,⟨Z922,(R (R Z5086 u84 84) u90 90),Z922,Z922⟩,⟨(R u7 Z1995 7),(R Z5622 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6772,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4303 u90 90),Z7580,(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z5209 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2248 44),Z5761,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6877,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z519,Z4619,Z7788,Z519⟩,⟨Z1375,(R Z5325 u90 90),Z1375,Z1375⟩,⟨(R u44 Z2472 44),Z5998,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3489,Z7013,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z716 7),(R Z4981 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1718,(R Z5414 u90 90),Z1718,Z1718⟩,⟨(R u116 Z2703 116),Z6490,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3735,Z7209,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4146 u84 84) u102 102),Z7422,(R u65 Z71 65)⟩,⟨Z976,(R (R Z5125 u84 84) u96 96),Z976,Z976⟩,⟨(R u57 Z2086 57),(R Z5638 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2941 57),Z6795,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4355,Z7612,(R u7 Z343 7)⟩,⟨Z1184,(R Z5244 u96 96),Z1184,Z1184⟩,⟨Z2325,Z5794,Z2325,Z2325⟩,⟨Z3318,Z6904,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z584 76),Z4698,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u93 Z1490 93),(R (R Z5366 u90 90) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2538 121),Z6106,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3524,Z7056,Z3524,Z3524⟩⟩,⟨⟨Z754,(R Z5010 u102 102),Z754,Z754⟩,⟨(R u36 Z1766 36),(R Z5461 u102 102),(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨Z2755,Z6642,Z2755,Z2755⟩,⟨Z3782,Z7242,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4204 u96 96),Z7471,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1064 93),(R Z5161 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u44 Z2140 44),(R Z5711 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6821,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4440 u96 96),(R Z7691 u28 28),(R u1 Z398 1)⟩,⟨Z1224,Z5275,Z1224,Z1224⟩,⟨(R u126 Z2386 126),Z5824,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,Z6927,Z3372,Z3372⟩⟩,⟨⟨(R u93 Z631 93),(R Z4917 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1574 u29 29),(R Z5382 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u116 Z2590 116),Z6190,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3577,Z7100,Z3577,Z3577⟩⟩,⟨⟨(R u1 Z817 1),Z5043,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1831 36),Z5488,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2821 u102 102),Z6731,(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z3825,Z7293,Z3825,Z3825⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40310 ok40310)
