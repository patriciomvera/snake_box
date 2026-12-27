import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s26873 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128655343566906) (lf 155653) (lf 155653)) (node (lf 130303739076749) (lf 128657222615126) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 7674728344649111994430) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16040730801)) (node (node (lf 2214731789) (lf 7379562406379015110684) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957911) (lf 909828288926007304) (lf 101717107957911) (lf 101717107957911)) (lf 9076798002144061571270) (lf 210014640521278)) (node (node (lf 18143888236557) (lf 8634103141776224976940) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 7453340374375221149722) (lf 35738356162593) (lf 35738356162593)) (lf 14967038159) (lf 3424567)) (node (node (lf 15235080355) (lf 8634085135074296856634) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177416278210) (lf 7231979452087373643814) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 13208400242012120989734) (lf 3391859))) (node (node (node (lf 4630585349) (lf 128656283091016) (lf 4630585349) (lf 4630585349)) (node (lf 12819243183) (lf 8486529211176512684116) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 8781623067663315697738) (lf 1728595) (lf 1728595)) (lf 2023651)) (node (node (lf 11879587985) (lf 8412670146501176623132) (lf 11879587985) (lf 11879587985)) (node (lf 136902151184567) (lf 8781559980984648679432) (lf 136902151184567) (lf 136902151184567)) (lf 66526963769417) (lf 3178761)) (node (node (lf 4228128799) (lf 7896071254737473241142) (lf 4228128799) (lf 4228128799)) (node (lf 1153027619828400288) (lf 936849888300892192) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 123710025212113) (lf 3195205)) (node (node (lf 6912663591) (lf 7896161332227578953792) (lf 6912663591) (lf 6912663591)) (node (lf 119310502125765) (lf 828759099868315690) (lf 119310502125765) (lf 119310502125765)) (lf 1892553) (lf 3506557))) (node (node (node (lf 1188989885118226436) (lf 125358687682646) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12953460911) (lf 7453160220494521352200) (lf 12953460911) (lf 12953460911)) (lf 102762974726248130400632900) (lf 974935)) (node (node (lf 14295474323) (lf 7822257251347178405932) (lf 14295474323) (lf 14295474323)) (node (lf 855786745484361882) (lf 882806691430170636) (lf 855786745484361882) (lf 855786745484361882)) (lf 1117015867454570696) (lf 3326223)) (node (node (lf 14966579351) (lf 8486457137089800208438) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 7453232293481722200100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9445746397715736690848) (lf 3342673)) (node (node (lf 58827831877675) (lf 9150639008433912496192) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311039013001) (lf 7231979457584931782704) (lf 119311039013001) (lf 119311039013001)) (lf 1071986469458690250) (lf 125354795368476))) (node (node (node (lf 94567664820356) (lf 94568469331996) (lf 94567664820356) (lf 94567664820356)) (node (lf 12282388643) (lf 7231871349203642138632) (lf 12282388643) (lf 12282388643)) (lf 52232641470487) (lf 16712130745)) (node (node (lf 117659959279767) (lf 117659287601196) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228309023) (lf 828753600967917590) (lf 4228309023) (lf 4228309023)) (lf 1843421) (lf 3326241)) (node (node (lf 123708011454621) (lf 7896107285733515526202) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670170696942895236) (lf 8191327236412815376420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1876069) (lf 3391845)) (node (node (lf 1053944578930204834) (lf 8634040106774604464200) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449747535) (lf 936856486981271620) (lf 7449747535) (lf 7449747535)) (lf 1957999) (lf 102266795671606)))) (node (node (node (node (lf 548883) (lf 117660629778496) (lf 548883) (lf 548883)) (node (lf 1062946280693858444) (lf 128657893703776) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1513254010252492816) (lf 7674755366246876266558) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 2105553)) (node (node (lf 3288473609) (lf 8265006121918684200988) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669479) (lf 7231979435594699227144) (lf 135802102669479) (lf 135802102669479)) (lf 9076798002144061472918) (lf 2105569)) (node (node (lf 10478164998020239958028) (lf 9150638997438796218412) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 106115691389105) (lf 8781559990880253329434) (lf 106115691389105) (lf 106115691389105)) (lf 53332690051161) (lf 3391803)) (node (node (lf 1351717) (lf 109964048269376) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 7453367402570055188518) (lf 1646665) (lf 1646665)) (lf 16040911047) (lf 3424633))) (node (node (node (lf 9463472261) (lf 1835104) (lf 9463472261) (lf 9463472261)) (node (lf 16040452267) (lf 9150639019429028773972) (lf 16040452267) (lf 16040452267)) (lf 14430150867) (lf 1859763)) (node (node (lf 1812127763) (lf 8412724189696705167388) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 7453160222693544607756) (lf 34638576050203) (lf 34638576050203)) (lf 119311441764553) (lf 3326217)) (node (node (lf 6375596059) (lf 9150449851752004452406) (lf 6375596059) (lf 6375596059)) (node (lf 5570601027) (lf 7674701306558673305632) (lf 5570601027) (lf 5570601027)) (lf 141302345490641) (lf 3211591)) (node (node (lf 126455515504802) (lf 8634031095177303195712) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027399367) (lf 909828291207708714) (lf 14027399367) (lf 14027399367)) (lf 2040009) (lf 3441023))) (node (node (node (lf 13422895236) (lf 125359358771296) (lf 13422895236) (lf 13422895236)) (node (lf 12953460881) (lf 7305631303900850290696) (lf 12953460881) (lf 12953460881)) (lf 14564368595) (lf 16712130775)) (node (node (lf 1745053) (lf 9150422824656682041388) (lf 1745053) (lf 1745053)) (node (lf 4362575917) (lf 7453340366678639755276) (lf 4362575917) (lf 4362575917)) (lf 14967005387) (lf 3277079)) (node (node (lf 53328528793629) (lf 8486511180285328752694) (lf 53328528793629) (lf 53328528793629)) (node (lf 11953868501719538221060) (lf 828759099465662500) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 7181475939) (lf 3473749)) (node (node (lf 10994736881380318609451) (lf 125357748158536) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1663051) (lf 7969876242132420296752) (lf 1663051) (lf 1663051)) (lf 1071985919098699946) (lf 100067101294636))) (node (node (node (lf 385055) (lf 6863008536317934354460) (lf 385055) (lf 385055)) (node (lf 12416606373) (lf 7969741112153366380552) (lf 12416606373) (lf 12416606373)) (lf 119311441748119) (lf 958557)) (node (node (lf 1270031589472165906) (lf 128654404042796) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 106115691405471) (lf 882806692101259286) (lf 106115691405471) (lf 106115691405471)) (lf 15101304989) (lf 3162411)) (node (node (lf 1008911880453079196) (lf 9150485882748046737466) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 56629748359235) (lf 828759099599880230) (lf 56629748359235) (lf 56629748359235)) (lf 13134604257418382180388) (lf 3457383)) (node (node (lf 26941055131661) (lf 8634085142770878251080) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 936857586492899398) (lf 6375989319) (lf 6375989319)) (lf 13503516619794991923246) (lf 116560447045686)))) (node (node (node (node (lf 1597573) (lf 128655746220096) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 136354743648356) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573321) (lf 8191291221909447508030) (lf 123709085573321) (lf 123709085573321)) (lf 1153052362329948336)) (node (node (lf 5436219409) (lf 8265042150715703230492) (lf 5436219409) (lf 5436219409)) (node (lf 7010591510958326464662) (lf 7969849198544423469064) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 48934106603593) (lf 3219847)) (node (node (lf 14832345243) (lf 7822257256844736544822) (lf 14832345243) (lf 14832345243)) (node (lf 141300197744801) (lf 7674593220167616217120) (lf 141300197744801) (lf 141300197744801)) (lf 53332689952801) (lf 3350935)) (node (node (lf 11611185315) (lf 9150485886046581620800) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852103) (lf 7674737338654227218470) (lf 48933703852103) (lf 48933703852103)) (lf 15503777959) (lf 3539321))) (node (node (node (lf 1155205) (lf 2031736) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 8634112172065223917654) (lf 1450033) (lf 1450033)) (lf 1761491) (lf 958565)) (node (node (lf 1269907) (lf 7084369473998944649260) (lf 1269907) (lf 1269907)) (node (lf 105015911276715) (lf 7453223273088327909388) (lf 105015911276715) (lf 105015911276715)) (lf 136903762043081) (lf 3260685)) (node (node (lf 10805829787) (lf 8265042165009354391606) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 7969876233336327274528) (lf 13624713411) (lf 13624713411)) (lf 123709890896033) (lf 3162443)) (node (node (lf 3288653861) (lf 9150548936441364922432) (lf 3288653861) (lf 3288653861)) (node (lf 13490512009) (lf 7674755355251759988778) (lf 13490512009) (lf 13490512009)) (lf 61030076604459) (lf 94568469331996))) (node (node (node (lf 9887652997286160605188) (lf 126459138850916) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3691405347) (lf 6125057697579801018376) (lf 3691405347) (lf 3691405347)) (lf 14564368581) (lf 16577650871)) (node (node (lf 1252030385236402194) (lf 7896071249239915102252) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 35738356244535) (lf 7969903243938975268876) (lf 35738356244535) (lf 35738356244535)) (lf 122060556353690) (lf 3244315)) (node (node (lf 10625756950164884652048) (lf 7822284280641524072506) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182403) (lf 855785095276511268) (lf 125908377182403) (lf 125908377182403)) (lf 15369789635) (lf 3277145)) (node (node (lf 102815948431523) (lf 7896161336625625464904) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198019) (lf 8781623053369664536624) (lf 13893198019) (lf 13893198019)) (lf 7315693613) (lf 1409068))) (node (node (node (lf 1433745) (lf 8412535038512355262492) (lf 1433745) (lf 1433745)) (node (lf 12349489316) (lf 7231916385199915925512) (lf 12349489316) (lf 12349489316)) (lf 119311441649815) (lf 1711431637323710524)) (node (node (lf 10671595675) (lf 8634031084182186917932) (lf 10671595675) (lf 10671595675)) (node (lf 105015911309471) (lf 6125039693076896153626) (lf 105015911309471) (lf 105015911309471)) (lf 6510338127) (lf 3309867)) (node (node (lf 2885984291) (lf 125356808634426) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106405347394) (lf 855785095410728998) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 15906676901) (lf 3441003)) (node (node (lf 90673421238057828838834188) (lf 8634112164368642523208) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027448519) (lf 936859785516154954) (lf 14027448519) (lf 14027448519)) (lf 16040911023) (lf 136351656640566)))) (node (node (node (node (lf 106663500726404) (lf 117661166649416) (lf 106663500726404) (lf 106663500726404)) (node (lf 7449468971) (lf 8265105231896812109908) (lf 7449468971) (lf 7449468971)) (node (lf 123709085524113) (lf 8191327254005001420868) (lf 123709085524113) (lf 123709085524113)) (lf 811091)) (node (node (lf 14026940557) (lf 125354795368476) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651826838) (lf 7674737322161552801800) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 66526426882121) (lf 3449251)) (node (node (lf 990879889489084556) (lf 8633913996089433210934) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 869299194036617376) (lf 855785095008075808) (lf 869299194036617376) (lf 869299194036617376)) (lf 12986944728738600517664) (lf 3473729)) (node (node (lf 15369281669) (lf 125357211287616) (lf 15369281669) (lf 15369281669)) (node (lf 44535120437257) (lf 8781559997477323096102) (lf 44535120437257) (lf 44535120437257)) (lf 9076870067985174806694) (lf 3391869))) (node (node (node (lf 1613957) (lf 126458065109076) (lf 1613957) (lf 1613957)) (node (lf 4362477585) (lf 9150639028225121796196) (lf 4362477585) (lf 4362477585)) (lf 1728659) (lf 8121147495)) (node (node (lf 12013723795) (lf 8486322023603420708908) (lf 12013723795) (lf 12013723795)) (node (lf 104466155454634) (lf 7453250294686092181516) (lf 104466155454634) (lf 104466155454634)) (lf 136904298930377) (lf 3211535)) (node (node (lf 10671579287) (lf 125356540198966) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 8781559994178788212768) (lf 14161600707) (lf 14161600707)) (lf 9445746397716005191888) (lf 3178833)) (node (node (lf 162730942447652) (lf 9150593972437638709312) (lf 162730942447652) (lf 162730942447652)) (node (lf 14564270277) (lf 891813893100847152) (lf 14564270277) (lf 14564270277)) (lf 13355929156955920744490) (lf 109961632350236))) (node (node (node (lf 95118293082253) (lf 6715389547731715719196) (lf 95118293082253) (lf 95118293082253)) (node (lf 1532083) (lf 7453223270889304653832) (lf 1532083) (lf 1532083)) (lf 52232775721031) (lf 206716307161204)) (node (node (lf 118209782210711) (lf 8633941012189639344172) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592303) (lf 7453178242589612261398) (lf 4362592303) (lf 4362592303)) (lf 1810525) (lf 3178785)) (node (node (lf 123705863954589) (lf 8633941019886220738618) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377182341) (lf 7969876235535350530084) (lf 125908377182341) (lf 125908377182341)) (lf 15504007331) (lf 3318163)) (node (node (lf 129205167022243) (lf 9150539933640156676168) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695823) (lf 936853188446388286) (lf 1695823) (lf 1695823)) (lf 15906726061) (lf 125355869110316))) (node (node (node (lf 1695919) (lf 8264979100320919928860) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 7969786148149640167432) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 118211661586583) (lf 17181802716)) (node (node (lf 12550660251) (lf 8412724198492798189612) (lf 12550660251) (lf 12550660251)) (node (lf 864796144299262110) (lf 7453232287984164061210) (lf 864796144299262110) (lf 864796144299262110)) (lf 15101321423) (lf 3211569)) (node (node (lf 12013838499) (lf 8265096210403906191418) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 936849888703545382) (lf 118211393151171) (lf 118211393151171)) (lf 61029808136231) (lf 3309935)) (node (node (lf 130303739125925) (lf 128657088397396) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714443) (lf 972891881070067792) (lf 16040714443) (lf 16040714443)) (lf 2105583) (lf 116560715481146))))) (node (node (node (node (node (lf 286725) (lf 109964048269376) (lf 286725) (lf 286725)) (node (lf 1062946280693907620) (lf 136353804124246) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1712209) (lf 7969876249829001691198) (lf 1712209) (lf 1712209)) (lf 1941713)) (node (node (lf 3288473613) (lf 105563585773596) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 936849886690279432) (lf 105015777091751) (lf 105015777091751)) (lf 8191327264458147414166) (lf 2105593)) (node (node (lf 51129505521691) (lf 9150611975841031946284) (lf 51129505521691) (lf 51129505521691)) (node (lf 1441187619047702576) (lf 7453367395972985421850) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 14967038111) (lf 3473719)) (node (node (lf 12013887651) (lf 8486529196882861523002) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575462789314) (lf 7453340380972290916390) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16040911075) (lf 3252619))) (node (node (node (lf 2483134469) (lf 136352864600136) (lf 2483134469) (lf 2483134469)) (node (lf 16040468655) (lf 8634103163766457532500) (lf 16040468655) (lf 16040468655)) (lf 5839167571) (lf 2023635)) (node (node (lf 14027071633) (lf 8486457122796149047324) (lf 14027071633) (lf 14027071633)) (node (lf 16711688377) (lf 7969930263337716285448) (lf 16711688377) (lf 16711688377)) (lf 12691792317210438565960) (lf 3211529)) (node (node (lf 6375612447) (lf 8412580088802280210486) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 972878685319921696) (lf 1597507) (lf 1597507)) (lf 123710025212065) (lf 3227973)) (node (node (lf 10847144912193109418018) (lf 8265096213702441074752) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13490512069) (lf 7453277332776530870314) (lf 13490512069) (lf 13490512069)) (lf 16711999689) (lf 3359103))) (node (node (node (lf 9664798852) (lf 126458199326806) (lf 9664798852) (lf 9664798852)) (node (lf 106114751766673) (lf 7453178234893030866952) (lf 106114751766673) (lf 106114751766673)) (lf 12544308438262711230546) (lf 974903)) (node (node (lf 1745043) (lf 7896044227642150830124) (lf 1745043) (lf 1745043)) (node (lf 4362575931) (lf 891813890684928012) (lf 4362575931) (lf 4362575931)) (lf 1117015867454554312) (lf 3162391)) (node (node (lf 14966841503) (lf 9150539923744552026166) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 7969741127546529169444) (lf 1613893) (lf 1613893)) (lf 9445746396616225063072) (lf 3342675)) (node (node (lf 58827831861283) (lf 116561655005256) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027399305) (lf 7453340386469849055280) (lf 14027399305) (lf 14027399305)) (lf 1071986469458690218) (lf 126454307012636))) (node (node (node (lf 94568470151309) (lf 8412490002516081475612) (lf 94568470151309) (lf 94568470151309)) (node (lf 12282388627) (lf 7305658325498614562824) (lf 12282388627) (lf 12282388627)) (lf 52232641372183) (lf 17249018073)) (node (node (lf 963870386419851410) (lf 123156845821996) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 96111964126363120197550110) (lf 7453232285785140805654) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1810645) (lf 3227943)) (node (node (lf 123708011454609) (lf 8265042167208377647162) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026937276495052932) (lf 8781623046772594769956) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13134604257418382426180) (lf 3424613)) (node (node (lf 1053944579064422562) (lf 9150548940839411433544) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5302214727) (lf 972885284000301124) (lf 5302214727) (lf 5302214727)) (lf 7449960551) (lf 105565330604086)))) (node (node (node (node (lf 1161964990027153412) (lf 123158187999296) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1433647) (lf 136354475212896) (lf 1433647) (lf 1433647)) (node (lf 1513262256791076880) (lf 7969903271426765963326) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 2105521)) (node (node (lf 5435957257) (lf 8412580074508629049372) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841239) (lf 7305766411889671651336) (lf 105015642841239) (lf 105015642841239)) (lf 9076798001593970114710) (lf 2105537)) (node (node (lf 10805813403) (lf 7084387493895012302902) (lf 10805813403) (lf 10805813403)) (node (lf 106115691389089) (lf 7453223284083444187168) (lf 106115691389089) (lf 106115691389089)) (lf 53332690051105) (lf 3440955)) (node (node (lf 6778298403) (lf 7822320312737077985344) (lf 6778298403) (lf 6778298403)) (node (lf 44535120453701) (lf 7674728331454972461094) (lf 44535120453701) (lf 44535120453701)) (lf 16040911015) (lf 3449251))) (node (node (node (lf 1122437) (lf 1867876) (lf 1122437) (lf 1122437)) (node (lf 12819226791) (lf 8412724221582542372950) (lf 12819226791) (lf 12819226791)) (lf 1745107) (lf 1728691)) (node (node (lf 3422740499) (lf 8486529180390187106332) (lf 3422740499) (lf 3422740499)) (node (lf 11584834534455804051498) (lf 7453178237092054122508) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 136903762043093) (lf 3178765)) (node (node (lf 4228112407) (lf 109963377180726) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 8191210140623480274976) (lf 5033746499) (lf 5033746499)) (lf 123710025113761) (lf 3227975)) (node (node (lf 126456052375714) (lf 9150539929242110165056) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912455614601) (lf 972878685991010346) (lf 114912455614601) (lf 114912455614601)) (lf 136354878750920) (lf 3473791))) (node (node (node (lf 13422952585) (lf 126458870415456) (lf 13422952585) (lf 13422952585)) (node (lf 864788446912544912) (lf 7453205256490795139080) (lf 864788446912544912) (lf 864788446912544912)) (lf 14832804051) (lf 16712130743)) (node (node (lf 1745029) (lf 7379562415175108132908) (lf 1745029) (lf 1745029)) (node (lf 4362575901) (lf 7453367388276404027404) (lf 4362575901) (lf 4362575901)) (lf 14967005339) (lf 3326231)) (node (node (lf 53330676293661) (lf 9150593966940080570422) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953940559313576148996) (lf 7305703376888051138596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7181492323) (lf 3490133)) (node (node (lf 10994736881380318601250) (lf 126457259802696) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 181424653688898) (lf 7674737344151785357360) (lf 181424653688898) (lf 181424653688898)) (lf 1941613) (lf 102266124582956))) (node (node (node (lf 647199) (lf 7084369465202851627036) (lf 647199) (lf 647199)) (node (lf 1515699) (lf 828755799051681800) (lf 1515699) (lf 1515699)) (lf 122610110881991) (lf 893021)) (node (node (lf 1270046982769180699) (lf 136350985551916) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 106115691372719) (lf 909828289865531414) (lf 106115691372719) (lf 106115691372719)) (lf 14832803997) (lf 3195179)) (node (node (lf 8265006124671624773776) (lf 116560715481146) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 47834058006599) (lf 7305703377987562766374) (lf 47834058006599) (lf 47834058006599)) (lf 15369789637) (lf 3539303)) (node (node (lf 24741897609229) (lf 9150593976835685220424) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 972886383511928902) (lf 7449731143) (lf 7449731143)) (lf 16040943847) (lf 117659958689846)))) (node (node (node (node (lf 1335443) (lf 136352327729216) (lf 1335443) (lf 1335443)) (node (lf 7449485359) (lf 128658296356966) (lf 7449485359) (lf 7449485359)) (node (lf 14027448521) (lf 7674737355146901635140) (lf 14027448521) (lf 14027448521)) (lf 974947)) (node (node (lf 9731940489) (lf 116558702215196) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 7305793433487435923464) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 66526426882133) (lf 3260675)) (node (node (lf 10805813389) (lf 7896044233139708969014) (lf 10805813389) (lf 10805813389)) (node (lf 106115288670369) (lf 7453250305681208459296) (lf 106115288670369) (lf 106115288670369)) (lf 53332555800609) (lf 3375425)) (node (node (lf 15369281699) (lf 116561118134336) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453641) (lf 7674755353052736733222) (lf 44535120453641) (lf 44535120453641)) (lf 131407143526599) (lf 3187075))) (node (node (node (lf 11074117765) (lf 117661971955796) (lf 11074117765) (lf 11074117765)) (node (lf 3288719405) (lf 8486529217773582450784) (lf 3288719405) (lf 3288719405)) (lf 14430134467) (lf 958549)) (node (node (lf 1466515) (lf 100067101294636) (lf 1466515) (lf 1466515)) (node (lf 105015911276699) (lf 7969732107153134878732) (lf 105015911276699) (lf 105015911276699)) (lf 123709622493385) (lf 3293453)) (node (node (lf 10805829783) (lf 9150485880549023481910) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 7674737335355692335136) (lf 14161584323) (lf 14161584323)) (lf 141302345441489) (lf 3195211)) (node (node (lf 2617548809) (lf 8412724209487914467392) (lf 2617548809) (lf 2617548809)) (node (lf 119311039013061) (lf 8781623050071129653290) (lf 119311039013061) (lf 119311039013061)) (lf 13355938164705535475786) (lf 100066027552796))) (node (node (node (lf 1206980094371930116) (lf 128658162139236) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 3691405331) (lf 828752500516749320) (lf 3691405331) (lf 3691405331)) (lf 14832804037) (lf 1117028512710705334)) (node (node (lf 1252047977422446610) (lf 8265006130714777223212) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 4362592315) (lf 8781559983183671934988) (lf 4362592315) (lf 4362592315)) (lf 122060556288154) (lf 3277083)) (node (node (lf 87046201075363972919820304) (lf 7896071256936496496698) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377215173) (lf 909828290805055524) (lf 125908377215173) (lf 125908377215173)) (lf 15369789603) (lf 3342681)) (node (node (lf 129204227498147) (lf 8265096218100487585864) (lf 129204227498147) (lf 129204227498147)) (node (lf 15772278987) (lf 882809992917844030) (lf 15772278987) (lf 15772278987)) (lf 1639370194860933164) (lf 116559775957036))) (node (node (node (lf 1695889) (lf 7084387479601361141788) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 7305703361494888349704) (lf 1499191) (lf 1499191)) (lf 135804250415255) (lf 2105581)) (node (node (lf 102814874558611) (lf 9150539918246993887276) (lf 102814874558611) (lf 102814874558611)) (node (lf 7084410014100092207262) (lf 7453205266386399789082) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 6510338079) (lf 3326251)) (node (node (lf 2886000675) (lf 126456320278586) (lf 2886000675) (lf 2886000675)) (node (lf 118210990497987) (lf 882806693175001126) (lf 118210990497987) (lf 118210990497987)) (lf 15369543845) (lf 3457387)) (node (node (lf 90673421238059478307602444) (lf 123159530176596) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966989007) (lf 972888582535184458) (lf 14966989007) (lf 14966989007)) (lf 1076488969238724782) (lf 105565599039546)))) (node (node (node (node (lf 1089541) (lf 123158724870216) (lf 1089541) (lf 1089541)) (node (lf 4228243495) (lf 8412679184486756958292) (lf 4228243495) (lf 4228243495)) (node (lf 14027399313) (lf 8781623064364780814404) (lf 14027399313) (lf 14027399313)) (lf 811059)) (node (node (lf 10805715081) (lf 126454307012636) (lf 10805715081) (lf 10805715081)) (node (lf 9076653868811560468630) (lf 7969885227341442498568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332287332425) (lf 3514795)) (node (node (lf 1302559) (lf 7379562420672666271798) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119024) (lf 882806692772347936) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 12986944728738600452128) (lf 3522881)) (node (node (lf 1026915284114751620) (lf 126456722931776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 7969930279830390702118) (lf 48933166948361) (lf 48933166948361)) (lf 1892581) (lf 3416479))) (node (node (node (lf 13221798021) (lf 128657088397396) (lf 13221798021) (lf 13221798021)) (node (lf 11215908654132681342992) (lf 828739306377019400) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1744981) (lf 8121147479)) (node (node (lf 14161207443) (lf 7084387488397454164012) (lf 14161207443) (lf 14161207443)) (node (lf 104466155454618) (lf 7969759128750899150860) (lf 104466155454618) (lf 104466155454618)) (lf 1008925627905638600) (lf 3244303)) (node (node (lf 12819095707) (lf 128655075131446) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 7969930276531855818784) (lf 15235342531) (lf 15235342531)) (lf 8302034753247350751392) (lf 3211601)) (node (node (lf 162730271342600) (lf 8486529200181396406336) (lf 162730271342600) (lf 162730271342600)) (node (lf 119310502109321) (lf 909828291610361904) (lf 119310502109321) (lf 119310502109321)) (lf 131407411962059) (lf 1277980))) (node (node (node (lf 95118293049477) (lf 6862963500321660567580) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466531) (lf 7674584199774221926408) (lf 1466531) (lf 1466531)) (lf 52232775720983) (lf 1693419988264583256)) (node (node (lf 100066162565266) (lf 9150449846254446313516) (lf 100066162565266) (lf 100066162565266)) (node (lf 34638576148527) (lf 6125039690877872898070) (lf 34638576148527) (lf 34638576148527)) (lf 6510321749) (lf 3211553)) (node (node (lf 123708011454623) (lf 9150449853951027707962) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026937276696404162) (lf 7674755351953225105444) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 15772442819) (lf 3490145)) (node (node (lf 837765199746654370) (lf 8265105225299742343240) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5436465227) (lf 972881985465417790) (lf 5436465227) (lf 5436465227)) (lf 1941733) (lf 126455380754476))) (node (node (node (lf 113261375897744) (lf 8412553052910864777244) (lf 113261375897744) (lf 113261375897744)) (node (lf 11437512784544503578646) (lf 855785093397463048) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 135804653068487) (lf 7449862207)) (node (node (lf 12550627475) (lf 8486511174787770613804) (lf 12550627475) (lf 12550627475)) (node (lf 864796144030826654) (lf 7453250302382673575962) (lf 864796144030826654) (lf 864796144030826654)) (lf 15101321375) (lf 3309873)) (node (node (lf 15235063971) (lf 8486457139288823463994) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 972878685722574886) (lf 127008023044291) (lf 127008023044291)) (lf 13208400242012121219142) (lf 3342703)) (node (node (lf 97318390243469) (lf 136353669906516) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 1071975470918910040) (lf 14966972615) (lf 14966972615)) (lf 1958097) (lf 117660227125306))))) (node (node (node (node (node (lf 548869) (lf 1572928) (lf 548869) (lf 548869)) (node (lf 1062946280693907596) (lf 125359358771296) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750412361) (lf 7453376422963449479230) (lf 53331750412361) (lf 53331750412361)) (lf 1941681)) (node (node (lf 5435957261) (lf 7822284264148849655836) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 972878683709308936) (lf 105015777091735) (lf 105015777091735)) (lf 9076798002144061571222) (lf 17249018081)) (node (node (lf 51129505521677) (lf 8634112148975479734316) (lf 51129505521677) (lf 51129505521677)) (node (lf 1441187619047702560) (lf 7453376403172240179226) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1008928926440472734) (lf 3522871)) (node (node (lf 15235113123) (lf 8634103149472806371386) (lf 15235113123) (lf 15235113123)) (node (lf 1035945575865450695) (lf 7969849215037097885734) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 15504007367) (lf 3375481))) (node (node (node (lf 4630618117) (lf 1736788) (lf 4630618117) (lf 4630618117)) (node (lf 11745452199) (lf 9150611997831264501844) (lf 11745452199) (lf 11745452199)) (lf 5704933395) (lf 2023603)) (node (node (lf 14027202705) (lf 8634031075386093895708) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261814) (lf 8191327221019652587528) (lf 136352328261814) (lf 136352328261814)) (lf 12691900407449987498056) (lf 3227913)) (node (node (lf 2080595991) (lf 8486367065097252634678) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 999900283084193824) (lf 4765294659) (lf 4765294659)) (lf 123710025179345) (lf 3342661)) (node (node (lf 127005875298467) (lf 8412670166292385923136) (lf 127005875298467) (lf 127005875298467)) (node (lf 110514274869385) (lf 7969786166841337839658) (lf 110514274869385) (lf 110514274869385)) (lf 2040037) (lf 3383707))) (node (node (node (lf 109960827576452) (lf 128657222615126) (lf 109960827576452) (lf 109960827576452)) (node (lf 12953460909) (lf 828750301493461000) (lf 12953460909) (lf 12953460909)) (lf 12544308438262711230532) (lf 7986798647)) (node (node (lf 1286277) (lf 8412553061706957799468) (lf 1286277) (lf 1286277)) (node (lf 4094124077) (lf 909828289194442764) (lf 4094124077) (lf 4094124077)) (lf 14967087259) (lf 3211543)) (node (node (lf 1318945) (lf 8412679167994082541622) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 7453250307880231714852) (lf 55531042054213) (lf 55531042054213)) (lf 1859683) (lf 3391829)) (node (node (lf 10994520702001000833058) (lf 117661166649416) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 14564270217) (lf 7969849220534656024624) (lf 14564270217) (lf 14564270217)) (lf 1071986469458493610) (lf 128653330300956))) (node (node (node (lf 94568470126724) (lf 8486276978811053899804) (lf 94568470126724) (lf 94568470126724)) (node (lf 12550824099) (lf 7453232278088559411208) (lf 12550824099) (lf 12550824099)) (lf 103367511432038939215151174) (lf 16711884985)) (node (node (lf 1269787) (lf 125355869110316) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 7453250300183650320406) (lf 106115691405495) (lf 106115691405495)) (lf 1810589) (lf 3424553)) (node (node (lf 864779649745649808) (lf 8412616119798322495546) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1026937276696404100) (lf 828755801064947750) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 13134604257418382426148) (lf 3408231)) (node (node (lf 1417261) (lf 8412724213885960978504) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 1071964475802632260) (lf 6375989323) (lf 6375989323)) (lf 7449927759) (lf 109963377180726)))) (node (node (node (node (lf 1204357) (lf 125357211287616) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 126459138850916) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502259728) (lf 8191264200311683235902) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1712305)) (node (node (lf 3288604689) (lf 8486367050803601473564) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 7453340364479616499720) (lf 105015642742935) (lf 105015642742935)) (lf 1777753) (lf 17248821441)) (node (node (lf 121506840682651) (lf 7379535399074901999670) (lf 121506840682651) (lf 121506840682651)) (node (lf 141300197744825) (lf 828753601639006240) (lf 141300197744825) (lf 141300197744825)) (lf 53332690018385) (lf 3211583)) (node (node (lf 3020201989) (lf 7896107289032050409536) (lf 3020201989) (lf 3020201989)) (node (lf 48933166964805) (lf 7969876236634862157862) (lf 48933166964805) (lf 48933166964805)) (lf 16577781959) (lf 3473785))) (node (node (node (lf 11074084997) (lf 1884262) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 9150593984532266614870) (lf 16040452263) (lf 16040452263)) (lf 14295916739) (lf 135255098540210)) (node (node (lf 5570256915) (lf 8634103132980131954716) (lf 5570256915) (lf 5570256915)) (node (lf 11584834534455804051482) (lf 828750301761896460) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 123709622509769) (lf 3195149)) (node (node (lf 6375596055) (lf 7822320307239519846454) (lf 6375596055) (lf 6375596055)) (node (lf 5570617411) (lf 7305793446681575456800) (lf 5570617411) (lf 5570617411)) (lf 123709890961617) (lf 3260743)) (node (node (lf 126456052433063) (lf 8265105220901695832128) (lf 126456052433063) (lf 126456052433063)) (node (lf 14564270279) (lf 7453340383171314171946) (lf 14564270279) (lf 14564270279)) (lf 1925227) (lf 3506559))) (node (node (node (lf 109960827576452) (lf 128657893703776) (lf 109960827576452) (lf 109960827576452)) (node (lf 1466419) (lf 7674566185375712411656) (lf 1466419) (lf 1466419)) (lf 14295916741) (lf 16577781975)) (node (node (lf 116558702723204) (lf 105564659515436) (lf 116558702723204) (lf 116558702723204)) (node (lf 4094009373) (lf 7453376395475658784780) (lf 4094009373) (lf 4094009373)) (lf 14966939803) (lf 3162395)) (node (node (lf 53330676293649) (lf 7379562422871689527354) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111478853827) (lf 7453277329477995986980) (lf 117111478853827) (lf 117111478853827)) (lf 15504023779) (lf 3490135)) (node (node (lf 102816082665643) (lf 128656283091016) (lf 102816082665643) (lf 102816082665643)) (node (lf 1486246156383641666) (lf 7969930285327948841008) (lf 1486246156383641666) (lf 1486246156383641666)) (lf 7315742821) (lf 105564659515436))) (node (node (node (lf 1216014783430770704) (lf 100066027552796) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1466533) (lf 7453250292487068925960) (lf 1466533) (lf 1466533)) (lf 122610110881943) (lf 892989)) (node (node (lf 1270046982769172498) (lf 8412670155297269645356) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 106115691372703) (lf 972878684648833046) (lf 106115691372703) (lf 106115691372703)) (lf 1826911) (lf 3244331)) (node (node (lf 1008911880453079184) (lf 117660227125306) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56630687899719) (lf 7453277330577507614758) (lf 56630687899719) (lf 56630687899719)) (lf 15369789605) (lf 3359083)) (node (node (lf 26941055082509) (lf 8634103157169387765832) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 999907981276201030) (lf 7449862223) (lf 7449862223)) (lf 16040943823) (lf 125356540198966)))) (node (node (node (node (lf 1597587) (lf 1638472) (lf 1597587) (lf 1597587)) (node (lf 3154468903) (lf 136354877866086) (lf 3154468903) (lf 3154468903)) (node (lf 15101206735) (lf 7969885260326791331908) (lf 15101206735) (lf 15101206735)) (lf 974931)) (node (node (lf 10805715085) (lf 117658213859356) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 7674728314962298044424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 53332287348809) (lf 3318163)) (node (node (lf 14832378013) (lf 8412553067204515938358) (lf 14832378013) (lf 14832378013)) (node (lf 141300197695665) (lf 828759099197227040) (lf 141300197695665) (lf 141300197695665)) (lf 53332287299617) (lf 3408193)) (node (node (lf 11611185285) (lf 117660629778496) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964745) (lf 7969903258232626429990) (lf 48933166964745) (lf 48933166964745)) (lf 127008828350631) (lf 3219847))) (node (node (node (lf 13221601413) (lf 123159530176596) (lf 13221601413) (lf 13221601413)) (node (lf 4362477615) (lf 9150612004428334268512) (lf 4362477615) (lf 4362477615)) (lf 14430134419) (lf 2023543)) (node (node (lf 1728659) (lf 8264961094718503436332) (lf 1728659) (lf 1728659)) (node (lf 105015911211163) (lf 828753600296828940) (lf 105015911211163) (lf 105015911211163)) (lf 136904298930389) (lf 3326221)) (node (node (lf 12819112095) (lf 116560447045686) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 7969885240535582031904) (lf 15235326147) (lf 15235326147)) (lf 123709622460577) (lf 3244363)) (node (node (lf 3288653833) (lf 8486511185782886891584) (lf 3288653833) (lf 3288653833)) (node (lf 14027399365) (lf 855785096081817648) (lf 14027399365) (lf 14027399365)) (lf 13355938164705535475754) (lf 102265050841116))) (node (node (node (lf 1206988890464952324) (lf 136354877866086) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 3959840787) (lf 7231862342004387381256) (lf 3959840787) (lf 3959840787)) (lf 990910679573217476) (lf 2039929)) (node (node (lf 1252047979033116695) (lf 8412580083304722071596) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 35738356211759) (lf 8781623033578455236620) (lf 35738356211759) (lf 35738356211759)) (lf 120960373571738) (lf 3293467)) (node (node (lf 10625756967207516225552) (lf 8412580091001303466042) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111478853765) (lf 7453340379872779288612) (lf 117111478853765) (lf 117111478853765)) (lf 15772475619) (lf 3162463)) (node (node (lf 129205167038635) (lf 8412670170690432434248) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772246211) (lf 891817192172601406) (lf 15772246211) (lf 15772246211)) (lf 1941739) (lf 117659287601196))) (node (node (node (lf 1433759) (lf 7379535384781250838556) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 7453277314084833198088) (lf 34638307581975) (lf 34638307581975)) (lf 122609976631495) (lf 2105565)) (node (node (lf 10537361555) (lf 8412679162496524402732) (lf 10537361555) (lf 10537361555)) (node (lf 864796144299327662) (lf 7453223280784909303834) (lf 864796144299327662) (lf 864796144299327662)) (lf 12913153249393488019486) (lf 3391789)) (node (node (lf 11208532131) (lf 128655343566906) (lf 11208532131) (lf 11208532131)) (node (lf 118211393167559) (lf 891813892429758502) (lf 118211393167559) (lf 118211393167559)) (lf 1062975421309026468) (lf 3342701)) (node (node (lf 97318390292645) (lf 125358553464916) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 999910180299456586) (lf 13893198023) (lf 13893198023)) (lf 1958125) (lf 109963645616186)))) (node (node (node (node (lf 872488965) (lf 125357748158536) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 9150548947436481200212) (lf 11879702699) (lf 11879702699)) (node (lf 15101206673) (lf 7969930297422576746566) (lf 15101206673) (lf 15101206673)) (lf 679987)) (node (node (lf 11879456905) (lf 128653330300956) (lf 11879456905) (lf 11879456905)) (node (lf 12953526455) (lf 7674755336560062316552) (lf 12953526455) (lf 12953526455)) (lf 66526963769429) (lf 3547567)) (node (node (lf 2214846491) (lf 105565330604086) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231119008) (lf 891813892027105312) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 12986944727638820388896) (lf 3547567)) (node (node (lf 1368103) (lf 128655746220096) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 8191327237512327004198) (lf 48933703852041) (lf 48933703852041)) (lf 15504023753) (lf 3441021))) (node (node (node (lf 1122313) (lf 136353669906516) (lf 1122313) (lf 1122313)) (node (lf 106114751783085) (lf 7453115184498247565320) (lf 106114751783085) (lf 106114751783085)) (lf 51132995625029) (lf 8121147447)) (node (node (lf 12013756563) (lf 7379535393577343860780) (lf 12013756563) (lf 12013756563)) (node (lf 104466155389082) (lf 7453277316283856453644) (lf 104466155389082) (lf 104466155389082)) (lf 1117015867454570708) (lf 3260687)) (node (node (lf 14966579355) (lf 136351656640566) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 828753601907441700) (lf 14161633475) (lf 14161633475)) (lf 9445746397716005191840) (lf 3244369)) (node (node (lf 162730942447624) (lf 8634103152771341254720) (lf 162730942447624) (lf 162730942447624)) (node (lf 13490495625) (lf 972878686393663536) (lf 13490495625) (lf 13490495625)) (lf 131407411962027) (lf 116558702215196))) (node (node (node (lf 774704907479523460) (lf 7084324429206577840156) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1466515) (lf 7969732104954111623176) (lf 1466515) (lf 1466515)) (lf 48934106488855) (lf 206716307144792)) (node (node (lf 117658348609682) (lf 109962706092076) (lf 117658348609682) (lf 117658348609682)) (node (lf 4228341815) (lf 7453205264187376533526) (lf 4228341815) (lf 4228341815)) (lf 6510321693) (lf 3244321)) (node (node (lf 106113677893777) (lf 109963645616186) (lf 106113677893777) (lf 106113677893777)) (node (lf 954873085387358340) (lf 8781559996377811468324) (lf 954873085387358340) (lf 954873085387358340)) (lf 15772442787) (lf 3514795)) (node (node (lf 1053937981860438178) (lf 8412679177889687191624) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5436465223) (lf 891820490707484740) (lf 5436465223) (lf 5436465223)) (lf 1941677) (lf 128654404042796))) (node (node (node (lf 1187857) (lf 8486340029205837201436) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503480342) (lf 882806691161735176) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 122609976533143) (lf 210014640652382)) (node (node (lf 837756402579759250) (lf 9150593961442522431532) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 860289795624386718) (lf 7453277323980437848090) (lf 860289795624386718) (lf 860289795624386718)) (lf 123710025162959) (lf 3359031)) (node (node (lf 11476983971) (lf 8265105217603160948794) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 999900283486847014) (lf 127008023109831) (lf 127008023109831)) (lf 13208400242012121219110) (lf 3482023)) (node (node (lf 130304007577765) (lf 123159664394326) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 7305793463174249873470) (lf 16040714439) (lf 16040714439)) (lf 1958065) (lf 123157785346106))))) (node (node (node (node (node (lf 286739) (lf 116561118134336) (lf 286739) (lf 286739)) (node (lf 1062944631225090188) (lf 126458870415456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396644407632502259728) (lf 7969885257028256448574) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 15906513073)) (node (node (lf 2214731785) (lf 7896071240443822080028) (lf 2214731785) (lf 2214731785)) (node (lf 135802505339063) (lf 1071957875511640072) (lf 135802505339063) (lf 135802505339063)) (lf 9076770979996205891734) (lf 17249018049)) (node (node (lf 10478164998020239958042) (lf 9150620983040286703660) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1441187618913386528) (lf 7674755346455666966554) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 1843297) (lf 3359035)) (node (node (lf 8338730055520019054755) (lf 8634112156672061128762) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035945575865442498) (lf 7305793449980110340134) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16577847527) (lf 3408249))) (node (node (node (lf 4630814725) (lf 1753174) (lf 4630814725) (lf 4630814725)) (node (lf 12819226795) (lf 9150621005030519259220) (lf 12819226795) (lf 12819226795)) (lf 12470386349580669698066) (lf 1859795)) (node (node (lf 1204243) (lf 8412679153700431380508) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 8781623031379431981064) (lf 1531963) (lf 1531963)) (lf 123709622509781) (lf 3260681)) (node (node (lf 4228112411) (lf 8633941017687197483062) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 7453340377673756033056) (lf 5033730115) (lf 5033730115)) (lf 123710025179297) (lf 3162439)) (node (node (lf 100067236438178) (lf 8486457142587358347328) (lf 100067236438178) (lf 100067236438178)) (node (lf 119311039013063) (lf 891813892698193962) (lf 119311039013063) (lf 119311039013063)) (lf 1876169) (lf 3408255))) (node (node (node (lf 109960827576452) (lf 136353804124246) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879686289) (lf 7231844327605877866504) (lf 11879686289) (lf 11879686289)) (lf 121510599237843) (lf 16712130791)) (node (node (lf 14295474309) (lf 8486340038001930223660) (lf 14295474309) (lf 14295474309)) (node (lf 4094124061) (lf 972878683977744396) (lf 4094124061) (lf 4094124061)) (lf 14832722075) (lf 3227927)) (node (node (lf 35736342749213) (lf 8634040096878999814198) (lf 35736342749213) (lf 35736342749213)) (node (lf 55531042021381) (lf 7969759141945038684196) (lf 55531042021381) (lf 55531042021381)) (lf 6913040483) (lf 3424597)) (node (node (lf 10994736874783114616866) (lf 123158724870216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 7969930299079227113608) (lf 7674728336952530599984) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1062978719843958954) (lf 136349911810076))) (node (node (node (lf 385041) (lf 9150359765465805717532) (lf 385041) (lf 385041)) (node (lf 12550824083) (lf 7674593206973476683784) (lf 12550824083) (lf 12550824083)) (lf 119311441748167) (lf 1153058410315055288)) (node (node (lf 10404224882845128286226) (lf 126455380754476) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115691405487) (lf 7453277321781414592534) (lf 106115691405487) (lf 106115691405487)) (lf 15101305045) (lf 3457321)) (node (node (lf 1008894837821505680) (lf 8633977048683239768122) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1630279) (lf 7453250308979743342630) (lf 1630279) (lf 1630279)) (lf 13134604253569890156580) (lf 3424615)) (node (node (lf 26941055131685) (lf 8486511190180933402696) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 909835988728627270) (lf 7449731147) (lf 7449731147)) (lf 7449927727) (lf 1490998)))) (node (node (node (node (lf 1335429) (lf 126456722931776) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 128658162139236) (lf 3288719399) (lf 3288719399)) (node (lf 1513262256791027728) (lf 7969930293024530235454) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 17248690353)) (node (node (lf 5436088337) (lf 109961632350236) (lf 5436088337) (lf 5436088337)) (node (lf 135801968320663) (lf 7674701293364533772296) (lf 135801968320663) (lf 135801968320663)) (lf 53332287348821) (lf 3195139)) (node (node (lf 10537361549) (lf 102266795671606) (lf 10537361549) (lf 10537361549)) (node (lf 106115691323553) (lf 7453232291282698944544) (lf 106115691323553) (lf 106115691323553)) (lf 53332690018337) (lf 3277119)) (node (node (lf 6778363941) (lf 8265042170506912530496) (lf 6778363941) (lf 6778363941)) (node (lf 40136939708425) (lf 7453376409769309945894) (lf 40136939708425) (lf 40136939708425)) (lf 16577781927) (lf 3506553))) (node (node (node (lf 13221568645) (lf 1917034) (lf 13221568645) (lf 13221568645)) (node (lf 16040583343) (lf 9150611998930776129622) (lf 16040583343) (lf 16040583343)) (lf 14295916691) (lf 991349)) (node (node (lf 1237139) (lf 6863008545114027376684) (lf 1237139) (lf 1237139)) (node (lf 11584834534455803985946) (lf 7453205258689818394636) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 136904298930391) (lf 3244301)) (node (node (lf 6375858207) (lf 7896107283534492270646) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 7674728328156437577760) (lf 13356277955) (lf 13356277955)) (lf 123709890961569) (lf 3342663)) (node (node (lf 1035927981531652258) (lf 8412679173491640680512) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 119310502125705) (lf 7453367404769078444074) (lf 119310502125705) (lf 119310502125705)) (lf 61030211084331) (lf 3539327))) (node (node (node (lf 1155085) (lf 136354475212896) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 7969714090555602108424) (lf 3959873587) (lf 3959873587)) (lf 14832836821) (lf 16577781943)) (node (node (lf 1237015) (lf 7822284272944942678060) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 7674755338759085572108) (lf 1564735) (lf 1564735)) (lf 122060556353738) (lf 3195163)) (node (node (lf 10625612834976808796176) (lf 105565599039546) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907571876035) (lf 7969786163542802956324) (lf 125907571876035) (lf 125907571876035)) (lf 15772459235) (lf 3178841)) (node (node (lf 129204361732267) (lf 136352864600136) (lf 129204361732267) (lf 129204361732267)) (node (lf 181426532761675) (lf 8191327243009885143088) (lf 181426532761675) (lf 181426532761675)) (lf 7315742765) (lf 109962706092076))) (node (node (node (lf 1302673) (lf 7822239228152575868956) (lf 1302673) (lf 1302673)) (node (lf 1515685) (lf 828759097586614280) (lf 1515685) (lf 1515685)) (lf 135804250415303) (lf 761917)) (node (node (lf 102815008792731) (lf 8486457131592242069548) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309487) (lf 7453340372176197894166) (lf 105015911309487) (lf 105015911309487)) (lf 6510338135) (lf 3260715)) (node (node (lf 1008911880453062800) (lf 123157785346106) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12027664488512367419458) (lf 7969786164642314584102) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 125909316706469) (lf 3391851)) (node (node (lf 90673421238059478307651620) (lf 9150611991234194735176) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448523) (lf 1071965575314260038) (lf 14027448523) (lf 14027448523)) (lf 16040943791) (lf 128655075131446)))) (node (node (node (node (lf 1597603) (lf 116561655005256) (lf 1597603) (lf 1597603)) (node (lf 4228243499) (lf 136355146301546) (lf 4228243499) (lf 4228243499)) (node (lf 15101206729) (lf 7969930296323065118788) (lf 15101206729) (lf 15101206729)) (lf 974899)) (node (node (lf 11879456909) (lf 123155772080156) (lf 11879456909) (lf 11879456909)) (node (lf 9076626847213796245654) (lf 7969876220142187741192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 66526963769431) (lf 3326211)) (node (node (lf 14832345229) (lf 8486340043499488362550) (lf 14832345229) (lf 14832345229)) (node (lf 141300197630113) (lf 7453277327278972731424) (lf 141300197630113) (lf 141300197630113)) (lf 12986944728738600517712) (lf 3440961)) (node (node (lf 15369347237) (lf 123158187999296) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852101) (lf 8191264187117543702566) (lf 48933703852101) (lf 48933703852101)) (lf 135805726941383) (lf 3375485))) (node (node (node (lf 1351813) (lf 125358553464916) (lf 1351813) (lf 1351813)) (node (lf 4362477613) (lf 9150621013826612281444) (lf 4362477613) (lf 4362477613)) (lf 1728707) (lf 991351)) (node (node (lf 10403111059) (lf 8412535047308448284716) (lf 10403111059) (lf 10403111059)) (node (lf 102816351084699) (lf 7453232280287582666764) (lf 102816351084699) (lf 102816351084699)) (lf 136903762026697) (lf 3162383)) (node (node (lf 14966595743) (lf 123157516910646) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 7674755349754201849888) (lf 13624729795) (lf 13624729795)) (lf 141302345375905) (lf 3342667)) (node (node (lf 3288637449) (lf 8634085138372831739968) (lf 3288637449) (lf 3288637449)) (node (lf 114912455598217) (lf 882806693846089776) (lf 114912455598217) (lf 114912455598217)) (lf 13355938164705535279146) (lf 105563585773596))) (node (node (node (lf 1206988891270283277) (lf 136355146301546) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1499315) (lf 7305649318299359805448) (lf 1499315) (lf 1499315)) (lf 1761367) (lf 1693419988264583256)) (node (node (lf 118209782145171) (lf 8486367059599694495788) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592311) (lf 6125012669280108625942) (lf 4362592311) (lf 4362592311)) (lf 122059885199514) (lf 3391773)) (node (node (lf 106113677910173) (lf 8486367067296275890234) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907571875973) (lf 7969849213937586257956) (lf 125907571875973) (lf 125907571875973)) (lf 15504007363) (lf 3277151)) (node (node (lf 102816082649251) (lf 8634031099575349706824) (lf 102816082649251) (lf 102816082649251)) (node (lf 128656686538946) (lf 909831590682116158) (lf 128656686538946) (lf 128656686538946)) (lf 15906726117) (lf 123156845821996))) (node (node (node (lf 1695903) (lf 102265050841116) (lf 1695903) (lf 1695903)) (node (lf 11437260579116744491030) (lf 7674638242969750470664) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 122609976631447) (lf 1941725)) (node (node (lf 12550643867) (lf 9150548925446248644652) (lf 12550643867) (lf 12550643867)) (node (lf 864796144299327646) (lf 828753601236353050) (lf 864796144299327646) (lf 864796144299327646)) (lf 15101321431) (lf 3457325)) (node (node (lf 11476967587) (lf 7896161328929044070458) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 909828290939273254) (lf 127008023060679) (lf 127008023060679)) (lf 1892455) (lf 3285391)) (node (node (lf 95119232770189) (lf 126458065109076) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 1071967774337515594) (lf 14966972619) (lf 14966972619)) (lf 16040960177) (lf 1523770)))) (node (node (node (node (lf 2483101701) (lf 126457259802696) (lf 2483101701) (lf 2483101701)) (node (lf 11879702695) (lf 9150593983432754987092) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322158224) (lf 8191327257303536304202) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 13651122103079349665842)) (node (node (lf 14026940553) (lf 136349911810076) (lf 14026940553) (lf 14026940553)) (node (lf 16711622839) (lf 8191264170624869285896) (lf 16711622839) (lf 16711622839)) (lf 66526426865737) (lf 3383707)) (node (node (lf 2214846487) (lf 7822284278442500816950) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620231053472) (lf 909828290536620064) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 123710025212121) (lf 3178821)) (node (node (lf 6912598055) (lf 136352327729216) (lf 6912598055) (lf 6912598055)) (node (lf 114912455614661) (lf 8781623047872106397734) (lf 114912455614661) (lf 114912455614661)) (lf 2040039) (lf 3473789))) (node (node (node (lf 4899086345) (lf 123159664394326) (lf 4899086345) (lf 4899086345)) (node (lf 11879702701) (lf 828744803935240200) (lf 11879702701) (lf 11879702701)) (lf 51133264076869) (lf 974951)) (node (node (lf 1286291) (lf 102266124582956) (lf 1286291) (lf 1286291)) (node (lf 102816283967642) (lf 7969786150348663422988) (lf 102816283967642) (lf 102816283967642)) (lf 1117012018962530504) (lf 3293455)) (node (node (lf 12819095703) (lf 8265096208204882935862) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 7305658340891777351716) (lf 15235375299) (lf 15235375299)) (lf 9445746397716005126304) (lf 3260753)) (node (node (lf 1400875) (lf 9150611986836148224064) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 1071957878195994672) (lf 14564335817) (lf 14564335817)) (lf 131407411765419) (lf 123155772080156))) (node (node (node (lf 85771571798148) (lf 7379472334386467536924) (lf 85771571798148) (lf 85771571798148)) (node (lf 12550856883) (lf 828753600028393480) (lf 12550856883) (lf 12550856883)) (lf 52232641470535) (lf 16712130777)) (node (node (lf 117659959222418) (lf 116559775957036) (lf 117659959222418) (lf 117659959222418)) (node (lf 4228309039) (lf 7453223278585886048278) (lf 4228309039) (lf 4228309039)) (lf 6241820701) (lf 3277089)) (node (node (lf 123705863938193) (lf 7822320309438543102010) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026930679425286276) (lf 7969930278730879074340) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8634112179769926238370) (lf 3375461)) (node (node (lf 1053944579064430763) (lf 8486466154184659615816) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6376005711) (lf 909834889216999492) (lf 6376005711) (lf 6376005711)) (lf 15906676909) (lf 136350985551916))) (node (node (node (lf 1140957193) (lf 9150422815860589019164) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 891813890416492552) (lf 101717107957927) (lf 101717107957927)) (lf 135804653068439) (lf 210014640652350)) (node (node (lf 1286173) (lf 8486529189186280128556) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 909828290133966874) (lf 1581121) (lf 1581121)) (lf 123710025162911) (lf 3408183)) (node (node (lf 12013854883) (lf 8486511182484352008250) (lf 12013854883) (lf 12013854883)) (node (lf 963883583378350274) (lf 1071957877524906022) (lf 963883583378350274) (lf 963883583378350274)) (lf 13208400238163494748198) (lf 3359091)) (node (node (lf 130304007577741) (lf 125358687682646) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 7453367415764194721854) (lf 16040845519) (lf 16040845519)) (lf 17248936113) (lf 125356808634426))))))
set_option maxRecDepth 524288 in
private def p26873 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x71c37587950df208ea697c275025605cc10882a903961bac3ca870d1a5e06c41808d8d961609bc58f4d8b9b1206c4623802d15e93626095817304220aa40548d789b0f08445b38af915c62adc09382a9015207a40e486f10eb21b5407381011a1e2c3a68cc12704ea3462369c6d317062f0c6c2c1b51519360639c840a8da736045b68b6715f22b8c154812701521b446b486d301d933760e581c902e2079466e8b408da70aa410886d30eee1bbc0e581711b0709bc5a046d18152049c15486d101d936066c0827515ce06d45204d819b02290c0da8afc9b03086c0938d81055205cc0e586eb0de21e543ac870d0daa34bc6b7c12701da35bc0548ae69b032e8c6bfc1b514d935f609b852702cd35ee108823a9af303b46bbcd11039535d62828d73886213526b7c21b024e06d411b8a6d14820aa40548d6e9ae317641024d6f81da0724688cd110da535b65dd8d6b836a2a026b4cb7704ea2baa39bc7110e6d1b363c986cc9acf02c400c4d4b82ea08b46a54d65826601ea6b1c1750335339e67381ca9ac308a42f94d5f8052168402346bd8d7a01b26aec029188d33860148ce09ab700b46234d5981fe039a632c02d18c9355e0148c649aab02946a9c3f300f5354666a8054809b00bc0264d4f8602053a6a6c527090d352e2c581a89a6b1c9c35046b780da34d435b4d4981fe05926a3c62f05ed351639487338f2a1cca662c24700f51e0e18981648e5701b466280d28d7701b435b86bb0f261e0c350872b1a870104002836e9a8325d42f189729a7f0e642034d3d99c6055269dc1cb000e039a69cc01d00a934de35286ec86e30e4c1b84d358f261ce420446c18d8201b2699c451098534c635b806c8f031e6c3c0861e9a5f0aa41714d2d8a221032387c7770e1d32ae0368cab02a934ae0548125055209d407386d19a321b1c3684cb7864a0f74347c00b00da32dc3474d298eb21bc2690c5111a41349e39c840c8e471e0c3914d25815e32b2397c7110e5d335666a806c9a471ae40364d2187be14de036840d0a6e1ada68fcd03060d347603f80510082346e35286ae9a3302a40684cf98c5e33e268bc2c9046e0c1a68ac2c305a60c0a384c79b0e11344e36386dc9a231ddc3774d0f8056311a686c7410e221ad2685c0511a131bc43ac86b29a0f025c0fd824a9a0b025c0fd8cdc9a071e2438b4d01843e069a67fc65919fb19c43c3879b0f311b9e3be86e699f701bc663469b8d361d2a650c21f194133e631b865899ef1b1c37647898f161e2235fc6bf00d91d163cd874499eb02746634cf382c20c7a678c64109de1a02677c13b05f933b612782dd055932a604a8ca899a7024c6694cad827e32b2675c30b01360592674c1c719cf01b465b86ea8dd31e4c3744c63805a318a672c2ff05e91b8e3c186e299c71b74352c7830d49338604980428e0f1e943834cdf80ee0bf261ac02b00891ab63ca86ac8f471a043388c350f453376019805c99b71e543754cd982c20c8266bc11d020201b40298cd58d6e1e4c3554cd380520172668c6bb00d9333e03683710d7633363c1872a9997044c0b24cc9805a3112663c02b00851b1e3c186c6998b1b1c3c186ba9987022437dc06d0d7e08ec34ac6950df532a60898ca88d871e4c3614cc18eee1b4a65fc39f06bd32f609280d0997708ac14b4cb98f2a1b3a393c7930e4d32de3ca86b8996b1b640a84cab99561b62659c06f049532c6054869180da1ae434886cf01d132be05780da8edf1e6c3b74cad850a036a1ddc3bb009132ae3c986b6995300c402e4ca780de329603882fc994708ac650c175034d327e1158c9d82ea06a264dc6370cfe30ac32b4c2d805e0eda17bc63718590bd617b807505e91c1603b82f88d3b1a743824c998956199a64bc17f030218b234dc69b0f1d325631c865699271e1434fc69f0f46324631b86809907320c38346998f121a6438b8302991f192c14f86668543192c34382a10ccd323662980188e271c4c645c69f0f4632263218680990f1c4c37ec7a50df91d1e3c58746990b00dc0cd4c838f4a1e12640c1610a8531fe15d82bd04ca077263ec249048201ea63dc5f50cf131e600980150abd31de0c2822903b931d611381da98e708940ee4c718c860b5c13c4c6f8c661244211844098db003400a835c98d705e40bb82be98d30aec15f817718cf089c0ee4c65813a010a631c3c5009131862c2862c98bf01cc03b816698bb0e04326837e808b026c0224c5b800a00041ee839108ba0dbc069872d0d931ddc3644c598702315e2c2858d0c59315612c82708ec719c43b1878b0f39314e0bc817b0c59120e326848307ea0e02628c3f506fd313e04d8c4d82660592625c3ff00f5312631086270909311e04d80428eab1e4c3aa416f815e03320b4c16f00de05a2622c3c3008d310e1de80468a6f1e4c39c44898912188c24145298a6e14c433c45218a52148433c4c41890a120c3268c3f87e20e7c61ec32f07010ede04f83b7008930ee21984350c5630dc1384c398ce20c0c3cc879b0e2930de0cc8193003130d63d28796986705f40ed4c318c5e19642b287618f0e10663cd87608823104420c807a985f18bc31b85990bc230b632c867f18571e14614c7a50f45196e317863d0cb510be216842f0031309e12782d1184b0b0c15541af82fa08940d74c23834206e232bc62f0cad) (q (ReplayFast.packedGroup 6 0x1be6044839d0df129661378a58996300b402142e3850a0b8a64cc7311b0131462ec8202971f04d40b24ae3865e0e8c1b04add845e01ea3cac06d15ba2c3c3ca8ae316ed1e7e3cf86aa95c708340468ce1156e07a40808bc3168200b408e8d25009233ec0218ae300e2027c5c980d100a2000c01281c71712336c1d28d2307ba2e3a068c0a9023a1abc35586b10d8e1b3436f80d101ce053c13982a705fe0bca627c09900c1311e1c4839d07262e545c784510ae60cbc1b04bff880a05425e1c02302e22c060288d09038d2b76687879594ca06dc3ca4aaf84e60a143758ae294eb028c0b3479d866a0ccc316479b80660804030479982521cc237cc3e108111b4611782fa85c732b405c82bf05e901b617186d100da2f0c57e8ba3157a085c154812702e6072c3778cc10df22c5c08080ea8df3343c3cc423b94ea06cc5a6406d85c601b45d481b11ab101b63ce82e3041e1b440b9879b19b61be40368b0115e62aac180808103d208ea036c2e300da09cc0b9820f0da21e6c0da81b11a521acc377870f0f3a2b745578b1f188e2f5a56ecadd15192abe557808303d2313c5938b55020200b40288049004a0ef45ff4c4f8de20c041378b0a955f2abc5648c4786021bc23cdc1c70f3607a4555479d85c61e745d6c1b1036a2d146ad8a6c95cf028c20f47a58f2e03723cfc6cd01d11e7617186d100da09cc3ce879f036206d457a8d5b14851e7e0b9820f0f361bbc38781b1036a1e7c5738a8c8f3f06d40d881730de20bfc11b82390f3e1e8652c826f1ad91e7e6278c4701fe00b43c58ab08f3b0b8c368806d04e61e745808ad91b1635da3cec173041e1e6c3778cc10e1e06d43ce8d1315191e760d882a90de235bc6ad8d8915bd1e6e0e581c7055207a456446d185c63384368879994ea06cc5a68bba8da3338417186d11afd0a6601882988da30b8c670806d0da236140b9820f04e606d45258a4306020aa437881cb19b61c323cbc65105251b460d881b514b200cc14cc1131b250a46148862505310b8e036827315f22e0c5b38b6d0552085c1718ab703d20724377870f0de20bfc1808b0f16ee1b44532826f036e2d02368cab701062d9c0f48af91b0e356c6278b4101fe05c43c542e395f22e0c0938b67042e0aa45b6806d04e61b44587830105c61c3466d81cb02e21e565a0826f16ed1b4657c86d115c604cc09382a90226025410b816519ba0bfc377870f05c51e4e0948cb08f17085c697477f8102335a241c48309091df610b8d0a8ef7022c69f477987be34b23b9c11f01a50dc61ee83708acf18c42b344458c661112221c6330885196631786588cbb18bc32e44418c6611022b4c6310ad1158e31885628acb18c42b247678f161d9a380c78b0e011b963c586e48ebb1e6c3bf46f58f361bd236bc79b0dad1cc63c98d308e3b1e4c398471b8e3a1c6a3adc75d0eb51d363ae874c8e971d743a5476d8efa1dca3b4c77d0ed1187e3d2861e8e231e943b645d38e22174a213c711084d1dde388877a8ea71c443a947418e221d02392c7110e491d663ac87788eaf1ddc3ab47518eee1d4236fc7770dbd1c863ca87208ce31e84338477f8f3219c23bac7970ce11d0e3cf86708d2f1e74338461f8efe187a2e9c7750ba5109e3a1842680171a5c00546938d26002a378c2a9024e085c17146eb815232f2369c13519d51b3e3248c988d730cdc62843b7813e3322036c6d30d9e2e0c5e18b01175a083c0b98d97164e04740468d8f159207a408081c70dd61bc43ca87590d721acc03680510036007401283b71519363e5e18ce11b091b565aa826f17ad1b3e3698d8f0d9e1b5457e8a7516da2e8c55e821b02e601fc0578bbb1b222c5c0808d2f03d62d361378b4c8dab365c36a8af91aef06d452146d58daa35fc0b981b515bb08445258d7714791b561088b6714ca2c3c55b82a90112040400e81e915b91b3e36986cf15fa2db45d181270552086c0b981cb0de21d6436a80af01b6367c6d1c0ff01d51b3e6c786cf1b4335fc5b34d998ab600626acc26f16891bde3be86f68d9f363c3698d990d9e05cc6ac8a4315e602bc06d8aff0602048404482111b3e03fc6d087950dd6071c0f3826f15e9368636d814e9b3f01bc6cec03100bd35660b982110552072c37887590daa02bc06d806f0062049c07580ff00bd1b3e1088a6515f22c3c044812705520c0405780db00de05045cb8d9d0f2a1b3c37581cb19ba001c6ac4d9d8d721b6c03684f102a9366e577814e9b331b4c6cbc133195d36562fc86789b27025402f4d918266036a6c7cd3b0da535e604f83b1160e0f745824d77810607a40808d2e9a7702bc67d80da9a5f0aa40e586f10eb21acc685800100a1342e09382a9180b35dc0734aef8dbe1b6c3bb87950dde1b3c69d4add9a160722369c6d315ba2e0c5e18b01175a2bbc107812502e6344c593808d19c22b240f48101038e1bac37887950eb21ae4359806d00a2006c01283b797fe01241db83a518120f746024d1383622b9e6ad8b5495bb2b7457e8b6d17462b9c09382a90152086c0b98d7895bb33846c38add15f62b9455c808303622d146ad8b13060204040938d191a26053a56ec21102e634bc56c8aa9024e0aa404181e903961bc43ac86b30daa363c56e810100a200040734d8f9ab606c456f4d2f82e608446c58d2f15562bcc04181e90602) (ReplayFast.packedGroup 6 0x79452086ed0dde336c6cb86e30e1e348c13981a302e2179455082230495180610a817301fe343c54682a903961bb437786c70e1e34640b88c4d14810176003821502e60174300879f0de3331c54682a903961bbc66080ea8c030174003821502e601b46638a8d147a0aa469581cb14821bbc099870f02261c3202ec06d000e08540b9805d0de21e7c6638a8d0552072c3768cdb0d8e348c68c83d9148201ec0a08a9f07be0fb454e860115411bc602e8007042a05cc3788a8d0552049c0e586ed19b61b1c6918d1907b2359452046f1800e08540b98d5d15920aa409381cb0dda336c3638d231a320f646b28aa880bb03fc003806d04461bc402e8a8d147a0aa403181ff057a2e5202ec79f044608540b9805d14ca2b2456982a90056072c66d8d2307d62b341d5c3ab008d0176111821502e6299402e8ace94cb03fc11f8cd28f3f049c08e8b2680c703fc03146f180da1bc403a81648de308f41898ac519a62a0202ecac915a60aa409383e119cd001e0368b67155e01b457c8b671746299402e8ab70de22b9403f801d0da62d0400380a517262c5c0e4c0410d461ab4029400796ce01b457c8ba314ca017455b86f103922c3c577811d15ca088403f801d049607940688051000e1e7a577c30916ed07260368b671746017455b81c90de1183e30786070cf107260e48aaf843217f45cc41c995f22994572807f026a0c3c0508221003a092c0f280510d5e1aac36386e903920a9c1798aaf16ed2b9607f8101161e02845d746f19746299402e8ab700fe00745b38af900da2e0c10b82a9024e1bc43698cad15de2d0435586a100a201040f28389162e2e4c5c480a5161e2b940a882ff0a0e092c5c7c079083d2e265d18a6516ce2e0c10b805d156e01fc37886d31682007457c8cad0d420104355805103ca2c5c5c98389024e01b40508b8900f20f6412586bd0e1e05c25c4c0a1083e181c2944b17806e0e646238b888de32be45c18b670552085c5d18a6500ba2adc03f806d01fe040458780a10de22e3c12581e5162e07225c7caf9156e01b40808b0f06262dda378c0a1170601d4378870d82e20592378cb83024e0aa410b870d1972336c3784b179a521acc69c46f18396001c076417185fe0c4c37882731b2e35a202ecba314ca2be45b3806d012e2e3c587811d010e01740b88b410efb00cc58b4171844205c45bb8309172e092a02ec05d16ce2be45c1877d15f22d9c5c78b0f1706085c02e8ba314ca021c154811d15de054465686a116ee01b40208d8302e2072c66d8d23080a2eb25c7c113171d017603680971746299457c8b6701fe34145a08171171e2c3c08e8087006201745cbc1e50bfa18345cc8b9304320f846744b958b8a20025c7cba314ca01b45bb8b67012e2be4189860d1726022c5ca8b8f17052e566828b4102e2085c154812703961bb466d86a51a0a2d0400f80971a4601043068b93073a0f7c5ca8d7d172d32de1f087308efb0004001877c995b0aa410b86cd0dd2312c00381ca978704d418782211785312e154812701cd2ebe1878b8e97472be40368ba31a1e2c3c5d78b7697870be417d825f057d2ebe55b8081020202745b38bc317060c24110824b175e17740c482069787085c3698baf98ca2d025d6c60d17252e8e6ab806c96db0ba403d4b4d8c1e19e25a2c2210286355258bc1fb00c12c060a187a095fb0334059827095f714542034ae5823a366a568c32506dd083e2f6807a80db01b41078bba9597037400a837e957b054402986ad0db5083e036820f175129663ce83608f4308bc62547958baa171a107c06d15fe1e540b9820f14b207a40e38d29010601b43d0811d02022eb435f80d1003600945408bdf185a2fc41ee8be7074a012252cc06d158a1e540368ce11ad508ee1fd837e80db29640368b6d174608ec55e8b6d042a2bf458b810101022d34369c1eb178508ee687823a81a3007403f8b0080db29640368795041e1b4c04680d115f62aac0b981e9038e336c6928ad9023e348c6bb802b008635e402440d1836a2b2c53680d115ca0a1469d40d195962ae453680d1003600946568bae81a32b2c55c8a6d011a06c45a2802d0202010c038806f01a2014a565c173011a083c5658ad103d204040e38d290d66015a622c09f18892b466928aa89597083c0b981b11596000408e808d1afe356c00d811d15620edc567804918c60ec45688c5b159932b61de8048959704740468bad147a2ac401683b7159e32dc5548cad0092029c5654cb7876e2b3c016811d01520124565c3bd07622b2c65b8acc9aff02a408e808d147a356e0f48101038e30141538cd6975b023408081e916011b4e3ca820f14b201b45d68afb15562bcc0f480831aee356c3698af501fe2f0a5d6c7950f422eb4589479595f21e545b34a5999c2296411d8b6c9adf0fc41bf4d6d8a2a054269fc3a306fd1a4e06986c90d2534c61f8841e9a5f1824301867894b3338452c8da09a5b01c403782f899bb0c2c1714a5999c2296466e4d13840219e2685c099022e017a66bc6ed19ae1b1c13986ea94b306c40da8a589a130cbc1ae4cfb802e0d7a675c56d03353396629819a99bb1e5457c4cb58e6232d256ec3d907be0f8454f8aa102862b7266bc11d0dde1b7c672814e8f431e540d88d8d036a06c468787a09993096415f4cbd854e0be261ec3fd1879))) (q (q (ReplayFast.packedGroup 6 0xaba583c65105292c1634685388e871a2420b85428b731d0c3b685b896071e1c32e4aff83aa0afa57cc4e115eb1a2433c4af38a9e1702577c68d02c20c72575c4e515cb03dc2684adf8e962b763c7865695b31d1c2214ad38d1619e2567c7890886185432b4acd8aa6154400c4ac98856133a562c23f19892af6681830482bf057c0ac807a957307542e14ab799fa195a558c1d505712abe0ea8aab84b20ae2554c17703b92a863c48770953b15242dc4a8d8d1a19e2536c227056a33ba532c09500f50e8619783a106fd292e01a805e94871ab43944a41826e028c6a94a3d8aaa1702400c083004a35423cfcd3500811e0e014805e8efb140421884ce8a8304e405b80fc8a77150433a853a8e1b02f412c80fc8dd300bc62146d58272036a369c43109c213dc2674601816204c408580fc8bef0cbc23e823a8b2f021401280548b2717dc33c43c18782012a18bc1430a0907fe2ae8d988397005405980b5070e164c2cb862c81d7157c316406d89d619e2033c33b067218b202ecca9022600c40ff8066800f01b402e8007039629b404580ea8397001c02e806d03962c4c0408d571571072e02e807d000e357455c808503962ec2033cd0b0a520c5c0b4400780ba019c03f808b00da001c3068ace800f0174033808b010e001c03681b30c0232a40fd8aa08c031b4c5854317862e19e2154c3f10701019e02e806d00ce290c03e8d571556021458381cb8786012a033c05d00fa001c0368067039633d451e808114962a0469286011481072e6ab8a8100fa0c240e58135199507f60ff806080cf0174036806703fa33d451e8081149507f6033805d00da355c0e5ca4b011e183454e406780da001c02e806700fa072c0fe8d0f150107f6033807d19ea0c4c5468a3d03fa0aa40428133153a05b415e85290baa20020e5c04f0226343c54081730f0607f46ae8ac903962aa20fec173151a29040e5c2a91a3233dc0e5405d80ba2ea402e800703fa06cc6ac46d3812e1df2202c25704e10b8e1d7804683fb01b402e8cf514d903ae3068bb081a31a2c18e405d800e01b40b9821500ba03ac11080d103fa2aac00e81b315ea2bfc18482e315e6183458386d500821a8437481cb054e1c342fe8ad91612047c65b42e395560074050824b0c1a079436a81c71a6e01020fec0d1044206cc57a8aff0612341a068c221042a05cc202811b023a04a409281b30da60b8c5a98b1f17ea2b14050830f049607940fe860b01a219e407f852302d50b8e1848405024a0b8c53246d38da62f0c58f46ed87f60e1a369c3090442341c56f8cdd1615101610a81730da606cc2028ac516a6007437680730142029458f8bf102021bbc0688bdf03ca00ec2b9819b002e1e7c66886a500820e241af479f87c20f745fb8be70b121c3e1d183808ddb088437686bf0d7a34a436f81c703ca092c17f830f163e04040a746ed8c1a17f45f883e117ed1016387806f155e1bb43cf801d020210140e44aaf8612088435f8d29197a072a202c70f014a1bb43cf8101155e101455e4aaf84de2d6a3cfc0a501422cdc1f085fd16711c3e1848221049607940e38cdb1a52348c3598d390ddb18342fe8acf07c22b4a371c3df0e611b4e04b822103661b4c184877d16a51b4e04b821502e6341c12581e50c1a17f40e38b5b0dc62d72075c05d01d61b4c00346d5960e0e241c98399160a2c0c197803b0ae60d7a369c1b315ea09bc57f40eb80ba001c03680eb012e028405286ed15922c9c08082150da61b52377c01d07320722376c79f042a05cc15481cb0dda1bbc66d86a519821b7c69181b30e1e312c0008041155e09bc58f8bff17e12abe5858bff16b503ae02e800700da06cc075811b00d6049c094879f16aa2f5c60683130efa05b456485070a56149c00e8c0918161e2e1ce804102e31aa43a0840c81d7017400381b30daa01b4003805d036603ac10a81730552072c37686ef19b634a43528cc10dbe348c35981710e1e312c0008041155e09bc0298ac48e1f1c3c137878b15891c3e5588101161505c6003821502e60aa40e586ed0d8e3464377870f198201b402e817114ca04cc6d1816494cb06cc56f826f15d51e0e099878281d703ac3be8b5481d708540b982a903961bbc6608a6501d52abe5858151080a2a863068b5a953f050406d4a6581fe36720d1c60b0cf1018e643830280bb001c036805d00c633d4521406380c601bc04e8097014228f45258101034629046928a8083470474110821502e602a460282a705f20c245404063998e018c52081a315011b8e66d83e11a45068e18482e280c72a040548125044208540b9830900c628f43008a4b0202068a300c309026a35243714063861202a40928221042a05cc3008a4b00c6068e60282a719ae068a031c125042a05cc03181e503fe071c0188cdb1a462b7454e8d0b169918060928221042a05cc53286011a45068e0d1824a94cb04d411083d900f51e2e0808b1e8e1b04fc1108309050a0bca378c0a901d11b8e09a830f044208540b981250152301415382f304e61bac36286018496336c0d1c1e5038d0176003821502e601b402e809d012e02845218a8d149628f43cf82a90202301465680010d56014a02ec05d198e290a02ec007042a05cc036805d03461e7c3788101198e292a0d1c21502e618046878a8d0552049c3c58d2b0396) (ReplayFast.packedGroup 6 0x20ca0b5c13102d525fe2f1897e8b7317342a485b89787190c5e14e33811638ca6a1c08b1a85373e1938dce9cc7021c0a841cb87fa072a086c1310219385e2ec8e169c17008c7054c0d81323032730c08500a534de09b8d368ddf02143774e5f811e1de268ec01d1a391d6627387589caf139472b427f82fe09fa70fc3db1c3d2d763458b5c9cbb04cc06e4e5b85ae32225ccc4db173133262728cc88dab02dc36a41fd813207f26afc0931abd34e603f8d3895e7175c5794d918d0a3642685c0311a1531de2de8c76986708946194e599ca639640304ae587ae005c19e8ae503c13966007801103ba01e41eb4e5781ee134a72ac0f709a218ac15f4e5380e201cc0ee801707ad3946114807a9c9f0fec23583a09c9b12cc29c4e4b8f1219626d4c1611b51392612f82929c8f0d5c6cb4e4589521152721c18f0ba22e8a13fc27f035539060ba81aa9c7f2a8432b4e3d8c560a5a71dc259057538e63de87b9093e1f1a71bc6510c9e0e0a71ac65108fa0a5a3d0c0930f4138ce1ce8afa8f07024c3c14e31805605ba717c5731c5b05dc0cd4e2b88561342714c13d16cd389e316879d1c4b156400c4bad8c6e2eb2711c32f1add388634586109c3f0c9c1e54d87857e0bf2639c5891b992d2e0be8c72967f2cfc0da8b4a821b04346c34e1d89d2386e3448b4c9c3302bc14080da9c2f075410143c5813a0f1270ac04b009201cc008837e9b6718e42a38db30cb1384e38e83ca9a77166c1b046998d321972694c11f011a1caa0e2c1c51a5234ea708c6230c560a6a188c3110cf12b76096846301a51d36275835c88cb18ec232874d15b92d2e0d98b4a9c1f291c526838b14913836299852d0cf1382e0f680549c131a2429f4e078eaa13d2702c1c1184d1a6e34d865c9c0719e433184c29c03380453f839b17b938061ca838d14f937fe1c98bf89bfb0e745f44dfb992633e26fcc6050cf137de07b8dd2965b2cb41c98b2e9beb14b46974bad8cae2eb43c24df3999a33426f8c5490b9a15926f7c6270c42121a5afcb5f036606dc5cd860d16dd2d7e5a18b5f036a18345a74af1823e2bc25f0c38f17c137b631b867c9bd70b4c6484de986560f2a695c1251a55379e27186789bcb2dac53f4d998ba236625b5c39307322f7259fcb3f036e2daa6f1c1b1036629e26f0c7210691377e21884869bbb0b5c64483030e361eba6edc1f5049537662728678969306d40d98b489baf177c0cb8b37966e09c21e2c3c50095350e353872d0726350a6eac6270c56061a6e9c25f0575374623880dc9b770c941c6836e805300a46dd43bb805e0eea6e7c3db07960d2439187349b9b0ff41c04dcb8b2232726e4c07700e605b26e3c07300e217ca6e2c213010633426e1cc97034d370618582b89b7f10cc6dec33f0c5936ee04980468eef071c37987770bd136e635f85e88b7718b41fc85bb067e0f5a6dbc0dd053536d607282ac9b671e1c20c85629b6310a46d7c6510c5936b601580489b5715242b14da989d214fa6d3c135188d2e5e26d8b969b4b19dc6d1c119006201821abc65109010d3e1a78357003107ce2e882c9031e08dc0f94bef806a01925f2cbe5150e0e3c5f74da194be2dcc1c78b749b3f178c2be4d9b96ca2ddc2d88b7e956f18bc25084dd156d354626d86331aa136660c78568896312c46ae4d9382ce0c72625cc4b0a3136462578d5c9aa3093c16e8d509b1f13b42694d8d8bc219fa6c5cd690cad36263a284428eb312cc22a46bf8eb21afa17bc62f05ba0bda6c3c4e102cd36163458b549b0715242b2467189b619c2567c6970e971e2432e46718c5e127433886970e962b3a2dbc1c10b6d360621584d49aff160c3164d7984f635ac32c4d51858a35426bbc63d04f6195c6b5c69d0f21346e00e80411a3634e26b4c69b08853576324866695b32b6434b4d5b8c5e2ada6acc22502fa06a26abc21f1939355601a80609aa70fec62c4d518b9e07043ba87070555060e0c181850c5935263168185057d34ee10686be9a6f149c282470f865e1c3a695c0a90e55348e1f287309a330a2c06d4d0582760ad407e4cfd8c7e19fa67bc13500f533d6050813700f533be5f1839917f133a61fe838499cf08740fa8cdd82ee076a66dc015180a10bc0664cd78a9230c2669c7610cb1332e219847b067618b2664c43115c9331601d8a588e8f1d1c3b84cbd81ee0afa3cfc79f06dd1d4e25287530d51185e39b800a84fb13a4697427784ee185c13e4cb7803a014a656c1e9100132a666086b100a5039e09280a901cd3136110824a98971d6c3384c47844e01ea621c22b034d30ae15982f4981b17740304c0980760062602c55717ff193c3164bf788e22fd609c80b701c52fc61fd838496a70fd45a94bdf8b6a0b3c0df82b897af0b9412f82b897870b7432d8c2b0d012ec611082fc975f2ea41904bad985219f25d4cb450a852e8e2a385649733108c2478442972f108c5cb47ad8a321d6c3d64b97891e33c422187470f512e5634386789727139c33c4b8989ce11525c1c43109a12d9e05880fc96bb09141904b5b844e0bea584c2c316112d562ea867896a70cdc1c04b4d8bba19e21b2c42b08a90d6e1ad801106c92d063418678967300d4198835c966f18a42ba4b278d0a19e258fc78719f12c5e07b8cc896271d1420c85630c321102587c4e11617176c33c4b0985a6)) (q (ReplayFast.packedGroup 6 0x2132789c0f705753b1e2dc86371206363c3eb4a398c6e03dc27282bb057e0b3c0df8a389c7f18f46c74a3798d20aec6a48a37050e09c26eec03b06be36fe00b819a8b7303242dc4d8f8a9217347634cd78c6e324a589cb130ac91d2e678874b0f5128e632b87870f0a1dbc6148a9d19220f246c74a3781ee33242818b5a937f10ac78d4903819216e44df8902946b03dc6344a2f8c6e062466b4a25859237723b0c5cd0ec126fe26d849d136318dc07b82bb059e195c3c387850e8a30a42218f271921240e2dc883b01ee0afc0df82bb059e18dc78a84e501ee33242698e65079238fa2dcc2590b7236fc73b8a3512060c344df4903944a18cc51c89030b9e136c164875d0eea1e9c3888bdf146e03dc15d82cf19e228bc218864d1a9116e61868dbf0b7223f44dc82c904b226c407b8e3b057e0b3c0df8c39831e08dc38ac715060516e62dc830d84b20c322dccf291b7e26c461c85b898ff10cc6024c3984b236fc07b8e3b18d20b3c62a82871a922e5c2188846936317442e689088b733ca46df84db04b203dc2728e3b057e2d6c16781bf18fe332426983c913623c4c3188c39059216e2186c0f71c760afc634830d18a93ca66df883c9e4f13b42108aea9b073434203474784b20afc0df87469ad335a432e4c3993820b2411b8c38838b08340e248f18ba2173447847618cae1d846c14f25892620fa791c2a518a93c861a289c69e3f0b5c1814f1d8d7a1d5c27a47ad831e3c72340c7ad0d01099e1338c669b7f36fc785c68705463c2c088810b0cf218141904f1d846e07ba3a3c7470b6939d673a85b49ca7178c46b45b58a9216d26a4cd4918cd36fe27280f71ca6192466484310a0213541eb82591b7d394e78d862b1ca53c6e27280f715d6135463f89d89ca703dc15f8c691ca6315463f829f16b51e8e50d86410f453c660d0857c8e2b1c5437a81ee9b0313ac07b8d809e2f1e741af4eb19d62283a785c25905463c2a783cf07102d3c562768dfa9483313c52081189e133c2440d4ef380e61412729c4e509a62b9472c8e5300ee3bca73bc0c901ee096473b4f13972e23da4d8cb9713610c3627280f705d20c3418586791b4a01cc7298d751cad3c4603b841e9cef176c2d38e769e1f10cc61b4f0d886618b2785cc6904e13c0e62a829f1e053c26248883e9e0f12544194f0585060ae2781cb5b00de04d46d24b5b857e2d6c15d4ddd846e3772780c3f707ad39de15f82bb044e39da56fc63b15be31ba77fc7850cb13bf60bb8ef09df717847104e799276173c4594e779cee0774007801706b92ffe2a68bfe988328242e788e2945b127424f881a9297252c24d8932943f365c620498b9316268a4f1c2370605262e250898a927f24fc24f893093b7213c411849b107927661fb850493a3276c4f189d113b1286626d8e7893d73bdc15c49db9432276c4f54a199432287c24c89d293b7124c24f89da93d727ac2488a2c93b3287424a89d89df33bdc15d4c11892e128440c4b2b9036126441f4b299652304428a8b2a9653143c2868b289def099413380189deb195c490c63d0c762482779c16d02313bc610e81dc98ef0ae463b862c9ddf0cc41eb4cfd84ca154c3164bdf8a96178c5ef8cfc9ddb176c5a04db785ca097c6db4c7f80ea050c63f4eeb89de125c5d64ee9803209947134ee789ba2272772c0db0915041e26e81069dc70b5c6784ee18c9e15643164edd8c4e188c76e4c67857e319c15d4edf96f206d45414edd834a166276dc7610cad392e271842b08aa0cc4645c03906bd2b3e7258eb48e2718bc56745138c9a18b2285c25f05de0ae2284c2d70a16144c28487130609142e16b865b1d1a1e142858c8a9db3281426e88989daf265c26e88829dab193c71347718ee21d9c2be4e779cee0772737c5dd1cdd3b4e2f082310c210b0612f82c09da317346698daa954317345508eb49d9f17443ae4ecd88c61caa73bc5531ced3b2e24d834508813b2601d83608cfb178c31f867c9d8f063c6184ec58ca236fa761c1bf15393b063b4857a9d7f151c31c8c309cfb0aec32b82cf1cfa1e123d1c4ef0f453af632782969c7f38fc54e4109809e042275dc49f0cb53ae6326837709013ade31c86589d5b3ab41eb4e5589ca39526dec33d1b7928ae249849d14553ac62e68eb09d5b01e40398eac9d6b152c2f185b29d67097c17282ba941f283c2e888e89d63173c4724eaf8842110a756c24b1d353aae2ba85a706b93aa6754889309ba27ca754c4db09be225a753c03300bd3a9616b83049d4708c41014ea187de14e274fc09900bd2c4e3b0865c96072c4c5814e9d81ca2e0a74dc3ef07f2184274cc33707ea0f5a3b1c7630ac93a5e24c881c9c8f391c2444e9582962122749c33101820062748c4a11039359e22a83311acd3a3e0a58e8d85ae39ca745c13b05f13a2607281189d0f10cc00c4d1f9a3e195a54ec5cd15393a1632182d70cfd3a0e73887a89d03189c31084809c9718dc72587708e8f1d1c22149d1892e12844e84e7f886a18b273ecc2919e11ade04886b69cf733bc5424e79893a1112649cc930cad39de0bb85749ceb1db43d5867e9ce72af432d4e718f1233e2737c2451c4132563ae8b1e95432a8464a4e6d8a9239ae31b8c308b7318c42dc41078296041a734c17d044a078a4f1c49b093a123c4f14e678936123c40c4e65892e) (ReplayFast.packedGroup 6 0x3cc2014c5b301ee00a24bfcf3f1e1d00a62ed80350b662694186854f0aea096415f8e3b044e341c2cd8d590052176c4d284c304de24ca493c2c913c516ce2ed89a50b65249611581a88b6716cc01a85db124e249401981931aa200624accb531e0212024abc22f0be524a61fd8380924f304401a85db0a9e15d4019806100e2153c27285db032619e40ed85f90b8524962ba89198aa61d36062874c922f0b0c16983048b67304401a859b0bb615442ba84e51a5e19e42fc860b179e00440308d2d012a10dc2d989d1093616dc4ed84e519f226043c384ed0e123a0c26883c901ca245c6a38b29127e25fc46cc2c319d916de12b8dae8b67005c008806100e206a4696807300de10dc0148919159e24a42728cf916921e1c27687091d0613441e480e50b6623644928e75058a33b22d9ccf90f0e1dbc2db88bb12ae25642a585cf0b6516de67c87870ede0bdc73c89270b6e22c2567c1e104ae130c31686510a0a2e145ce867b17661fcc40881c10f9924660088061012a324a48bc2d705a639e448c8acf122d2e165c28bc5036a2a425e7c3d515e524a649488da973b2a945e781b517391e963d282909e83130c2444c9384de130c7834bcb94ee2f1c1c78bca9823304402d8c931e63154c3a64d5189ca3542649c5db006a324a6a8c43901ea3544749cf0109a9354627284d101ea0062608c0350bb6154464949c181e2134201ac0c9006924ce5428bbd036a2dea1abc92d126212744994035806a0d741ab857304b231543ce810f1c760a1c15243578b360d5a4dcc0bf186d26ae3278f3b0c59256e169890c925326ac49489b912b635444e04b4993023cc2529ce9314a62d2459e4b2b98222caa4afc4a112bd264614b80bb817618b21abc991006a0d5c04b80609e7f194473f4b398b8e17bc0ed474d817e00621abcb390e9a26442ed80c906ad355612d825d00310d5e79e80351aaa01bc0398dc70c2219d434483569e77098479d4f3d806a313a729c077070111ce23984690c59236672988d89e5b10c4741474d8ad626442ed8af30b8e17e42f7874c945328a44ed474d83b6005c01a874c9d273a4c7964f3b84c6006279cc3f3083d26460cb89909e6f08b40d44d75902e127440d499193222ce60648b388347176c0d14991819226442ed81170346269408b803506ba005c10181e300ea01e401a835786ba0ccc1978c6d06ae141474143578986043c6ba835701b6122279ac4ed1d053cce07a84d4936f26dc2f189b49a832eb46fd82d31a813cc65d68dfb124a0b7473a4925924e178c4924e7592b2178c4ab498199f237ec3c282d305ae30a448c867d122d25fe4bf8980932300d44c885db0a9e2bcc2e181d31ce93a4e0db81b114bd39d659c80351d2526462ed89911e6239d23a6c74d0cf13cc62ed822903c6005c1ae85f900d9290652088129e5f194421a82630c5926462ec85f90bfa19e408b898b832e08224a5c62b0525250e4a589428937262c4c889ab093626e24c5c98b093e12744c74f0797b62ef41808b22984b0b4c6124e679cce3c1a796cb69169229ba795c0391e560d7248fc95105ba247a795c2570f393ca638087a89e1702cc05a862c9e0704dc2824e8389ca133a73ec24f1cef06846384e758bfa080a72cc0b9090d37b602c81189a9310e42684cc985a6351a649c1970ae930e67418dec96db0b5c64d4b2785ce2db2572c4e915192b5602c8243040929064038493101128e631b8ed0946f18dc3188ed1087e325241dc83b09262112248c491107928ae16b8d4694531f4c24f87ce944f20ec24f88209067127c4194a1d8fa6124c3ea4491904612444234a17890e2a7c2404a1581ee1352507c07100de0bea3d6c32f0705105620a841d00f507c606481f10f5a18dc186816104b213a407b82bb057e04641678e591cae13b464947ad84b207c450a8a0f11d2267416480f7057e06fc31b86570f0e1bd43d64a15947207c24dfc189135d07c612c830d0eda07c249ec16109d2215e25687428edb13dc664474789ee14e2205cd0d081519065e88ad503da2d8a0f8c76d061a3ac44df864102c213a407b82bb18ce0afc7598119059e0b9c00781bf009e396472b84d509da10840f8874710ad07c633788eb127a32240c787a70dea07c23b6c9bf1079190650b80f7057e28745ad864101ee0aec15f8227037e319c00782cf18d209c41438d4908421d1c33788eb1872267a3a3c30d09d203dc34481bf08861d1c3a485e30eda2a741e48e5709f229040af8543097e168450a4a1d861a13a403b84fb15ca395a320ca29143a190407b82bb057e0b3c0df8e750bc6289c186868909d231a44d588f30cf218142d08237031e12fc5a749bf9e1603dc18684e9164e31a478182ba93630c344d2c689134926be1528270934b13a433c490385460c723d1c4ed1c1119c62d086b8861b240c73b8849120639dc18688528b73125c420430d861a09642dc80f7086228da2dcc5b90ce226fc26d89031cee269450d80f70c6e39f2338c9bf1cee240c2dc89a50ce2173c3d149a59456125c50d46718b72240c73b80f705760b3c33889af134a125c3d1c9b111d919c631786710f4526964818e77135e0b2424b89b1134926be4d782c911e9240e12c89029e4f1a2c63e83209e3719343168e258aae3892763cee1003126fe21580f7146e26fa481c9031d8e)))) (q (q (ReplayFast.packedGroup 6 0xc0c0df8ea29f2b01641044e599cb2285a0bfc22b1946069c0bf82709f27063c6f84f9188d61ae26e1c22b1b853e3e1498297027e26446d880dc83df0b140f74f8d83a20afa67dc00f19f5019601880649f170b241814f899a0232847c3c25b04e12f261cc8bc8958f2b1c00c422387fe088a7c2c2dd0c7a35ae6718d6b19f12ace09e8ab299c706846714f838a22054a7c0c089041a1af27bfc033189d3df627384a71ef700e422a4f7985ba093c15547a78aaa1e9a6a4c0b11a9139162148e44947b17ac51e494b8c46252a7bbc22903c53dd61f883849ee714e4051853c9ee318cc26f875c9edf09bc1904f6d803e01027b5c01d00a13da605480d29ecf060c0ed4f658242335a63ac18318e93d8e22e84a29c470e7c7114f61803a0102777c3ef1ddd3d7e00a800d0bae0d7a156c24f055935b609e80fc8e4b1c9435a43c1813e0f02112c08f1ad905f60be8225034d3cc605b8f309ebb0fd419b83869eb700dc6b14afb87222bea6d4c5d71b5119ce33982029eb3177410140df815e037a116c22d0359038609f80e09d4313e475084ce9eaf0f6c204474b892e1d2a7aac4e7082e1a247264d698846124c6b44f538c4e134426a833f1e013a961658ea49ea318ac31284849e9f1f5c24e87d2943b28743ef4f479d3617b42e04f3f87aa133a79ac5e11cdd3cae21a84869e1b0b1c3ae4ecf853a1012755c2450d160c7a73fc5dd15a539e677c80b7003138ae04884089c170fa46dd4db587c60cac1b741c9873607220efc1df03b606142e04dab8a1e048c7314da98a9e170a6cac4e31c5509d65bd827517b5362e2aa8ab89a87093c6da4d418b7e0f5a696cb4d0619338e1278278829f021c0a78ce3008133be26f8d5a99b7297c2bc8a7e9927108c6c54c6f849e0b4413c4c3384be2ac2608c4490c592ae62ec8ab8820f0b2c0834bfb87ba350a3d3c5d50f4d28562728a148b6b17342da4bf98d1a36a25f9c5cd1b551e860a187a08107020c70548fd89c223f207ac4e501e92f3e2718364978b02bc72e4bbd802e336a5d6c399004201023cfcd4307261b243b9800900021e7a5d5c02d19192e963188ece848718c43ae423d848608f403d4b85807231b4066435d80720d725b1c1890ad12af655e86588447088c67a4b618296137428c4b578b8630cc2cc4b4981ae2d1e243892909092c2606b8296958f3cec79f4abf89da14f23f0c2d30fc12aee4e184db138d250e1f7841e86af0d5c4a141a396ae2d845b14029834600a42ed81970412182c6ec4a2b96e206cc53d49198aa62462514c01901e63be250cc433068127460d0899a92bf19447864909840e082411f81e283d7095c60241a38192068c2ed81eb134a276a0f5c5db134a068c2728b850052126c67c87870f221c2438d81eb061a24240a289171a0d2426186811901ca28a45168a2712be070458441eb99f21e14614849b13a2153c21885b706ae28ac72d85e109da2aec57581ea920f17bc7a3861083df07040f748fd89ee2e0a479c1bf01ca0aba0d1c1a311b7176c4d241a38192068a3d3c5eb0b8519062e7899c8347166c0d145f98c9a39fa0d1c029034617e447587a7061a13942ed88db1cf2130c33c860b04de190246dc30d0bb615d42a988da8f4f176c0148b8509ca068c2fc83430f4e0c342b9856b1232236e0f086790c16130c0f347a7861a232447988fd11b6242448382d309b618fc2f1867f0f4e1d142224a0b826a34b40b645f989ca03142ed86790a9e282c1ae83310bf22bca505c5750bf22aea4dbc9fb09b6282a48cc5db178907ae2a781eb182119065d58bbd03d22b1a0d1c5db09ca2d1c0d18573157e0c3473c8d95098609bc6d68bf317562fec5428d2f0b6233bc4e641a3968e166c55f830d170a068c31582571e6a2d220d1c5db170a166c2728b471b2a2afc0d18029018a130c13882a50c8215d42a889188c8319743c38745061a0d0c79586230ca23a0c2768bad1a8226dc50c8c6f1352269c2f18640968f00a42728b471a5e130c2b980ff04de36b45fc4b4783d615440628918957f153c2ed84e50cf217e457981eb157702fc5e78c3683d7176c2ba803903d52ace0a182ba83d7176c6498eaa83cf079c5d28abf03d62d3a0f3cab303ce07b455d4ab3956607a45a34c1f85ae0b4c4574c0b9816307a7a5c2d305592d8633d8b6098df233c46588d11e9631ba7a6cf3b1b5d3d2e46784db11a530861f985049817308433d8c0a9e93136c28e4c1b89b6264a60ccc190cf6306a07ac0f51a9136be2188dae849701e41254f47843a088c2e141a389ca068a7a2c21d03b53d0e01780489e2301bc7884f3182720372787c287057528ae5158356996701d465949198bb624647554c4d9a5a31325fccbe3150a2fe43778ac6849701cc1254e61804a398273cc17703c1257e4af89789ceb176c2a785fd0b85341e4af8963093e25e24afc49d12bd324e198857498232bcc2ed854f16722f1600780171d552ece1228208973b1ff424e87f8805300a45c2c5db165313945694acf9b8e38824f1c68b048a080c18f8981844e078a49fc5db15a500a606480288b670a5c149813f01b900d63058f068053176c01a80c51302176c01a85b3134a0c342a785750052274412c80c500c201bc4bf810f16b50d5e49f84a106ad25fe4bf85b6805303142ed8035005226060cb85750aa2) (q (ReplayFast.packedGroup 6 0x3fce05c8ff29f5b3eb426a4ff985ba33c27dac2dd1911305e08e8c169b3f18fc6cf4df3811e37ca7cfc11f01a92bee0478afa9d97136c76541ef8b9e07ba7bec6391e9d3a862708ea09c570f847154f478baa3d1a6a8c0131aa107c62b081f087c70f8c6f44f6b8d1a3e7a7b4c68b205d3d861ee8ff89eb301fc7b04f4b848a3d62705c4591c152ece2ee8bb29593138c5644a3d8baa28f2770c4291ef9394604c8a4a946f173451b49e38bba278a4c8c26313212ce62ea8b389c7b17744844d51801a3542483c2c31e9520ce2ea8906892320cc2484de584c23b826e7c3991b9d171e2e085c707fa3942646c6b908ce3162623c0371919305e0408fb4982b04947b44c1383d23daa54dc13b188d08a611485bf15512a663118e3c952b2a6460b839507220e3454a4a999536304c1cd83971531304e609839d15252a6e54d8c1497d337945f4505d8c4218a481550418d0e410282dc22b035932fe1978cbe828312ac0a086ce9a5b139469650598e0209e2671c64519c513ae2758e44992718ec24e84db1925415e0d2818695b3186c13c46338c662b625d7c68d09d22ebc5774c8189d2320264ac62f19293e7e2748f9e943f287c5c44c1d9a06245a54dca9b183941562159053806e339280dc68b2035367e2a58d9e9ecb048c7b249c18a062702828c6310c662752827c4bd082e12fa784c5a7005120ce784849910653c2640b84931031399e7338f0910693ece01c8fb29dab10ac25384f711fa1b4c7be80b106623bbc241853b1b2e1504723825f1daa2d4a50fc539143e14f2289c54d0a25413624380af142d412e0ec8186a0930a5414b822b192d411e0be8aab057e08ac09d82faa08b0a7c202504386be19843ce50418546386613886250ccd0506214845500720d7c00a8335065e1204243814101b638646d8497f84ae25fa643cc8704f140162eb9004a07f093c3c04f198ece3c62258c687054612c2204c3dd08111c9601283490e4a014a6c6c5450c2636342e14c7b85a633c23cac1ff0f29240e117814309ca046448183ff18f6141426580f705fa40fc2c185b6a07f0ffc6c2895698f71394481868d18f5240e117814309ca046407b82f88f3f0f743cf45ff823e05422c9c5ff0b25162e3438902845b162c116487390e62174161885a90e70b24162887291930b3416388c8a07b019c1bf503b801e004c0665039818a02fc7125037807229627d1c3e90a1e11641b78fa3094540d601881189d0f02d47434fa599c63e9478c50339ac2255c15c503184ae3b1e0f58ec6a05f17746f3502d959a065c8094e9f80623a7a815c067070540a63448b54a04f12746ad4ca9804a02040808ca901d136962ee8da4a04b004c006819a805b00b40245023858e356a810c5d903aa081a2f7c5eb1b15083e2f7820ea03f00dc7674b0784ae09c4583819501ae00627cec2571d9e0a7418d900905253c967ce8838891f3994427883d091e211a732ce651e4a20d2732c49d1cc93ad64128829093a20c23b8ceb50a961dc280ec0750351406e122831aa0332a94553867b15212a6e60b83991535405e0988166a02b097c4ec50138bbe15d20e0c1c1049e0b7416282aaa0230b5c49349d995d6285455989d8a01f0b245d242c18522392416086511e6140361ef812f0e6133de1178cf6a00f023480347e18fc20b5c16e87f285c700ac17146e3811e1b8a69fc32f1a7d268624b849d1341402e197837e9bb71624674421d843a376a804cd570b363d6a64bcc970351401e1098cd09be70f7408f839108ba37ca802c54f0ae93f9e1978fe69a47048c69150038b7e3dda690c1231a4135be1d48d6ea003021c0204fff880e1cec3998e1e9ffb096417e4ffb8e82397a7fcc38b15a13fde0c181e29feb16440d4438787fa0e1a7f9c13f01c535960508d64879b0f6c19383cc9fe308bc1fe807a9fdf02e405d4fed85fe283a7f5c12104221cc2604c79d18111dde0a080dc843308643bb404d874a01327f4c3a5008d07ee0fd8f3c9a9b35342454d7f8b0e35fa7f3c3a318e5305e7f38a970726305a7f3c38b071e2a8a4edc9db145b35d45168fe5894220d23dec7bd0f7e12743e34fe384e23f8601b80cc9fbf3f7c49182dd12a93f7e16b82d312293f7623784670c59307e60f88b105ba22ea7a7c5470afd1f7e7a787de9fb73cec58349c189ca27027ecc5990b552bee1ee8afa9faf00441c04d1b80fe346a7eac4090e761ccc1e6478b81161e2a7e9cd0d081137ce3958df31fa300241b74fcf857e04ec15c47e18fc21f8a2dec6290b7a361a05ec0bd01f93f3626d88249f9706a414d4fc9813e012a4adc2d712b53f1e16582c310e93f1608281f29f870b24165885e9f83137c4fb4fbf8852144a7dec4230926110a641c65b1906309a5c9c68917253eee25987429f730d4c7224fb789c219e27dac10102a13ece22883609f6310c426b4faf8bba2d027d6cd6d099d3b6e76d8bf29df33be40e889ea9df3006407d8ef89c2f075470b8fab840e025c02f4fa998aa00dc7cb4fa7859a13743ae4747895a1d1a7d2c69d0ed53e8e393874e9f4303dc7594d359a6a36d27cfc1610a79109e0ea8bd68017109c005471f8e4e1c7a5d6c08b17592af631e8abc9f3b12744254f9b8c9e0a6a7ccc5d90aaa170a7cbc1d503b2066a78cc6451e3131de15b84cb18ed3a8e16182d1184e) (ReplayFast.packedGroup 6 0x16bc37987f5058e27bc7b482ad217a42fc3ba46f38e0e08543f28007079e1234273842b0186392c7d645af8e0e1ee21e7c65d0f0a0f3c4ae82c70559086621484e70431134e1a18461894e41aa1e7c65d0f0a21d47b4885f055908662538a1e800f085438380071aea38e43fa821909be270a10cc62f163e0d5c786417389c22a32003c7e50c7a0854383865d0f0e1e143848c290dfa223c3fa82dd049e2f0c1638c9b1aee09e42768ced1ef2033c07284d30b5e001c68384dd13a5001e0b981bf033a033c1f684ed0c7a18bc81189610b9a071c10c86f30aee151c39b903f079e11840038b531e8227122d7c709058e3de40df8ced01ca17844ea89e51ee23fe42d789dd13da10c43d3907720ea122a269c65d0f0e1c241638f79037e33b4072824f0f0a1bf431e82dd04f206745e184ed185218bc38584e11706134c26886b90842188c313903f185e151c2a489f10baa3632385c2c713aa3dc41abc4e10b962a3213dc2cd17490856383891b1f8e08543f2835704f6200c38590ad20dd1c2e448906f0a1e37ea13dcfc70cba1e4c13d43578fca3f1c48d83571006139c344848d20de051478a853c86af3f1c32e8785055a1fd210ac707042a0d5c4ed8fc712ba270c24989c512ca33b4738870a86af0854383892d09260d5a13dcfc7129a21d47478962842b1c1c495863d1f8e246c32e8cd719361e1c3c2879107da1c243a286fd0e361fd41278ced1ef209ec13c80a9042a200c7468d150f72205c69481031f7922f6274816119b22bbc5ae8bb1028604ec5fc8119206a313a383c0c9117a276c38388bd12ba2074272865d0f0e1a2c5a68abb11ba25861628ba4917b1c1c495881d0c7a13a43458b55139a363c70e88dc8f270ab43c2470781921f9431e891b0e0e258445e87930936263c5e186570e9613b43c3898d0e1213946a18b828f2703fc4ed8792917b0b0c24d898f17861d2c27688bd1319258638387e5103a25844b34793849e196c5e18b6d183a35dc3c3879107da1c2438d8f79120e3454106879292cf13a43448b551006205c4b38a37144d259e344824f0cb62f0c60e878709da05143848e090a7a241c827896581ca23f24b0c4e90d122d3485a470792361f944b2870712d2258c66b874b09da258445ec4e5090710c45c18f2d09861b54244848306f62d4a383c4e90d1218f45aa8967169a363c45e42ad85ba30a43838c8909da0ab40728d948f2702343c9492f8d1a33ca1abc48d06ae24bc27088fd09ee1b4c82f8541066e12224adc161175e3daa48dc95b1236256c16e894c83c3060c0f050c780ce3162388c4dd19fd16d63af87110b693a462148f1a93df27bc74889e4a17f223c26e89c69f8f3f1c85f894ca18b01cc03b81649ca7394c65750b5a16a253416488bc9fdf3fbc14d4e7d8c4e18ac73e50c382c6150a860c4e91c3a40a40f84fc39e620a52465c1ff157122067e18881059a232a85fc2c3058e220285ec5d111b942ee0c48df09a0f137c26d889081c30a1407049699a0e25a25abc55516ad42e631e8cfea16f045419050b5858a0b0c46550b384ca076415c50b181ee2bac0628bf49e7f0cf479f8018a15f07fc3164f5389c607fc7a950ad8296206a855c0c51caa2bac0e8833ca15302bc06e4fef9fde0372549ca610af22a4a853c38f1715429619283488c67108c3194cd98d1a3362851c423207d42861678f12a13f18045c1509d871e2cca84dc11516b942662709028a12f1a242708b4ca12b1c6c49350938d122c2a848c1b114d1423e1a18bce95db12f4591427584ea2bb2789c2591e253e5e7cb8aaa9c9b139c726508d836e29a27ddc4e71f7536de0ae8dec97eb18ac19e81d9057d1b460ea8aff057a18a412f81430da22ae209cc541016e2fd409c8db69ecf18b415b8f66a11713746ad4867858a0b1c433485f858a0b1c42f5089844e3fda434c8af059a21a26b5c2d11ad52eee2d88bbaa10f10c435c4d238a22348a400c11f1001421632884871bde420e315895e9a1b0f6c2038d0d00a9333e1618cfe958f0c94667495f92be2b1a667c3eb199d10e6316833d887210dc00c41eb867a07aa7b9c3e108192bc627086850862192427b8f7309092b6e2a181370a71107620e8610838f05cc10a81c695af2b5c08e812515b52b5e5788ad6a10317642ae81d30b8541fe0ea8d70a0fb138429f4cff8c5e33fa6a0c3f91a81290e7b08a430b2d41ee22d8c149a470f6c0478d231a4d41e609d82b3017941d683a838116a6171433b877ca0db41b462450778c46188426886770b8527ee4fd84df113d41d62ad83d50b911fae3f487f109261faa839c3e10d6d32ce1e984d309aa2c0431385c881a304fc09980d1196541c61068cd09a8b2cac4114a1187c635146da48eb942217444754e7da07a1662643cc870609018e16880631cf93b2e169906e8d371a6c765506f860a340e6818cf8a0db24a46f74f738a7a04cc7b94fdb9fb61b7265dcf3b19752b8e01d857315c53f6e3638c149977194465d8fdaa0d710a45c44f739ee6059429e4abf828a2afa834c96f09ba21da833c08100a941960a58916a0c718a4824505f8862417a140c281090d26a642485cd1099269e4d385e31351307660e865ca0bf417c267506189da3a7210dc0e519d9085e10d821716c9417e2188b830a82120a817c2d319ad3fde312862b1fed))) (q (q (ReplayFast.packedGroup 6 0x1edc87187cd0b9e422a1e8c1990ee90ca60cb8dd718aa09c4738832886e7002c32a80290b4e002a194d03b13ca2bf2005c00b1055091e0da8bb4804f3c8c12c8a348017201400580270caa0a9431e87610312315443980350cb61e4438d87850dfa18f41688c6f03620c0a01ac18f117d009e005863d0caa0a9432b8787083237c40c4827118aa096c71e803100be177403882471fee080a005c6550c7a20143b08189135e3c8c01a824d01920dcc22b863d1db6196c3c3862f0a921e0419487850b9a002c21e88cf2171002e31e8edb0ec2009c2a4800b031e23021b9c63d0cb61e1c3c287090b9a22ec85c843d0fa638143fc40358caa18f44028761031226bc12d86291e460a9476d83430192196c3c8871b0f0e1dbc38485dd1d46387471e90d31f86044c08b85af0cf20bd401a84bd06e628641e483d1153a27040df8ac50405070e6bb80cc815b2334162894e8017196c3c387090c7a18bc46c8c83038640fc056800aa117422c4054e598c4a39641b98d54a1471f6470287fea113137c3dd507385960b2442c502d8b9e3e9a813c14b1051402606180cb20593dce1c1833908a9072603f81c89b4715346d149678c42259a003c655000d1076344841c95e302447b944af895e2bc26b5c6391ad5304e03f8c129fe7091480449b9811e26e23cfc0870f3d32063468c809aa300546a842b1856242227f5c28b1fe531de15a8c769f4b19147d241418c9205023b8c5e30ee13f8e26d90268b7b08bc2de4f8384ae3f8a74ac21320e5072601281c89c2f02347f546e382461b8a6c4c5d91c2d215641c88549373048c7c1495393723f0a4a8c7c11d2a2032489c03915f923461638858919f0b2416187ca9187201c24f8802916322c446782c512a122c616482c3118121ae43582cd116122ee48986570f0e22bc439866f0a92032446188bb058a25446c48952917718bc3e988d1214622ea461c8731226032432b87870cde0b2416187d3118636262118d88a1cb2484871c883059a2332490c2c9059621823fdc7f909261fea489c63b0c7a24841618912a1c343844a782c7110539f63118e7c908b126442250e185960b0c43b50df8bba2e4a1bdc64d0c520dec6aa4cf395de0f5c03b8b6719e543763ce836380720d8a86dc49910823b4442250d981963c5a86bcd4d1d321b4a60fcfdf0ba2307a86ad0c30eb1434e1a2896aa1a31264404443d8c5e1524768843d0c3d433e12c80c31d210dee1bd8598a19b10c478d50cb891a150c24750c989ba20a2773cee71411430e1a6895ca17b290422a504f86ee19348274a41885a257247cc2c9148122a645482cd11f123b6476887b059a2312476c2c5058e218a450c8ed059a2282424c84910f60b2c4aa50b58fb20b143ff4eaf9d5e18b2445c7c1059a1f62424c2c3058e222a2dcc5b9109103c603780f0a0d71b5483541098cae347c3c382310dae04241044fc19f82226a7e7c89d09be27e24a2c63b0c7a25127a0c7ed05ae203217dcaab1f9e0bea6bac7e117b5359e5598b5a9293359c6ba492d9e8227d246ac92d1409231e42188d5111521f643e8865058e231a43ec2cd058a21f246bc8d710ca0b2444648d785960b3446b4941929212744a0426781f6099a83bc01520eb0044066506b9d32122282fc13b16cd413e214904c838307043f15035926e136c49a4ee5938210c407a8ee49fc3034418e814309153f1e00a8433142d39663158e589f8709c40628d549f5b050c09f84889217324c4a948af92160b2416188ae9217242c16288b09ee321b426e89369ed7264c26f88828a1319bc2844f4189be2262443cc93110d070640887cd03821fca796c271204a3f82478c8f111da173c5114f15926a137c4364ef38296345a770c4f70431392e72582029d3b02541024e8f86b20d4400c4e8d91ba173c4e64e7186a2096c4ae48d5859a235271cc2371e3d359e16182c911892ea624f8836969302bc3bb49ad9e160332425c4351095268e6b38a068a7b0c745d4853c9317177c4c549798aa238e23a4c1ef0dee1d224bbc977092e25e24d0c9a1135a124c4d1484b8ca22d223e1c7c30296212a725cea7040938e62a9895c9b4715448364d7798f23c2a4a6c94d1081210e16482cb10c520e641c8493108535d646a82c512a9359e26d89f69a87173450949699092127441b487390e625a416382cd1175341e00b8011033533ce6ca83f715dd32965e2829081e3055c27280f11b45270621889c0983b055c18e4bc383be17125dec257053a3b3c7ad8292975f0a7480d4aef8856138c51bcfad01621352513cf5b143f42a414b49f180de3bca4f7c42b0c59106e21789aa8827104c20d807a93db003c0ca89e5806238f2177c2ef13c903e612f80f905e20aea4f2c2f100f527760088bbc93ab3cc471d49d39ef6359a4aec0cb12b92716282898f827a13524c6c25f1f860aea4b4c2cb10e5259e313859509152596770835f20d51d0e274815f0e85258e20890c300f52576061801889f713842a1853d09f610424a6c493106d24b626d89f492570844806491b867a40c2448c0af052d21d64c885b290bf0b2c7b8479388663c6a3bac0b101991c2e1678d8c8e0f2c9c4f540f384b2031457f80f311951bce07b82591e2642ac0a18b5a8b5f001c41143cf826a32940b342159d3a33b2003c7070c5e08543f28007079e) (ReplayFast.packedGroup 6 0x14bc0ad852704ea09c2185c10d01be40ec767868b06160a8c25f84910be6096440f87e503bb090418481dd0571207e6808c43063d1f963f28de314ba06d45a747e596de42345a147b3807226b22f9c30b0546207c06f8ecf0be6176c2cd87e50ad600e43d947e5897e15d482e8a950fc9207e2f9830b0546037c76785ab0b5e207c4ab868b063e0a8c25f80df1d9e2a542c68a3504d640f240fc35b103d255e01c907706c1207e18582a30612037c81d8ecf1a0217f42d785f30b5612fc54a858d092229a4135903d07f640643a4cb5f03660e645ac45f386160a8c25f849101be40ec767868b0806183418f8c4316be29e48488a5c8be300e41b0430b81be3b3c3458321063a09c462a89130c0a17f47c486250c522bf459b867900220c2c82085ab0b320fe651a837e8617138425d410d81be40ec3458f4b0bba2ecc1fc80950b620c2c5a68bc91cde3ddc0868e3a8b633d2c80d82b104e10fe606f8bb31e9640ec4f18eab1cfe096415a8d0b006239bc06680b51afe371c4ab8b0107f2135a06fc02d0e9216c465580df0cee176c83b835b14ea161e1bf8a6b18bd037e65580df0b0e1d247108ad309c2317c5f985f28b0f32ac06f8e21179a09a414e85b10b0e207c3a4859b0b1217c45548dc10b5e36fe1ad8a9499571d243018bc8979b16c42c3881f0d16037c18d8491006e40ec0cd859b193e24ca5dfc6030fe1207e34582a3103d161e3a48197032a17745df85ab179239bc2c3858313592f2629480a318be107a5dfc5dd032a065c2d880df0e921a2c151859f063604d4066801507060d843f88a75952a20523f8c52914e916c63a484bf09760a8c2d2852f02b6149c73f8f2d04eb18ac38684d081bf1d24345824506260c3c3028ff301be0a443fa881f092209d456984d90b611ece32989ac8b631fc43f787b30b621f2240fc5a50cce189479647f5897e12ec2978b408fcb207c41187f51f0a1f9240bcbc9179916c616685b08e931a2c137803704da3dbc5ae80cd1e5a00541e88231031218345df85a50b3612fc1c18a951616208440c88170f9e208c3fa84d90e912e363038e0c94d32e345344be19eea2f846b74b9b806e314c3168c470aa2066a3a4c7491f792e365c683991735286e50d8b20977f15cc6df4bbb810232aa5d0ca35070910fe5d081b5087d2e865d08bbb177d37f62ee82451b4e392a5c3cbb9176e0e3c5374a63970e298a6dfcdbf06c1328e346907c99433284651831a98cf096463380390ee9375e1358eae99df408c16687ca99bf163481e4bf380e201d40b342c7858e1f2a06fc0df04ae27820fac1f51df9287e12b864f05260bb412b864f143d2fa62c68be380ce00625f0c58d00cd2e4629a832094b7295c52d838b14a9298e5338a610716298a5c3cb9107320e4c5c34b91a14e2e425cbc38515292dae0438154960b0f3c18d4a6b87f62c12423cbe914d62f845414495909e12544234abf957e2a0c1c88a7e957f0e546fe4a279d9e095c1768a269503155c2ac895c924324845f14a6b96d60e2c53e4a3580f2337a50dc39916352786138803702dd275e2ca8296937f27844eb8b9713d12486542838f17d5236e6eb81971225230e5668f3b1b61126624c884090d7286c26f88a690bf10ac0e0833109a9202e839886a8ff727e426d8a088b63173c389459d91fa1b4c27b906a89a72b147ca807a887f2a0454385b114d50ca60458040849b183474f8208838310ac7498d94801720bc3f3863d049a0ca400581c112421f442e78cff004f4224412400b8652093400581c109a6236c005824d0652070426980270c7a19643c38709083216743e882c90b9e42e421f8bf30eda428a2cec3291049134e31e86590f0e1c2432a87df061a38145ce40278652002c12681c10caa287431e86590f0e1c2470280270ff50706194800b118609343e685cf19f21e1c3c287090ede30a40e0825917be203c2ce8e3f10190ca6126800b091a134c064880512420ca421487b7217213647dc84551daa142441447b78b9e1f42194cd77091a0ca2269c00b0c7a12344df882a86530d4c5e7424d8caa28d412682a5065109361268a35100a1eec677863d0cb21e1c42f882486e7201c24e880a849b19541b987b709ce28d431e800b091a134c32c87870f0a1e4420c8c290e360934230834317e61f0472d8ea50d122afa126c63d0016093471c8e97108138e624689be849b093441544d38f6e18f440684d300164344401824d8a9217343db863d0caa09323dbc65506e628d400587b70c7a33bc3dd82cb219233fa4dfd08f1da11ede24687b710162034250849709ba200c40485cd0c7a196467f87870f0a43843b78c29209e09645ef880e86e7065c8048e71135d09361b98c31049a26fa6bbc82709322052677c5cd105528d670e86550016032475a488d8caa3c8a269c4d31da10dce32c87870c5e1524768878106860dca005c00b105d196e0df8f788017002c3f3443d8a9a3efa1b9c4210eb1002e21e8655054a002c1b983290cb618f432b82cb0f221c6c71c87d08cb70dcc21e8655054a002c194863d0cae1e4438d90110f6110f632a82a500160dcc194863d0cae1e343b4888d087a196c3e688070b9e33ba21ec655054a002c1b98329087a27962ed8b92911b22ec2cd888c917706846cf465b90e60f4681d825918aa0f44633443d8c7a)) (q (ReplayFast.packedGroup 6 0x41321b0c01506c1069e34582a3034e130c06580c301be10a41358686834f0a8c14e881f13b640ec0d387e49043176c2ba481f8196030c06f842904d60a8c343cf1b0b6316ac58584530aa50d967678c5505f9037e6d680de84eb42cc18640df84ea037c1b285a507f303241ad436581be032406f802906b609d613a868b06ca037c1fc82a3019212ec6fc8cd887f3037c06484be84eb1a2c1b28b5501be207c4ad8679169a1814186831b04ea0fe42cf8c8f17410fe613a868b103e0d9406f895b0cf2181418d8b550d0e2d34186893f018a16c468383f884eb1a2c40f836501be03244ad86790c0a34bc5a6893f0d0e2d54410859f191e390413a482181be256c54a830d14c216ba40fc26f0d0f1a2c1b28b5501be03247679041092200a433c8b4d1a5e1814640830d0b5e163e54a85ab0b221f922c3c5a500510d9627280df9b5a037a0d3c81f17e6069a06fc58704de037a0c3cd6f0b31037e34585870546037c343818706ca12542738b0b01be161c1518495089a09ac06584e7018616ac40e8e251c3618b431a882306861f3c6698d9886cb061c06f80c306ca0d641a88a4100310d960c3868701be030c2c382a3053a16ac2d789e504b22b4c065844d08a218145138e26830f037c0c38341891a2f3a0c3c5870546037c2a985ab01861a1c14e85af0196389412c868b13ca2d545698d2f0c0a0d942608449182218d42c7858d030e0d0432b882286831e1c3b78820830f09640c382bf1b82257465184cd0681208626081bf143e0704682831f0a4e272456483c91041287e1a083c91392208654e88208aa7154c50f468781be030c2c382a30d0e28f4065826b089a1a2c24a84e716aa2c2c2d583431c4e18d486d8830947b1a1c06f84510d0e037c51e8a418d1633ec2298b0a947b1a1c06f80c31d1e037c2c38a410d0e030c15185ab13ca3dec56980190c0a09ac3ce8a278b1e1f924f2c4e301bd278e2f58b568d0f278c06f8587144e113c1518d2f04b6154c2d5855913ca3044302858f0b1a1a1a2a9c5db0aa615d2513cbcf01bd278e2c382a301be278c2c382a301be287c2d58a410186032c1358e25172616ac302860317d218b42c7868794c61a1c59f81b507262f2a343ca5b03621a1a50fc5db0aea15444ae49e58b0e0a8c06f84c1089e2a322c3cdad0b0d250e75982e51e620a422f9cabf0be5248635c8ce915e516c66b18a1e8b0f037c2c3868b0baa379a116c17d045a36a22c3c5871d9e037c13889211ce21144820894309ce2a3412d895d065e18a4312862b0d1a16c42fac5f51fb1248606f89430b0e09c43158b8918aa1a3449083210c02149c6ca492181be250c2738a668b633e246e1831a86170c2c52f45878b62037c2c389211bb9161e4a1868d144e328406f84e713ca2e243118627085a199c5c9868d161617d42d58d2f0b32161c2a149e5928616c406f826d0186062424684b5089228f44f28b9b0c6a208c32b8787083227246f8882094cf18145464a3d8d1a28f422484b509ce2c2c5cd85ab0b1a211a513c5b1144e15cc6ee4a2781be250c273868d1616250c2d8868d01be299c5c48623144e3e72533c0df128612d42d88a619eb6287e50f85aa947b1a345c68b909287037c4a18ecf18aa28f42298ad30d1618145828320947b250c62a8ecf04e228f482086290c56037c22a86770aea16bc3f884951cf528f606f868b1d9e3154260844f172a1814582810c9287037c34589430bb6379a4a1c5b11a0e250c1afc03b06bd250e4a180df13c713045e747f18d16180c3068f110fe20c824a1c5b101be250c2d289d59a0e032c1af8bce928716c42d280df0cbe415224ac4951a8924860c9891386a22572343ca7317960e2c53845b18b62037c86f86870feb09142ee8b5d203604d40b380a3159d1a1e0ca819101be09142ee8b5d203610bc5c981350bba2fcc62f816714ca028c1028e21056235fa24acb2b0929131e700892088730d6c73d43138626299c1cd8b8a86270e741cb8a6081bf36b406f84391d9e131c18987f50546244c34347f59d9e1a2c2ea827118aa0c6c3148a3c8627131c21c903b01be175412283130bfa1fd462a90411e8a29aa489c5eb0ca616ac3d9c54f0f664012263c0df087240ec489868b098e0a8c25f84911d9e207c3f244c781be10e481d891305461a2c5aa82450bfa0c245358f451c7602c40668039200a131a489c68b0baa2d74190827118aa17f47a289d48873037c4f18913053a0a8c13483130d0e17ac2d58653032606642b684388d0f175471080a30a521a1c4a18af30b5528f609a87f110660bf2489c9e30d16037c2ea903b12260c6c09a87f11c4217ac79b820f02c612ec13a4913848a244a4f1c0df04de278a263c5ab098e28f2535c7a71b5216aa4f1c68b16ba244c19049d58c52170a489d03b006e066c06685a50b3615b473a80b11e16339c75986528d0f17542f58a3d128638822f9cbeb1bfe2a12185cb7507262de2070c0e113a909d6733893283bb07fc2e1410d85461a1c19040df9b5a037c81d810d061609d412c8c551b8207741518b4b097e12443f242758616037c81d8ecf04ea410424885f306261f940d581a70b22166c03a85af177e36fa2f9c0df04ea4104248903b1d9e1a2c2f9831b188624ca2f9c91320823b3c302860d166e39ec2d7427581be0c2c25f84bb0546) (ReplayFast.packedGroup 6 0x55e068858703be05cc34580d1064208f410c81730d160c6c19080d102ba037c11e8a3519ee107c71085d50cee172c064835b0b3e35740ab82fd0456369c6cb8145059e0314085830f04e2341c1c0884702fd0c3e246862b0c523554187846b17050c3e1ad8649108e122c50c87cf20a22aec27683c9061e1a046258643058a2432187c3651262279c32181a10ee108f6186811516a908660ef85af02e603443458321019204544ed84c31a5e10e20bfc3d702fe27320efc0d10d1618146ec410d868a27ca068c0d10d1a05cc06f81df1d9e407c10c8321047a194412b8197061e3e0c4f084351a9a0434824430fa1b2118211ec0d10d1a05cc10c831b01be077c3288257203e3b3c11e829702ea0c3c492854d1f7e26b2187c1df1d9e037c328817304ae034411e8f5b052d08f606f8ecf0ca2095c80f89e1085211846d88c530ade066a10cc0df03be194412b8ecf01a21a340b983f7061e056c10c8f9d08c2065c86c42198ca2095c80f8ecf135a278414b8d570a9a259c13484fd0479077e068868d02e6037c6c8821906360c840b1815b1b2e105420085dd1bfa14a40ef8a34882b2c2c2ed85310a5e148c3088ff10911100606881730802037c6ee846104da3cb2200c0d10d1a05cc10c831b0802037a10cc0d10d1a05cc06f824507ee056c63e84fd04322c3c6cb8d911e5a18ac3128d4d06fa16aa1fbc0d10d1a2c3c12280d101be05cc1fb868d063a3cb483c88fc8803315482f88fc87ef1a3425384e70a790f462538461065e25921b2c84713d109a612b8f2c8483219c464887e82ff10fc6cd413b84da019a086c257135a27844eb40d182e6037c34580d10c921b3c2cf810d04ae3e0c4f0843520910436068817301be19242d2859f0d161b3c08682451e5a18ac12e825902fe41d409d417f946a317c2c5413b848209143458c7d07021672086c17301a2167c06f8649021a2fcc345831b026a317c53285a50fe21b3c09d868b063609c479680370fea17747378205135a29b42de413b82e61a2c18d81351ff903460b980df02fe09140688ecf203e095c328813b098627847968da3135904ee3288257085236c46298cea81a305fc124868b02e6034403b8d9301a201dc134817f049209140b98bb102760fd412c8f2d082a0f4209dc17302fe037c0688077176209a412c85010986278424440d182fe05cc1228241049201ec06882690d16037c1b2813b063a130c81d813119ea3d4471d8f2d1e8a30ec2d884d682770d940bf82410492091403d80df164e050c09d8fb108620cdc2d88c5d18e90d960bf826902e6037c1b282450482092403d80d10d160c742618cf509110d9606f8241049201ec2618fac84d3160c0bf80df04821a2c0b9858f00ee317c18e8bb106ca00dc65790cf04d20fd41fd8ac884d309a428084010912113c2c9426987ee09a424445b19d321e9c5a9459d81a23f8467a848a8b1f05fc0b98241049201ec345858f063a04c467a8d948b1f05fc12082490b1e01ea134c44f04d1163e09d81431b29160e0bf82490c1e037c7888caf0b06113c2614313862629a22c1cd311e7212220bfc68b01be05fc26184290b063b3c80f82570ca236c462980c3089e2a0456681ff0abe2d34683458382e61a2c18d8583079e0c822c1c1730d16037c0bf84c318aa00dc22790cf04d32c2c2d5417f8d1605cc18d832117e6037c0bf8ecf203e095c32882e50c0209a40b780d7051a3d4c7c742698ca20a5c0ba8dcb210905fe345817306360c8409a8bf305fa1a2c0b9831b0642317c5738c5504d205fc2b98933102a0fe61fc8313036a2a0c1cb8a7c84d305cc345832118be2b9c13443f987f2160c1cd839d178d160e53b839714e10fe640b8a7884d3315412c81df0bba275479641df98aa00dc06f8e210b56160c32690cf135905ce0b982a3005205cc1fc826902e6037c0ef843d89d2183c21e8bf883bf09bc13580df02e6032415184c304d20c2414e82450482077a29fc30d057604445aa41df818a02fc2d5860d0c0a17f481c8f1b063e09d42d78a95210e16440ef8dd484d305cc13482a3005109a60b983f902e609a415180df0192130c346858f02c213a427b853e8b1f0a8c0b98269019209f42614269854616c42d5859d01be05cc0648c8113b60a742fc85891cde0c342d7858f04d2409401b90cc8bf30a8c34585ab0b3a05cc640829d152a34b42d745b182e613fe2728d2e887b13fc27e8c7c82e709bc0b9431591322274430889f1c7e21b20b9c17301be0a8c18a85f904d610f42d88b0f098516c62fc80df054605cc18a826b087a2e1414e859b0c0a1a1c2ba443d887a16c22fcc1730546181456985ab01be0a742fc844f09c2130a3c9c5851fb917e613584310c9a3184826451f8186032c74844158a9e175c2e3431f8bf21e4c00c41a796a63734579417384de10540d3817301be176c253868d170a15d431386210aa237d45858e210a3e14bc639831f1a4a122a20ac173034e0a8c06f85ab082a207c293852f213d207e0d38173054616ac411829d01be207c20a868d063e28d483b83d70da5208e2ea8e0d0b391056326829d082a365c29a859d0862435a20ac68d063e0b9c17484150d1a13dc83e459d8baa17ac7104173834e0a7406f81730baa16720b9c173034d207e0d3868d053a3b8406f46878c4e18842a88da31ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x3b3c1448873200a195441086210c4e078432e878d0ed2154425f83831b5a019446484d9192a3a3454a860d0fca079c0ce88e91b3e239a1fbc28917090d662468491145a368c2a088fc862b00e43d987751e1d0a262a981c306a60d441ac8f4307ee315448980c308a611342288cfd11860a242ed8b0b1726182c18a43f787ee0d4467944ad89da2b221fbc1c31d9e21cc4028cf90f0a30a43c387090fee0b4c6f58d4709da17846ca88f31b510c5659587e4848333e43c687690f0e1d1432a86531bae085632a87eb107622ec41c41c3838619544ad8f228387195401ac0350386085211fc5d11165085610a863701a233e43c286fd062a08fc1fb824105ba0bdc127864d06ee37ec43482790bc213b4067819d0916189c2cc43f78f960b3443b431584ba33e43c38709083218dc1568cff062a0fdc78a8f710d1a3b821fbc63719fe136467c87870e120b7467690611bf50c5683488bf086213dc34684ad1dc2390c75c8fc0855b3ac42e888bf11663de47c281bf0f4e239a12eccf90f0a18dc47683f719fe3ac44b883151271085612e84d910e633e43f087870f0a1e446fd87090e3613b41fb82ad1e2a3dac49382150fe10ab63f08cf90f0a0bd443982a516a2063c45f82ad0f910fde4b8892d055a24e212ec25d10e6325212ecc1f10e61d8c67c87910e36002c4b8825d062b33e43c387091f0a3de40df87a71419097648e8927116d090611f8f8510f9070e4ad80350386002c3f08d471bf617842768da9200a153c2d388cf18da01c403a8079086203f447e84d1083e19d441941c3801608b480282f506a60a947a189cc806b20c4120825d03860e1c18a83f7006a3f0478a8ebf1f0a063c3f840358c6e33fc01a823e87ef23b4496894d0e250c5631b866d0cd61a2c18a848f0cae1e1c41585d10f8e239c1a7cf8511650c562e58fb68387070c1c3825c8387070c120825d01a218ac12d90d50c6e1a2c18a834f0cde23b443e8ebf0faa063c477434f8c6e33fc7b89069055a3bfa18ac5cb1bcd09760e1825d04b618a4312800b062a17541fb89d50ce2278a18ac00b0386096c3fa42418386256c12e825b05ea002c152900512220d3c25f84911ae9070e18a883d0b2600344d780d112b6168432981c311d627ec1209099091e18ca2c9c9af01a2168441e8315002a26bc4ad868b118213647548b550b2523064608c95047e23b401ac87d1d7e3e1401a48c18a5e35a448688e0907b030c18a4633907a18cc5014315862a26bc1c3c5a101a10c5632988c1130a0e1c41883151f823c547e7892d1c7e3e143f843159d620c5464a43878ca623044c290dd13ae033483b802b207606ac06885d5213212f424787e51e8a18341c383c693af194c46089d5819a40ec01581ab054a0bd44e6c7e1139328ac5a848c1819627bc0ff88c088972d5422590ae930b256c4d749838cba1c4c3c78c410eb62d843dd497d99c23194102471585921c521c3cf5d070d16d62da8df0870f0e1c2e240eb98a603aa30bc32b0c2e0f8a4bbc4db11bd259e47f82c51305134e2ee84d291a3390c3ef46398e2618e467f48698c7a093c6bc423f90d20b1446842278bba01c411f82271c9525968618bce862b0c5416682c692b7169c06848db854a236a4a0c1ab1c823e1a498c4110a85247e0df8c82923309c40c8895c922339c4802490d8ba227fa3eac5b9031e1f5c24b87d491df33bc3d848cf99ba24640ed44838c9a139477283770905232651b83d71e0201dc5b384d0918333cc6de8aee913f074c2944881a0ee2e141c18a9490ff030c065867e90cf3624018902090b72e7c55381b517a1213e01880cc9047195c3c384190ec22e8c5094593816a13842c9481f9d52356a40bc20f0b85204e1a288988f2b00641ea87949007030c06580190f3a42f23fac36512b9105630984148fe3216c26f88c08f9f25dc249849d12f918e631c863d12811f1e5d288be838f047405480e91a22071a3e1c7d709ba1ec23bec91d1ef2253a3b8c5d111c51d8e2e887d0883b371c20e46878ba22332340cb53159224a46658bf08cff07fc4f7460f910242fc6ad45f99c1e2cb41cc909c8beb03dc6b390b08b931b545ad813f0575131655984c516b516f624681f08b6311444ab459d96a630f42e0443f887e1f1a2c1cb3116760e64527446988d23b5a200cb530802005c2c145939a923c0451b442f819610ba2c7c2ad129d162e42885e310a510f6522843d1635135608f8cb4886f03dc272843707aa13522c3c9a30bc61fea2c1c55b07ed02b646780ac8adf190c33f90590f5114c62a385668a5f27d42e888de8a533eac1014523923e0b4c16b891089fb1744415442f885e4352234c2d71ee110fe427814b102510f61c78b1c887342b440144158c621d8a200c3811b9a2d4c03c8bc287fb286c52243f78baa2ce42e043d38f86203a1b2c3d515dd0c3e1fe83f50b9108f6652831884332614162890083bf0f4c3be417391460b344774157859a0b143da40d19b5a034206fc067090d0346068858702e603440ef868b01a2055c05f80df0ca2095c80f8ecf02e608646ae8d63173608ae23482968433037c0ab86510d16034405f8257203e3b3c0b9819b1ac62e6c2d5817b052e11e42fa8edd15a617f485b415781a2037c0ab8173087a33620abc0d102e6055c0efc68b21362d320bfc1910e99) (q (ReplayFast.packedGroup 6 0x9e01381030196030c08284e7021200d412b8e1b19f21e1461487870ede10640f9864f1c4a27ba0f9c2e91f26390c50941e18c6e0782081c1050212009c01a825702e6425c31b810303c322746c78860820b0784013410399f21e1c37a8419192a040c3fb8ecb020a07cc3e84103919a063c72185650206266a084c5cd105e174408488670fa1042608487bb0b96009c0b98cf90f221c6c11f80cb0a52074c3fa4109804e139c2e58af4804f009c7548c9504ba009c75481730036172c2e68eb113f2267444e8a090296127431b810884bb009c7548c950f76006c12e886709f909760138ea902e6097211fc23f0d0d097667c87910e3618dc2e58215100a08fc8138108847f174445f90650ee1009e84c80270036425c7584027804e32520f0c4e72051040e2a2864f13dd00d60b9800b006a0386872886721c100d60b9865505ee08fc3f3863d0cb21e1c3c887090e363c8c0b9850905ae00d418289270206038484b81e0847f0bdc0b9800b0caa33e464a87910e3608fc7918cf90f221c6c3c387090b96006c12e8ea30fed08fe436823f10ce243c8329097126d0bde0b98655123a33e417b87851ed63c8c2c742f782e624740058cf9192a1e1c343870910ce253c3be82f71f0a06fc2f08f99133500d626c8173001600d42ec88670cf23a8c3448878806b05cc32a8f23006919c650384dd113516661a285988ca7237c26f88608c9b065c7cb46418aba412a31cc4e310bd070627181c08c67005442545df8d12177a0d9c5590365183e0478d208c0b127434d456380e632ca29fc11d195110be2b18813112510560478ac682e705cc20a8bb3048a1a2c2ee8611085e045c5a6442f9d3e2eca20acbb30bc2351c16782991d550d3e2ee8b288613168445542ad882a33fa0b9cecf02e5090612c80c501ee2fd485742158caa3ad20b9c0d10b4208540b986370036195467c878708320344064803504b2138c10c8241055a36640c78343186239142a2865313dd0ab60688cf90f0a30a43c3876f0fb6096432a8db317be0d0c722865310fe1f72120c21919f21e343b48ed9192a090416688ab10e222ec6c288ac848322dc47f88bb1b0a240210ccd851d6108560b9865501a20324259842f006a096c62a84e70d1a105c7dd8adb1b82075c2158ea112c505ce67c87870832085400d865502e625a44688f2482e718dc10a821902e633e43c382ad083209044d188e712c225ca120ce43069e22fa10cc01b042a235431b817319f21e343b482410c720864156cc55061a0964068868b0baa14fc18482ac8433259c345827b058a245445d82190a5f17546ec427b916e3e1446242418b962ca20b9ccf90f0e006c32a8ea902e61ef44b4827b0fbd05ce7548cf90f0e106400d82410c0a14bc31c81731c861f4a302cea919f21e1c3a284430c321814618818f0fa1181600d84fc84833aa427e888b0c71085667c878d0ed2090434680d12132177c10a424181a209042748161082e38242768dfb059e24bc3028ae484830d5c00d8655006a40ec62a8cf90f0a30a43c3876f0d1a0344120909904b218dc411818f05d323a45ef87da848341dc4968713114242642ef855f04810ab616782e905ce326c2098efa84bb19b4156825c821b043450244fd89fa1f422efc41709c21d1a2ccc49f15bd164e21589aa8aa7035c82443f7810a34321accee7113a3c344ba431580620d6215dc4e301f6217a130c0790e09079e313906283872bbc5e7833119e506ce1309056827304e47cd41a38a0a30841ff8610820f0b944c040f9904a124c41340e1926e265c46c896e8037195478486550036095c0e18629202639c42d380d111b5006e0e183150caa006c2d383f7212e276a00dc1c3062a0fdc433859b04e2256c44681e70caa154c80985a71b5a33e43c387450b323aa4261801b1f7a038416782851a8e368c07c860d1102277c2f189be81f336b43f240e183860c541fb85991d5209c467c87870e8a006c222895b111a19542a990130b4e03e4261878d0ed21b5c6d6862120ee219c2cd81e705760a6c77c80e501c200c4083898b0bfa2b1428081a320322d7c0d983991b3e272a00dc1c3062a0fdc2d3865504e2256c4468599098636b4433859b03ce006c167859304621f9200dc3150386256c446865504e20fdc2a990130b4e166407c84c31b5a1884313907710ce166c0f3829b1df2038400d803112b2262c11885fd158a164c2808c192032302c6e78b5e8b33425c0e145939a8e269c34c82cb1146178c452455383860c541fb85a717090fde2ef80cb2012244c0e88528862b070c2ef831513da0fdc00b8cf320750fde1ac8e3c862b070c80285a7062a2e121acc5291b3a078e03881e2862b401401c85df113e244a083c84d1022041c3e2428983ae1c1a0f0c8b319da22fa0e1c1c30caa3c220e1c59b0b4e0a2432a85db15f2276c14486550386078462a8257062a40147678dad03ce176c57c84c3207620841ac8da30fca0a147788aaa86b3195425f86370fca182c3068fb711023a34307431598aa40ec12b831518cd079e6ac8f0483c3169c144865507ee20841ac83f7200a208431086270aa2070c7678873051218dc0f081e71b4625642a086d31f623aa440f84ed1306190446641e783c2070c767828907ee401432a88210bb6154426186891d5a1b4a0f0c3f70386) (ReplayFast.packedGroup 6 0x2ef43168c3b1319190e2a7829d1d9e25fc4a142798c8609e47948c888e0b065c00d46fb85ea2dc236bc29f04990b7616e8ce28d37340c78f469989d240a2343c0dd1e9a036a2edc5db15f119c606882a48ca702bc3ce8c468c9b04fc85446218432002a2f6c5ed0b4e188401485ec8b1b0e042c68c5908ea40f2320c771140918862d285ed806e38b22e3c47708fe314a290cf7f040214822c7c3db0ef515f61c5840887d31b0c393846307d23f4456e4549804201045d68087162114c62d4824c8a37073c103442f846e1c52126c0d1054a167c137824c84d72cc459a838f149d09366d680d1054a1994135824d085e13fe2298d2e885f2f3c126426b81a2093440a82a50a6209ac06590430a91093640a8531049a36b41ad842f097613fc06882a5152a15247ae8bf10c563a0a217c531049a0344152835b1b5a205433284e91a5e10bc54a424d902a14c406882a51b5a255c81d81ab049a15f473384bb0a361f922bec0d1054a199406882a5102a14c44ab8dad04d615241b0c60315f109366d6826b0cca1774126854885f700341b042218572088417d455380de1c322a8c071171d152654a8661205514c606885a5054914be5618a3b071e2b02294c3ed07d62fb228fc00d04c62962239cb7507d22df20c9c037032611cc4bf451b849618345cb451782963d22284c2570c96105406184690809079e31081e6836707440d942a1896e0a82267cd59124a0ae2239c6270aa2194479d85530031112e74e8e4a88071944201442f97e23d741c18339099d0c7e1fa85c6863b193c18f41058ca2095c1498105063a2d742ee811506210c76767901f0336341c0bd8f4c852f095c2db847308f20f1a124c249102d041612b8651052e035c155868b01a2407c4f0844b02090a461488bc50639051e27280f7057e051c6b94387834a0e1a20ac257085e10540c88404885f095c232842e88d316cc64f8c9d052a01d406e446584ae101406280bf1ac616ca217d03b082b105449288910b65105614a8293203a42a2107c3cf06420c6c0ae82eb041d100e1318b08820f08141048177020d083e2ea807b041e3a6c5e143cf85da30721c3c64b0c4e18ac43a43598ab641b2163c97711c5060e0c1852882af055c16387b0863f3af405785b2862b175440b42f78e3e42920e9c1d301e90ba6328825704e2064483b89e1160e327c14b42e1930239a414942df868a264a155c2e51c910866068865501561a2c10c84e902c2032449e841721964304132c8bd04de05ca10cc0ab0192085405580c90d1602ac29780ab02e6062434580d1043217746ec421999f21e1c20c86370ec21fec2b08eb1061a2e8c64a85a1043103d627280f51e7d08664c382c5120906ee0dd8a2883c3075417d41bb83b227aa0a3c3c91d8502ae10c8265001617642b081e1004e062431b82e919f21e1c3c28709185202ac618861b1b1a0bdc0df90e1055641a415640ab99f21e4438d87870e12009c132800b04320ba46a385e11bf60fb42d6866d015615dc6c58f99037e1df48378303024602341098db8815719b467c878d0dce009c132800b04320ba46a38dfb07da07940c4814709e602ac11c891d133606842f381b9198606ea11cc14b20dd02ae6fd84f30e9633e43c286fd0f1a1b9c6a383ed004e0624436889b1106308c0d085e71cee08e413b80ab0e55051e67c87850dfa1e343b486e7004e1584132800b04320ba46a38dfb07da06240f08897126e281c4cb8c230342179c55e8e7704723df413b814701563b32132c315004e0624132866d1d7e19bc2b080d1071208640ca819103c218c431b8cf918621e1c3c785450c32152420c83590eb6282449d8a130ad2096418f8a010e963bac277849705be0b8428b8519082a1192132c561004e06240f08387055a13646c28264870f0bfc10c81e50ac2009c0c481e10cd6173418a8637141224ec44e83870cb2350c3c6878f0342151c37387690eb615f40dc81bb0bc217942f380891cde1bec20184f30292146a1abc3430a610c562b0802704320784137831484331584013818903c208648728763055a3dc42348ed719f214243c8909511c5099601381891cda3b9a10cc561070e078413283570432009c0c48c951d7e19c210cc4e30431099601381890cda3afc132435783c23aa427e8c94862b406c5ae8245026a0f3c5f98c5f14ca41fa17bc5d904b22ac40ea870a83c3425c0f042e9832a0b3c32687e083c3078400584fd21ca325426c902884cb239c166889a83c3425c0138d0706ae03440c4909903c20ab417484b31eaa3eec01b81631c5a09920f0c027031218dc0f08c31059a152447442e99e2a3f3c71f865284cb070c27c870684bb0964634423f9cde406c5ae85ed02c633da013c01b004e20aa0f9ced9192903861328640806b231c64a402782e600d4013866d0cde4384070825703e62014165889d112a35a467c88930f0e1e1406180cb0ede30a45ef842b1d8e226a0f9c035004e05cc870825701c219b40f982cb113a33e43c387850ede30a45ef889b0a3e009c0b980350cda4384070825703e60b2c44e8cf90f0e1dbc3c28c2917be226c20c8549003610bc2d0888e83e7267467c87870f0a1dbc6148bdf133607cc28f899283e718dc76883450b422622084c4a9179d041625481c282070c544844027804e042464a90c90f75))) (q (q (ReplayFast.packedGroup 6 0x2de41ef804500fa103404a8b0d01462de439e8ccd06460e821b8c4571e610c8e04b8b690126297c0518b7900e6084c1068b7f16ca16fc1eb80170646400c1b88577206501565be8055085e2ddc19b8643156a025c30f464396fa01542178b77066e132452f809d0c3f2da4109820d16fe35045b244c981462de41ef804500fa05c4264453782022bda264c0451eb110be0518b7907be01140f7873d0e761a9439984c916d2025c04e842f156913260518b7904262dfc70f85a280ab028c5bc8b7d07be015455a809503de2c340518b7907431b8c39c41ef808a028c5bc807d081901560518b7916fa0f7c022807d00aa2b840968536816f0e845bd405581462de45be83df00fa01cc03884c9161a026c6b281ef0f32403457b8b71016e297c00e8b69008a01f47ac86a30d5a01522d1cfe716e5161e52f801d16d2028c5bc83df008a01f403883f7080e07940f4873914a62d943cc900d19ba2bdc15a8b708993028c5bc8b7d07be1b8c0f7c04501462de403e8d26808b028c5bc8073071201145bd839d072e0e4452f8b7316ea027404d832f1fce2da4586837f16fe145422b821309922df409181ee8993028c5bc804516f60e7452f809d16d20e445ba839716e63f9c5bf821307c20e2404d8b0d0a2a01f42fb8ae1023e3262205c46916ed07be0518b7907be01f478e404589920e240518b7900e601147f38ddb0b122dcc23581ef16a62df404e809301362ddc5b48ab5161a136c355871d0dc60f3410685ad1ac22d92022c4c900e62dfc0228b730e1e0e843c9803906f50bf603780711dee3cec17e4045808a2df40518b7907c201f41cc8a5f013a024c04d8b69156a2c3426d8511081501160518b7907c213241c4807d00e601bc727846b16e60dfc1cc80150022297c022809d012637445868b69156a2b8426d8213023e3352264c38901462de41858b7507163d0c5b942b18b7e0ac42648d7f1b8d136e0418c63167912c67f38b7488d304041c3c4cd15ed0a8668d808303ca07a459e81c984522d9209dd0a915c1028e05185fb16fd028e04f8a5f01322ad400e807d054207246d0804103922dd41f5813b16fa02945b4821301462c3403e86a1070e1cc408e8af6839307245bd813b16fa149423589f08277028c586812301322ad404f83ed014a2da410981c916f60a846e286a5077e10bc6d08a53006e11a457084b108ae119c2378d2918a6029c09d8018896335bc7ba833904da315a234c07300de11c4565442f9eb2297a0e4c2a116e602945b48213013e297c04c8ab5003a028c586807d0736400435081c916fa0fb409187308393027c04c8ab501462c341508b7314be00741cd9001070e2bdc08081c888470ea462c43878d461ab435080a516d2084c04f8a5f01322ad400e80a3161a01f41c38e170e622dc408f8ae107cf02dc02ac05500a607a407f8d0516c90e1e1f382c7899a2dda150c0a516d2084c04f8a5f01322ad400e80a3161a01f41508b7507d60b1c5bd839520021a8470b873116e2048c08e811f16fa2bdc5708a53016e2a7c798865105160c6e2e38c08858f029404f83b314a60a8e228872a85430e7c1978c3f0b36322a0f7ca5f16f20c2c1cc870f16e5071e39c8e32834b071c3d081ef136e069411b8ea9054640d467c87910e363e2c68a82cf05410a8e0f789b7038e1e840d282370cde1a6a0f7c1a509b207bc0c78eed11a907be0d281c70f4208dc0f28ea905460c343fd84db03de1bdc38c8d14854706940e387a1046e3aa4335866f017e0a8c81a87b3085e06fc58b84db00c61e9c4d142a38c960a7c12b8405006e0e1c857843108d10a866fb84da838f071c32a81a509b21a2c49f88d50f8a1e1c20c8b551f261fea0e3c9b7038e136449f80d10b46268c25881a50cd2235415085471c8640d43af824f0c8a187c7e68797084627f20e3c9b709b23aa45ca81a503ca03c426d8643061a03dc789825905ce0a8c2eb8fa91b0d041e083831a834b069416384d91f5e26dc0e38ea90cd61c14767901f11aa06240c880bf1d7e246c4d141c784321c1446a41a59d521e5416389b7038e0694168cdf7059e37ec27690aa834b1e5416381c70f8a1e4438d87a1136e3aa426d82d11aa20b4c6a38d150b0e08c42ee825713da246c8668191034a123c25e82091abe1f923e2ccf9136d0b463d082d30bb226dc754866f19f237ec6a3879109da178438d9081060603d4118805b032a08220e3c7a10f2a26dc1638ea901fe19bc00590350b5a18f432c87870f0a1c2437e86d109b60b444348c2711b231bc0e38abc8da303dc0ea86d08f7b0cf47998018870f0a7c12b8ec7123643341c347b39d520b3c1688f1309b51e8660d899689b725bc26d896a8f2f3f3441a41d38bb20824628805b03a51e5626c8faf058d1df679d87968da31b4472a477181f61e523b0c5d913490b862728d84847b39a412b829d1d9e05dc0fa82e11302194411e4747884e0b945eb87470ca20a747678d5903ea08f23a3cbd704be0b9414e8d59052508be0f08ab1045e03ca20ac5ed0f4d0a8614f864b01a212c42d182a1082912c625880d084430964110472b8ae60d6a38fc71f0e5629341c88a4e8e570e4c1ca8b3a8e3f2ccc524839d16691c563d089028e1732e43784643861a109e5eb81d904be109c267829d0c863ea2213c5550c9e109c12f82e5053a) (ReplayFast.packedGroup 6 0xf742588b7e805f3d9c5b2401f88ae00140518b7900aa007c5bd846b08da2dd457083bb14be00ec5fd8b0d0d92149c60a8af720f20acc0ae8a0a803f015400f848d000a1894315802f00d6121c19782fc80d70014312862b051602e423e8a16803f015422b800501462de452f806b161a007c570828b08fa2dd45fd86df01aa047457b82b3194d035628a807d1fda055200fc0a316f201ac586801f06561b2a00fc06b161a047c22b8005008a028c5bc807d1f3e1dcc60a827300022bdc61582ff003d01ae22b8005008a01cc037807114ca2ad47ac86a10d8601ac5708c1515ee41e4159815d1d1501ae002828b01722a7a02ac457008a01cc0388b7100aa2ad40358b0d013633d452f8b6904220354093812b15ee2b8423e8b751eb21a843938db5058d035652f804500fa1cc43508f5880d72dc40358a5f01aa04ee1dd8b7a81ab01ac52f809d16d20c04108812100aa2ad40518b790a2a2eea035c12100aa2ad422b8005008a028c5bc807d003a00ec5bd8515003e400435086a70d861cc436f821705aa305c73180d515ee03fc57082b70a8101560518b790126025c04a8a5f16d22c3401d81c716f500ee235832316e9007e28a8d3d200100160518b7900aa07bc00283e107ba0f6c5bf8b7516ee11d423d85ba800b00ec55a81c916f604ec52f8095161a028c5bc85150f1607bc22b806b16e600ec55a8095161a04ec52f805501462de400f8b3d000a2dfc1d08b750f3e2b8423f84770ca50e8603585a2800b000400281ef08ae07245bd803b156a025458680a316f2145404b8b6900aa01141098af11a521cf45708ccd08fa0dbc5ba41ef81462de40f78b7507ba00ec55a81c916f604ec52f8095161a025c5b4805500e6071c5b8831709c21a242a141c79c2e071a195c7411c6507be0358b7300e634fa035c1c916f604ec52f803b156a025458680a316f2145404b8b6900aa011415885490d4e1aa436f874115e2163c5bf8b77066e07bc0358b6b05fe0c045b88a0f1c6a1624376403b80762dcc039805500e20cac5868cf516d204ec52f81c916f601140518b791eb2346c35086a903ca07b40f4871d0e822cf45b286f915522dfc2d685bf079a2dda01dc07300aa01c41958b0d19ea2da409d8a5f008a00ec68d432b8276297c00e81c916f6015402280a316f2145480086a30d521ab43a0804501462de403e8053080e0f6c205413b83922dec02a804501462de403e809301362ad4586851502762dcc195846916ee0f6c7ff432b81262ad40518b7902762dcc0e48b7b01362c3428a804500fa398435a82b58e82103a09dc13b16ea0154039832f074a163209dc0a316f20f7404d8b0d03922dec02a804500de2bec39e873b199a1ccc35682a3000a0dbc22b845d02750a8e0498ab501360cac58641c980aa0ad45ba82a3156a07241f38b7301462de404e8b69008a0e845bf8e2b0e761ab426d43a181462de419283dd008a10bc57b84cd16ee284422b83a0885f009404d8b0d013a2da4022807d02021dfc29f87250422029c21d8b710e2a00ac06643e7877607221d0c09b161a028c5bc83dd008a01f44f88507080e1cec65c87330d5a0cac1f1800116ee13342348b4915ee2b5c07441c985460ad45ba8055008a01cc038835f161a33d452983a116e607245bb8d3708ae28421d0cb0d00e6028c5bc807d0afa1cf46668d3708ae3d820e4c33103910d7e55a8a5f003a0e84357873506550d2e1638af6865701f402983e308150a8e15a80550126025c1588b7314a60ee4151432388ae11b43cf8ae08563024c52f8b75008a01f401080410d421aa4352874101462de404a8b0d012e2da41ee804500fa3d5c5bb84cd15ee047470b900720e22dc45bf82b116c90ad602a807308d60eb466f8bf080ab028c5bc807316fa01542868b7b00ae2dd41d682291bb60e1473e8c5684530eb42378467218d08361d683371919015e02b8b7c839315cc1dc835e807707940f681e9167a2d9401d8e2e80af015c5bb806f00e201cc0518b790a222c345328ab501422da402281c903ca07b40f48b3d16ca08a45bf84f31d290726037807100e6028c5bc8511161a299455a809b14be0f7c022807d1fa634e202bc0a316f2144458680a116d201bc038807314ca2ad404d8a5f07be0cac02b8d391c261aaa02bc0a316f2011403e807103ca07b40f48b3d16ca2aa42d68fd480ab028c5bc8b7d008a01545ba8323156a015c586809b0142297c5b4801d02ee2ddc2c3823307ed05de04d8a5f01422da41a580a316f20f7c022807d080e1cec52986ad1a7207940f481c880af028c5bc80450c1e0d2c0518b7907be132452f809d16d208441068b7116ca07bc39d87330d5a015c6f48b7680af01f403885bf01062cf40bb8aa92006079415a853700ad0d2e5bf834b16d2027452f80a1161a01140518b791cbe1cf41d0c0450d4a3d621a5c0a316f20f7c022807d04262bc4307873b0e722c343568731201a1e6404d812d16e22bdc52f8ae1003a0f9a191c05516ea2df402280a316f2025c04a8b69161a0c8c1a58b7f0426183a1a5cb7706560254586809716d2024c52f80a316f22df402285e106960e845b9434b8042163c39e873b1a4606dc3918733041a0d2c2da83cc87430254586809716d2028c5bc804507422d94106860e8743025c0498a5303ee17b45f743238146)) (q (ReplayFast.packedGroup 6 0xef41d18a5f16ea01a455a8299161a1454051883e80d33d64354874100d211745708bc515f62c32034cf590d4e1d4435086c300d6128c5bb85150a1a2c345be8bc5099a01a457040258712020c5bd805516f210ec0018457016e2dd401280c7018213ac374834d14be2fec3648751094614542868b0d16fa04dc0858af7182a2b847a98686804b015404180b716ea115c1c48b7b16f210ec0018d9d156a00945b983bd14be2fec3a884a30a2a14345868b7d026e059a012cf61004a0bda05bc3a3179d028e22c845d16fa025e5a48ae08107020c04b40a1998e297a04bc05516f211445b980930876000c40d804b14be00845d686a10d461b0c39090a506922dd4004832716ee1ae47c8845708e22df427980d315c1024e001838b07322dd41718a5e8107020c2548826810711445b9805516f210ec22b809307120eb45ba8325012a297c0108083175902560018cc6812711445b9805516f210ec001809316ea0b8c35c8a5f16ee0e640108bad064e020a049c45116e601545bc838b1029020e6f086a280ab000c02a80831e722b22041c4ff179e0154224844f0952020c564405580060fbc20f805509fe0d02044c77716f9020e4c78c2080fb0a6455a406b872a0192034cc1515ed019669a8f5880bb3d640208ab5011201745b4405991fa2f1202bcd2f16f101561df8b7a80a30ccc19a85b6808b0f841ef8b7f04462df2017c0030085007e001804a800b043c6ce4003803e00bc57b8003156a0404586809b0142049a001c003000a18ac01784d10cee135c00f80ff0062019413682591aaa096c1ea8102805f001400f80ff0aa5007e0518b7900062df41ef800500fa007c55a8055161a026c0508a5f16d20164286805716f62dd4034806b15c20114378802f15ed011600e8cc10d621af41198050805f02845b4809b14be01140178d1c80d702e42388e5c80d3000c02b8b7516fa028c5bc850d16f60014094812d025e2bdc5708b7105162fda02cc055161a028404d801f156a000c5be805900d2161c0bb8b7680b301f40518b79008a000c5be83df003e2ad402a8b0d010601645b9800509ea115c0358ae101723972041c7570e7e1032035c00316fa01cc22b846308b602dc5ba40599b06398202ac00316fa048c0518b790a2201f40a8800316fa028c5bc804500473fec370401f81462de40018b7d07be001403e806f012e02545b48b0d0a22048c00f802316e20c0410889b90db21d543cc84f506e22bda011c0b91a31007e0518b7900062df404a8b0d0a22025c5b4809314be011403e807315c217fc36e86d90dc21a941f487410a922dd45788b730e1e16245bf4003800a01140518b79003e0154586815500062dcc0118a5f0a92008435086a30d9a1ab40358af700b239840a780831569016602c8ab500aa00c4002800316e6008c15880450146297c2a486a10e3a2de470f8b77066e3552035c00316e6011405180550046297c2a486a10e3a03545bc405980062dcc02280a300aa008c52f85490d421c745868b7908d201aa011c05900aa2c34002806f01262ad4011800316e6028c5bc8093156a0164002801f00aa2c340aa8e610d561b3405e8feb20f22b843788af6817b028c5bc8093156a000c5b98e610d621b7c04e8b69000a007c02a8b0d02aa01f46a78b7080b3000c5b98005003e01545868155008a028c5bc807d01fe016457b80bd013a024c5b48ab5004a398435886b50dbe1d047158b7f0e2a2dc418c83010422054c4c4877f0a2a0f745bd83af16e902f602c8af701fe000c5b98005003e01545868155008a028c5bc8a5f0a92008437786a1029e2ad43668083812e2da41808b711fd603a40548ae080b303fc0018b73000a007c02a8b0d02aa18a4312862b008a028c5bc807d00e2020c52f85490dde1a9455a809700b22da47b384cd16ca2ddc1ed9070810703fc0018b7300aa2c3402280a316f201f404e809316d22ad4730802f0d661ad434a87411c562dfc38a8b71060235ea001c08314be000c09d402382021c3457b40038106297c0498ab5013a2da4002801f00aa2c340aa804501462de403e806f0a2a008c07f810108d22bdc5bb802f017a0f6c1fb82a7056e000c0e28b648047020c52f8005003e0154586815501462de411286e10e820574011832f15f62dd20aec0a316f201545868005003e055411286db0d5a020c52f8093156a01f402941558242047c5b88feb15c1008e0498ab5000a18943158023167a02cc5d5408380aa2c3400f80a316f201cc0418ae102aa2dec0ae8d3f16e9057622e879e82ab00f402a8b0d1c9e2dd41af8097007a049e00280e384da294a041c005003e01bc05c825701c50156039807119ea2da40378a65156a026c52f80451eb21a8c356800500e2346c04181e503d22cf45b2817904b2076a017c0050c521894315807103ca07a4017401f81462de422b801f16e6015452f8bad0d421c9c361871d1ec22dd423e8ae1182a2bdc06ac4cd00d7387c5bb4055803e2dcc22b8005008a028c5bc807d00de0274049809b00aa2da455a8b0d16ea11ac23e8b7b15c2145408f8e9516fe01ac35786b10d8e1b7c60a85ff15ee03fc386406b800a18940518b791cc2165c07f810103ca07a457b8b6518ee38a202ac01f16e6024c55a802501462de422b8f610e521ccc35682a2803f028c5bc801f07c2) (ReplayFast.packedGroup 6 0x3fc00f8b73012a297c01d8b0d008e2de4049838906160e741978b7b12a63eca023c04715ee00ec586809514be007c5b98039000213a402c8b7b08a20ecc2998b0b06b5016603f80ff0a0e000c02b8b75072a3d6435186a70d5a1b7c0a88dab02422df45b883f315362d145b28c1316d1015e1cf8e231b2200a465f40478076013c00084e91d1100ee04a801f16e603fc000810b02b2058457b803b00b22b8201dc125007614ac29a8b7d16f641ec38586c4807702a40928a5f00fe2de402386c30076034c1ee83db08ae2dd45bb83a30d71011e52f807f0d5632da01dc1250d861b3439886eb01ce082c16d8273054e0bcc5b84025985a2de200fc00109d203fc0018cc714be1bbc02b400995ee0004283839b1eb21a9c36f8c1700b22c32000c00901fe00040128389003e2ad41e1860d14be2da468e81e503da07a459e85ed16c9007e0008d0b1a5d00260018d9d0006028455a800100122dcc01283891eb201fc35086a50e4e0efc1d48b7b16ea382c5be86030c1a18242fd8b6916fe084c1f58cd11b76046c22b81a2801300041da802480032de401d8b7b008e2dcc01c801f16fa000428a8b0d001202bc6cb8bc50ca2095c20285c70f3a0062004cae116f200ec5bd80010a2a2c3400f8b7d008e2dcc012838901062dd422e83bd14be2fec3648c1515ee13345bb806500f9000600f8b7d008e2dcc5bc80250002025c570800907ba0e8c5ba4097815e365c5e2865104ae0c6c2024009803e2df4000803b16f6002422b845d16ea0fec7814009803e2df4012838901062dd4004812515ee13345088b768107011c5b983a30049002601d8b7b16f200941c48c5b00121a84041832914bd020e68780018006331c00040098e4e1b0c1b7800901a50006586804716e600e4000809701062ad204bc0031b39000652f8b79161a00941c480ff0126000455a4093811e3d6435186ad196d000607f8a5f00762dec5bc80250712043c57b811d044a1b7436d86a51972400400080e88047115c051401f80762dec5bc80250006007c07f8cc714be024c0118b0c8127024c570801f09da042c08a8b831789008e1c480231b55024e5bc83df00762dec2868025016e297c04b8092816f00ec5bd845b019e2de428684ed008e2dcc05b8024803f2de41ef803b16f61434276804716e600e4012801f02de2b8422d80970126297c05bc3a5091220fa049c3890125025e22d812d1c0d024e04583df0a1a349a041c01f0eea14dc3df404780762dec5bc8003008e2df428683df198e297c02ecbad0d521d043bd404780ba2c34687800300ba2c3409b8b7914be011c0b3405d80ba01ee04a8a5e80bb2de401d8b7b0a2a023c0128389175a014e15a86a880772de40018053014201745b98b0d011e00941c48bad0d521d0403d803b0ef22df201dc03b012e047c5b980250006020c04980a79b3a2ad2049c03b175a1aa43a0808f071210240808b7515ee0fec09e850481072eb435086cd003e1bbc55a8031019a1dd405380e915ed01ee02e8b73175a1a9c36f8b0d011e007c00180ff0dde2ad4087811715ee04740a8851116fa00ec05b84bc80bb0ee4012405396f2009402983b916e5014e0298d0f14bd014e001808b175a1a8436186cd008e35f40b38b7d023604cc098813507be2b8457b8b7101521bac3cc82db01d9011e07f81130171009600f8003004a2dcc023804b14be014c58684bb08ae01745bc8bad0d421c9c3618f6116ea11c45708c1515ee042c80b405d80f6007c0238053161a12ec22b802516e6000c0258a5f0042020c5ba805d0d421c9c56883d9083d020e25d804b07e21834071822880f7011c001804b004a2dcc0498da11a622de2029c003008e012c03d802516e6007c0298083012636845bc859f20ee0aa2041c05301a210e43dc40538006012c52f807b004a2dcc07f805316f2020c05cc6ef1569020e0a28003021e02e2029c14500f6011c00183c114be021c04180530173045c05bcda51681014e0128b73008e0f0452f802101fe000c55a80530d5e1a947ac8d311b41020e0888d2e80f7011c00f84c2808f2dec00f89db008e01563418d5c80a3143c3a99000808f2dec00f8e66804b011c00f80251cce2dea023c01f0976009600f802506b61694261402588ae2dec0238a5f004a2dd41ca801f00060d741988b7700d636d455a872d0532292c08786df161a03fc57b8dab023a2df41128f3916f1011e01c8003008d009601c8d09003f01545bc808316f6009405b881b00a22dd405c832f089a01545bc801f14be020c5bd802500f62b8405b80030a2a14345868b7d07f604dc494837f18ba115c05e8af7182a1b243538f59156a044c0b340bd8072042c0588ee91c5102e60418bce803f009400f40b7800602da03dc02501062dec02a8b79000601ec05bc39d00d101ee0418b7b00aa2de4012805116ea01ec5be850d103501ee2fb8bce80d3012c52f405180d2115c0418b7b00aa2de41c883dd06ce0094001805115c21224281850100f6082c6f98b0d186a297c04586bb1a5604ac57b8b71021638a4173816a80a3020c5e7803900d22dec02a8b79000602dc28a850d161a2df409b8d970a0205b4028807b05d61df205bc08316f601545bc8391004a206a034c08316f601545bc8391004a028c40c402581062f3c012838901062dec02a8b790876)))) (q (q (q (ReplayFast.packedGroup 6 0x64c2a6897e816710a462988028153176428d40a78aaa0d62051c19d0e9102863468962812f14f41904095891a0fe2049c43301bd023e12b8e5881170b5c6fd40898baa1002035c25705260a540ba806b1cf1021e12c822f155e089c0f040838c96095c14f8c8f208a1194062807f9ac608ac672407da0b6000203dc5d51d9e0a7480f85ed079e083c05f81ff049101b656a86771b6d01ae12c84cf051a0a3c63f898c80d3192c12b903680af12dc41880570b4e20aa02bc05700bf0324055405780ae1234064865d00bb1e1c20c8027031237c4417405780ae0174246865d0952032402f40658e960b3c6fb405f8c6e1584032825f00d213f4872805e80d32ac4167874b104d01963c28c29104e201463d87f680af175402e868b00ae01b431b8f690ac213f40ab805f8e221eea02ec4b3105101666f881890192009a02bc4270431014e2d28f0880a32b0c5f38b1d17da2e9c5dc8bdd07ca048c65640478b9e3252022c24714f501060eb850a805f004c133402b98aa31a40588030804b0874110402399b62a1a010c9410001007e14e8b5d0226041a00ec5a901a1002627480268007303469889a500bd000600f801d0046000c57080af00022de45e78e3114be01044278ab4800300245ba8023003a0004010802509ce118422a842d1add00960018ae100462dcc00e8b7b003e38c452f839b005500860048b7507e2000c570802316e600745bd801f0002141c3538751004200941bf845708c238c452f839b094a007c0018ae100122dd41bf847918b209b4013402580122dd4011801d003e000419c8b8920ed008620b8000800700245ba8003002a02cc05a802116f20fc42114021812a297c00180b115ee00245ba802316e600bc5d683e10d422dfc36181cb08ae3052001c02316e600745bd800300420e241cd80688043008457b804500f62c340118b73003e00042838003004a1a9c36f8c17014d011600f8001000601145be852b16f2343c52f8041014d01160108af7003a2dec001907b0d921a9c050802b803e000c02240218046007400f80210c022f3c0184021808e2df400e8b7b08b600245ba802316e6007c000850700062c3429d802b14be008401280510d4e1d44251843b019a013601b8026805700ac1d540478046007400f8001099638a45c48031819a00dc62a402580424002004c02316e600745bd80010a0e0e34004843b004a2b8422e8f630e9e1c9c36183e91b6a30541a58b7c804b000400484e70046007422a80b508c210ec5b9832516f60e345e28b0d1f460222004c01d16f6008c5b9838d003e000c6ce8ab500122ddc0128ae11c62297c7ac86a10e3a0f8a012c00916ee000c00f8d9d156a008c5b9801d16f60e3422e806501410026001801f1b3a2ad40128b7906ce00745bd80010a0e0024570845d006211cc2958b0d070e3f6c60b4009803a2dec0118b73071a007c7188a5f1eb21a843938e0b16fa133400440318006007c6ce8ab5004a2de400e8b7b00462dcc1c680010a0e1174568872d0e5e1d4435484a51eb2009c1db8a5e804b008c5b9800307ba00bc05040238002138400e8b7b003e00c45ba804716f2394455a804d16ee009452f802300d500960238024809b011c5bc803116ea00745bd8c2d14be0e540238b79185a297c198801f1ca22ad40188b751eb21a9c36f8751009a10ec1da835c809b00745bd80010a0e3d8c2518ae108ae11645e28b7d099a0132023c03116ea00745bd801f00060e44023873d0d4a367455a8f590141011e0188b75003a2dec1c883dd012a011c52f404d95ee305c58640478002141c0458406808b3d64053403b9c8e14ea018c03b0062297a01dc03b16f200e40009093197d00ee01d8ab5008300745bd839d1eb21aa43a086a70dbe1a8c356807f0002141c20383df07c20f6c5be8b7f16ee13341508af716d2305c0228b0c806300e40018fe8803b00c4020801d16e61144197835c803b000c0008cc714be00ec55a801d00fe011c5bc85350a4a2c345be8123009a2ddc1f2832700ae1cdc35a80530d81015e1e58b7680a7419c119860d16d101360238b7900620fc402080d1041a096412b87e10df5011e02080310006331c52f802f07be0f6c5be8f9116ed01060018001198e297c01d8ab5003a01fc018850707120e9c020805316f100ee001801f1b3900c60018cc714be2dd40188b7906160f740178b730116007c00085070006292c55a81711eb100c60188b73003e114401c80010a4a14b46a480cc8063000429a8b0d0a4a2df40918003198e297c043847316ea141c1c7802100821a8435386a50e4e0fa436f8ad115c22dac22b864d16e20b64668402f8002141c02e401f8002141c07f801f156a00c4089810f161a2bdc08e803b16e6011c5bc808f02a21b743528bad005e297a023c27d000100ee00f8ab502262c340878af7023a00c407f80010076015c0238c2d14bd011e5ba8507010e054436e86df0d4a011c59e8f6d036e0e545b48b7b03fa3832023cf3d03f607dc2908b6916ca11cc7c0403b803e2ad40898b0d021e2bdc08e80ff0002141c5bc808f02a21b843a0803b16ea0f7404a830b081900ee001803b009a297a01dc01f156a044c586810f15ee0474000850701fe2de404781510dba1a94001803b1eda2cf43cd89a480770cbc5bc8389073a2dec228835c803f) (ReplayFast.packedGroup 6 0x3bd43c28c290042233431080ab043224743688ff9129d049610c89968243086402d8995023b02ac064805b0c6e19643c28c29013e048405582190c4202940928e650f221c6c3f0811c824b08643f087fd19e225b2090c8e311663b8c470408f91be02944b5405b8caa086431080ab013e016c4cb88cd123a023c4c9849d0cba1e1461486d1129e3ed427684831f0a266a02dc0ab0192008404f85a1043202ac08d862100b627dc49a8eb705ae1e1c6fd870909da13943688b8312d6039446c405b8c4202ac10c849d00b6047e32e87910e361b443f0890f023b351c66b8d150153178427682312102047202dc49d0cba1e1461480ab0c422db472d85e109da420427289c103be03d402d81950152134a08ec1d3006e03d208dc8b311be33e416b849d0f0e335c38484ed09ca10c45758b83015a086c45f411784b2411a052c259045d00862d089370432195450381a1054a008204fc09f0f76032405240df885610dc4ec80c71ded029608b80a5013e079406f82c9058a047408d87fd121622c208ec889110e221208dc11701be0b244cb8117014a037c164899521421d2a08bc21903ca1584767829d203e06247ad8e2d17ae095c05281a50ba218dc67c8c9518623afc3c382c50c321d143e78443063a25ea052c1a50ba207942b080a50ca2045c76780d1053a407c5de81891eb60aac0cd82cf02f6037c75f82c5173a197458987870c321d14221897b06ee30ba08bc0df05920dcc05282570ba2063c58985451b5d02960f28655043202ac31080a50bd61e9c20a89af02fa03141bd40a58432029406fc637034a174467f40a58ba20b244cd818f1d7d027e04f818901fe009a04fc0ff01560b342e881e50ac20ab401384dd04ae027c068829d1eb639ac0d284d901563afc30986590f0e10642b483431c8a0c74503409f859a174405582ad1d7e341c67c84dd034a17443c3879108321c6c2b28545014a027c4da40a581be345a04fc0370b2500d676c8034810b437c04280c902d1021605982a5010a437c06480b3022d021608d8aad0192023c059845703ca027c590811d010a2c741c88a43164616c458d4085964202140528b1b07fa165c1cb86ab1646012c23583c5141e2c9458a892b163102961978c8a813f046c064808f0166047c58e83d11a620294507809f0bba082458c8a45006e32fc58d8f41015634bc4e7899f089e0e6c783411f8192023c0598fc906ce34bc229843d023b207405589ce823703243c1808f01660a646ce8e9f141e046c08e8461022e0ff42d78259057207dc138411d88a2322c19785f31029046e05982a4822f10fc055895081db045c2c1839701d9045e08b8a4682271774122844b16b900ee36984f71dde3a6401d408f8952023c0c88964811f03240848355069a257404785d9113d023e064808f1b3a02cc064810906aa0d3425481c31df23da4507408f811e02cc0618109095210a41d18a170c922ecc152408f8952032c0478270821f006477b8f8c81d70e4c40a40b3819202cc25482570852138c22a8f7b069a043c089811b04ae19442148db10bba03aa059c2571b62047408d80b312ba15642d5411d84ae36c408d80b30aae16aa087c429021e3b1a08dc25712f236c2059c4e304ae12ac32880b3208903ae2af80eb001e060a08bc583073a03b2089c4290b6e156c2ae895c821f043c06b865102260e8c79541138772043e00a810f018617c2087c00d086a035c13180150ca2043c65d84030a26325a087c43504c6043c5ff8632821f0a7c2ed8d32821723dc10c88f4820f15cc6624049809601240398fd681f334bc54a4097812e1954247810709c212442468cf90f0a30a434484170a7213b433e85a110a9025e083848d179e0d0c31c80b1012e205431b8ed10932006c1a88c36812f12345e78639016200e421584e301f20d341a98019021616e406481c3004e06441378eb11c5a3254463868d012e058c7508706821712345e783431472041e246883b108a2f3c40a835310a633e43c3841901922f3c01c834d0c7202c400c83530686009c0c88eb116c503e607c80c91aee1234085863b020e2f3c1a18353105e3b4441541078216044c249810f020e045c2ed85a11441045e2f1854b0c7633e461c878d08b23b02087c1070bb6288a085c48d0216043c43581138cd6009c5178fce821f176c083410b88562f3c0e1803906860d341a9802705760064623817b0c6a27fc33580ab1da2164c6d98a30820f038c2468655092a06945e7834308560d341a981c31dce009c15d8ed9188e18d4768410399ce3ea40fa4101832e09c2076c583149a0e6c59740e98f621f340a587d681cf00e478b40df8592174437a8fc5048500260048e1a80cb01942e680e70f6d019658f841901be37c40c4817301d2141c0718b1f0c5e1d7403287f705862012032cb1f0ede037c2d6862101d2097c0328147104d03a606f8b1f083237c40c4802681bf2c7c06f865501ce1f647848b1f01be039c3ec862f0a0e1f0c3ae895b21c9039e382882a81bf18bc81687bb0c5e173c06f82c50eba141c071c0c90349037e317902d0832173c31b80df0f6a13940718fe301921fe2071c1e505921fcc7c9893f2169037e317902d03ca141c2d6830d0f75035631184290dae199a069c49f160503362d285a90d06138c0a040bd853e142205cc271016f)) (q (ReplayFast.packedGroup 6 0x6fc2f78c2710f502a610983ed0b5a3a94091808d1b7101fe13985770caa009c720807e81470e5c40a4091812e07c2041c0d1000a002a040c2110d6d01fe0d080d280fb127c7f240698fb2173c42940618cae1e4438d878f0eb6002c2d68069101622d445c8859021e046c0cf806080d30b5c0d088d711f608e44324061894213740a58ab70a3a345c68f85d301221b02028c48b0975013e30b857a809716a40024039800a18842ea8005134a02aa017c64f084e3acc1728bd71f422d2c09c402b805a3d0c2ba40238aee0b5c0d0807d17b5001640a8023053e00bc13785db0b56001412b802b004e032406280bf219a12fa015c023053e20c2002cdad0056001454a8361005f008c137802f0056001401c8dad152900e6011829f0072276c017802b000a3f2402584e501f1012e0688169026209aa01cc02f00562f3a017c023053e00ac00280d10982130c06480b302d209bc6d6844f005e34bc2fc402f887e006c00a402380560014068802f108e131c011843d0a6a37245734023880a00bc0158005108e131c011852f006e342c01c80991d4e018406482011c0500e62998d13189d008e01185db005600bc0028847098e10140118e0d0c0e2e1c025804f028a13a408c85330a4a141c05f80c901fe020401b8257024200e479884bf0c96020c05e85b303ca064481c80a91a962f94109852900a201a453e8801147d01a61c784d515d100e620280370056001401784c71c3a01a2011c04b019200e4202802b000a00bc26388470986167c30685fb193a20b45c38001036a008a034c65104ae01fa025c02b000a00bc2638405009601a42d280b7098101a6025802b000a00bc263884704ae34bc22784bb09863cb42cf82e8809700ac002802f098e37d442340398056001401784c7108e37d42a8402f805a1012015c02b0b3600ac12b864f01cd00ae00280d1005e15cc2d285db0052006c21f802a805f16ac14f868300d21b3c284402b81a205a47a18d330e3e34bc2298b84802b10fc006c0e9013e2542002c01500960034002832f1c6e095c01c8be2800b0cbc0028e3704ae0344015900b00f209847fa829a805700141978e3704ae0344015807904c20df47e5402b865e3cbc1c0854d005d003600a832f1c6e095c01580bb001a11e42db402b802a00ac2c287ac8057005402580d7065e00aa025c0a300290036805807701b90016002800d0aba012c0ec830e801b0014197802b001a3d7c05c859d0836342205cc54f005f030c17d4005865e0014051802f0055028e19782570172028c6d783828173004c0078559159a05ec82285aa8147166c67d404b801e0cbc1c0837f1bca10a469d4005865e38dc002807307020dfc02581910365012e0598257005602d4289851e800b012c12b82bf065e00e405885dd00320644002820680970cbc71b825703a200ac05a862d12ba1d342b58956805700e400c40158096005419d801104ae005c015895f06723b1c1c2807700f206a43d280670c9616ac13788208057012c19d8339066e004400a801704ae0344051806712be3b1c3258ce9070a09842d5810115e600a4340802a8147095c14380668097012c12b80b900e6028a05cc04b017204a414f8e3701da0bbc1fa83fb021a2b2425f410d86fa119c2d58cfd0bb6257426140ed80960344094826104ae028e114837e809702e40928129050a0a0c14f8257025601bc03b813502860bc4025837f18b203b429d8c49062610a44ed826f0fca276c0688c4d2026028c5518a97154a1444086412b817204a41428e3704ae04ac0998d53090904ce218812b8172049409480d1053e1ae41bf823b1c2a01e403982f9025605b4076826f1cae04c6013843e8257034429d868902ca13a429c41299c6e095c094837f070601dc2c885851fdd04a671b8257025211c4233829b02560e0403c8c968253049405c829f01a204c4094837d0b5618cc01485db218a03b461b801b087d04c60258073025304a41c0412b84ae11c47ee85951f3504a612b8c5708f216447cd4125825238dc12b82a918e6049462b41298b220aa205cce3704ae04a409582570b5602e41c1412b9c6e095c341859f191e0e0c2388467209104a662b85850b2226444a58ebd027e11e406e402585ea283c012410398aa040c555412780462d4c57941258c4e10c40c3412183f238b208fc3f104522f8208ec8bb0eca1da43b787ab17bd046e27885e51871043e26e814909e61462069c2a5000102a63278f0b03d60062047c25701ee2c5c06280bf03a20cf40878a151d8a4052045c2590be9017e70e8a3280b707543b88afe80433b3c80f8e2d17ad001e05580c90042069402d8007106a3c8449b89c71d76127c06987870f0a1e4433684190e8a1bf438d84410c32187478f8567036231c2003c0210c4202ac10c809f0ac2017c00386d111b9017e02f8345093a197402d87910e360694581866d0b3218840558219013e023c08f862101560b5c6a3808b01523c7a047c11b11c1017e02d80210c4202ac10c809f138624d402f8d6b011d017e250893511be18844fb85ef0f4e247c4b5405b834a008410c809f0caa126c09289930c4202ac10c88cd123a26242ec863d0c0a0b7c2cc86570c322c0c4ca87870cda106438484e51382077c3688567158a253c0c4865b0405008610c805b023a017c4d08121013e) (ReplayFast.packedGroup 6 0xe627389d30966006a004c00d05fe02940554007801a002431080070ec202aa004c04f001a002484b8834801300e402788070012224c165863719f21e4438d856120ca1c4402e896a809f002400d838919f201ac03e804f0f7501f601c880480d7003484b8828809f0b2c3c8871b0f1e1d6c24e814b16c2145c182830707be04bc040400999f21e1c20c8009031237c44178039001200340ca8191104a33e470e804f00c31e1461480f509da37ac03087f68057095c015404f84ae265c64988090057194401580bf215d00260068027007233e43c3874504ae031405f8009034a01f441282150886108481881a519f21e1c3a28215088a0d1c22184250c3a185430c84211f7a1394384804f00d61fda027ccf90f1a1da43c384191012266c32890af133a37c455085e30316013a035d02f120e13b40728b83104d00e60b9868b001a09142ee829d1ede406c1888115016500460088017066e0cfc01c895f09790106767901f00d500a667c87910e3634547698cc8801b003410c85610052027c345801b1d9e407c14e84171eb6341c812801509da37ec167877d052100a6006868b04321584767901f053a3d6c8128e2d005217540ee85e1020a351c1678290805323a4006821919f21e1c20c8df103123b3a00ac29d0d1a2fe47268f82801b0244020800d0a0e027c45f8041001a141c2b0809f00521954041885d002a3b2a041c041001a141c67c87910e36027c83287cc8083006c04180c90122026c58f80290ac218bc758875d034a105c020808f117d020e04d808319f21e4438d878d0dce2c7c20c809f09d2006c12b841700823e4c0c789271c86345c11b81b9059e05140ce8e0910ae284c5a48f9a81371a6404f87d0808313a43448b5519f21e1c20c88cd1f262672006c0410019023e169808e801b02440148561013e234c3fe800d1d9502460488007013e026c05080bb11c502b612f80ac8177069412f84dd10c202b606f80c1018e194433f40a18ec600a464a409b8ac200a404d809d9d62325204dc091061a33e43c38419004e42ec773409180821db402084e920520242020c041085602ac2b080270312414c3278cf90f0e106400d882d06ae1d62020ccf90f0e106401381890fa217445d18041100e403c7e0808d8b42006a020c027031233e43c384190ad22e8c014862f068a1d7440a85a11f8100a605690e5011a095c04d80c5017e027413780290032028469282870082257c049855b0b790106046809d01420a1c05f809b0caa010412081f0814337dc046404191f22872014c2570036158400b8041014238ec15c8275037603bc5a5841103e200a41b18097030a0a5c70885b68143010400b801b0ac20bc414180e103e20c34014848d012e10441b1803906ea1d0a04ec0c5011a095c3368561080a06240cd817b02ea38b475f82c1105a0b3c3278de5063a3af423c8c2e811b1884055808b011a22ba04dc0c921c9025620b801a811f41bc64a8dfb028a13643d1408d84e602ac041c00709d240a4310407188561a3427080d121aa032c2598ea100e213ec0ad80a080e3005c038828880fb139407b8b171e261bcc85581cd011e13e40af8ded05dd01b633981cf09a5018607b84e503aa1b4415e806d0ac62c9a01cca95078e205200dc005003500be12f802e8057189c8414029812e0ef40148109012e0ec42468def01b2168410a8689198e01c404d809d083a19dc4984029812e12341d880290862025a014c651050218b200dc0390036066404185d70a9e1c140688655102a00a411685730192166c2ed8061005617ec3068c45054a05a40008b87087a0f4c0da81268057034440a82a50056211a030c573102a24840d3808916a60de412c8af3045217ec2fe826f1b5a025473d4029817a023404180390e0a03442b08655102a00a42cd85db045a18dc67c807d00021e4438d80bb2022018205dc655007200a438280bd19f21e4438d85db017502f60688039011a020c2cd822d123a274400040bb916621b47798936811b19543384039804600e4003402381a2008c03fc07f0fd9008e064802301a220545d4865d0f0a30a400587ed101a3a1403f82c9058617843ec80f30fed008e06888151752195432e87910e361e1461482a5001616b43f68f41101a01fc6448c9b1ce60c0c1f682131eca02342ea89a50d7e130c01185e88173211c40a40b785a60b0c61282af04aa1a42035c29d0e8e0b94327806a816b001412640b1868a2052057c5810afe19ec56c4047858a011a00fc2450d16177400f40a99d9e064480f80b1123602bc3a380a8816302bc0588eb3015102be14e901f016a15540ff80af03cd02d614e8427175e417c17582ed1d9e064480f8257000a257c05b80b50d1609145ae84131e8e2994737823f062e02ec6b840b7a03e3b3c0c8825712be0a742138baf20be0bac1768005016e02e44928a990d16091408984131e8e39bc11f83170177400c26b40b99d9e064480f801904ae277205bc2ed1d9e407c0c8825712be42a2059c29d000a406c11382cf05da351c2098f3481530a7411e811280bb009c27e819504ae01745578aff059e351c2f080fb1195017602e8cf880ff09cc03f80ab133101fe03f82d704e602ac005863d0cb2351c6fd87870f22178438d80a90606210c42482cb1b1622aa054c709015208dc43188ab0f4e))) (q (q (ReplayFast.packedGroup 6 0x26b2012c25901a200142e4800704b2009405a86610126167c2188b46804b09641388047004a1cac01d80411bb90096023802501a2001408b80011b5a24cc02781b514fa028c00c8a7f1dbe0fc4003859f00aa0e12027ca6f00362eda012c25904e2034400280250205013622881068077001c2d48453000e19d406a803a808f169400340438b52001a020cfaf000d00fe06680068077138c22a403980ee01cc18f4035803a001a017c38906dd00ae1b4881480530dac40a4027871e2052011c395102900861cc8814803f00fc40a401b8736205200cc38d102900561ce881480230db440a400d853e14c2001c0990005002e161806280130e9c08f4007906200343828019002a141c005800d0012001c00d8969004219743c387450022007c5cc88408023023400380150a0e006c4b4865d00220084005800d001206540c8806112aa26ec6498f85101200ac4914021800e20da00ac0270042001c01180150d1626ca013c00d001602340038eb700bd008e006800b1c3a1e146148009001a004400587fd05a637ac6a384ed0bc2031484080f48043002c00680090bb2376200fc5d91bb213940ef89c1158a01b2006c00d003e001c49c800d011a001c5068021001a00440058009000e3adc7c287910e3617548088b2912a90086006801f00220234003827b11fd007e0058053000e007c00889490012175400d8cf90f0e002c31789a5034a13f43ae401f8022002c004868b00f5006e064800a8023004400580090116006600482e10015004600580090022076421b874c8023097c65e800b803200440598011212e009c00881910032095c005800900b6009c13780110032095c004801b06ca246200dc0110032095c046801b13c2079a00dc7050032095c00386551b5e16e40b4895115d9004600a8cf90f221c6c003801b001a004432088e511323bcc4cc401b8012175400c801b053a2b4c27185a704d20066006800700fe00647b480190012007c12c800b2076016a00fc01f000e1ffc0038f850fd9007e003808d10a1006627e8007002a33e43c38ed9192a22a43ec80070c5e3e9c3e04015a1320022008c0070069002e0628195004d002600680090032005404e40098022002c2148009000e3b6423084a70075002e00d8011002a00240138d070382025c00a80110012009c812800b09da35b482a80370c6a38b432b8aab0f0a0b3c34f400b802a002400880271a0e409475880970032001c317800b19f21e2482a8037159238b46b183d700e601dc02180fd17ae2aac12582870d2e24cc2598ed880170044564800b002a002400880271a0e40947588019000e0f5c03b80fd00e207ca00cc011002a0024003865511da231c00d8cf900821e14013801918521b5403880cb115238b455582cf19221d2c2768ac91d32007c08582cd114d007e2548488802300240118015002200840d28007003e22b4431804719f221ec3c3878504b21dbc6148bdf011a22aa00fc1a5000e18bc0148cf90f0e007c3ae4029834a001c64a88ed059a096448088b7023a023447f4023802a3ac2010c5df0035004600a8009000e00440118eb10041008e47688c7005e1d1a010c0970e26001c496401f91da00844634011801200540038011114223c44968c948023001c0118097128a195c3c68769003e0044456401f800e137c3ec82cd00d2325200ac00710a6425c00380651409004643888bb061100260088e1d003e001c004814502c225244b88ecb133100260088d510052007c00a8095000e25c40048998802b3874078801b053a105c00a84f91e4d00a600f801104ca002a00fccf90f0a30a43c3876f002213a470d89b10b96001c07b80190016097c00d85a1105a2f7c429401984ba05ca008c0290bba0044594800a802300a41688019002200a400381730ffe1774003801f00ca26f200fccf90f221c6c3c28c290f0e1c2407f8cc9122e37ac68a83ed0a1e3d940a68231046a080c0df80b6803300443fe80e3000e18dc0b989a9199e26ca008c0c9005217740c88039009e01342728195067a095c6ec80070caa004400c87bd1d061e746028651097a271403c83ff0c1632742c5885a80330cc40bf4011805217746ec8609005217740c88039009e013400f8195067a095c32a8d510032004474184ed000e203481787f6809f32c40f1897c809b001c064896880730d3c0054029819200a467c8787061a001c31781a5216a1d72014c00700d100362d3801a80131a2416180290b96023a003c007019202ac006800901522012004c007001a00e400482d31a8e1784840801b00ae259400d4009800e003486f80070ac2195400682ff010a00244b68cf90f1e1d6c3fe84ef092e2d8406488768073002417f8cf90f0a30a43c38419000e158432a800d010a00e402c8a01141231ec4ba40398012003401c89750bba1a2404a8028807333e43c3841900b2001a004c007001a437c00482ff0016001c2b08655001a021401c804d095a37ea026c0070ac2195400682ff010a002c01c809719f21e3c3ad878708320b3c6e9804d1be2062407b8026809b280450484ef16c2360444e403984be33e43c3876f079200e416782b9037e2a74417403999f21e1c20c800700b228043a58a088013001c00685d903aa002412f8c3315fe0b3c6a385e121022ae42e286270072097c056804d00b5) (ReplayFast.packedGroup 5 0x94c0d082d70bca179c31f845700ae15fc3b5871b060634a41824057819e001c01483671bbd01560d08007005218fc381869d0ed21ebc7a78e5b06ce13b400684310901014631f87810dfe39da017c00700520b5c2f2863f084218740d08e7704f2321c381870109da048c3b487171e9e0c0c1b3832d08be401c2408ccd005e0082000c27f0001001e0038000809b00240164013801201cc00b8041070201bc00980010042001c06d8dde80370024012802d0036014c600401b801200940268035181e006c547403580a202c401a8fde80a700d43f04051806a148a003c661000d013e3418006809b00d417a404b806a2012022c035101900ee01a880e806f00d43f14005800a21ba018c03500121f82014c0070cca0002013c68f00521a4a010c0b50001007601d803f0f5a3dca006c001008602d2004c04b000d00160038009106a00140068007006a12ba004c007006a201c0a582cb009616a40128523060a1c5c38087e9000e167c4fb82dd12d50006003804b000e16a4003859f005a00246d68a7b004e06b4000801d17a60084018401d801200b46d68a7b006e2f5400e803f004e06b457189c8806f009c0d68001005a00246d68a7b01d600c60188bd8803b1eb47ba801d17a500c63068044804f001c01385a9005b034401282f4804f001c00480431b5a009c000821f0062167c72040279b5a00240ce80451392001c0048dad14f601e403a85a50b3e2b143068d0717b20e040758bd4803b00845ec4009800e0074003804b0fc200b40034005800e16a40048035000a00943f04009806a0022011c023004e2a2c00d8c06804f00640138a908047300c544802317f90026003800500120bd4016c5a9004900260038005006e3644342802d18ca010c02684b504da001c32f8a7b020e2f4c013802117aa00245ec404d800e199c3238a7b17b6008c00d8bd50f5a2f4a002c0070d0a323c25c8004805b00dc003859f1c82000402285a9005900de0038685006e12e470c4037800e167c01b40418b3e001a01bc00501a231543f080d11b5a001462a82f512822722018ca7b16a206dc5da4025800e167c0038dad004a199412c82710cc600c40648041006e01342b88678809b001c01282590cca09c432f804d0cc62d345aa8d2f1a0e0c3405c8d91070500de01b811109d231ac74384ba8083001c0128665006202fc064800501a209642e482710cbe198c3168c53188e15b46428067169a387426280508063001c12c80250cca09c401b865f0cc603440028041009e18b46728087169a31e42278030809f189c22489ac8083001c12c866504e200dc32f86630ae215b433c862d088e)) (q (ReplayFast.packedGroup 4 0x6a006c00306b5002e0018934800f00040d082d71d0a15bc3d4861b1e3100162a38fa4800700fc00640018086011c0048001000600f40148021004a00b401f805306b6008a001c577008617842f1800300121fbc5a980290baa007c2e086270c52156c0538c5900ee32ba000c0430aee000c0048001008e00a400e87e9005201243f6802d004a0074058805306b62a22000c0431b5a011c00480030bc61fbc00480030fda010c0008009000e00a4001818f0f9215dc2f090810356008401f8fc70e9a00142f880b1152500060008043001215dc7208007005236b40108025005a00fc7e380471d922a4c01a80228003002400185e3008636b40038029008e15dc52e800b14ae06bc0d581ad0002004400c800f0302004c03a8a5514b20c5401f8946803f0e1482e8038801729442bc8a568007012c2f3800305ae18fc5129011034208dc38b86e50e021d9c73b827704a2094c0968c23037a02bc0c68043003e00ac013400380060b0c02180250fed000e02385e10bc600bc02180250fee010c0128021034200a416b85770016093c671823104f21bfc38084ed0e121c5c7bc81bf0006240404485d51d02170a001c273008600b46d68021007e013c01485dd040a1844751835b0066000c011402f805e068416b805504ee0034318854700a2) (ReplayFast.packedGroup 2 0x4300060094004804700820014022803b0fee000401b4005804a00c2001c041000500060008004800720b40018009000e002a001c82d004a00240298047001a01346d68009001e02c454480290046300c00a80030c1a0aa45e08017036a06ac5c0400f800e00243f640038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26873 : (runProg 6 (evenMask 217) (s26873,get4 s26873 0) p26873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h38 h63 h64 h74 h76 h84 h90 h94 h102 h109 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4005 u12 12) u38 38) u76 76) u102 102)
  have u67 := (R (R (R (R Z4006 u12 12) u38 38) u76 76) u102 102)
  have u5 := (R (R (R (R Z4007 u12 12) u38 38) u76 76) u102 102)
  have u69 := (R (R (R (R Z4008 u12 12) u38 38) u76 76) u102 102)
  have u20 := (R (R (R (R (R Z4757 u12 12) u38 38) u76 76) u84 84) u102 102)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s26873 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4822 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1121,(R (R Z5721 u38 38) u102 102),Z1121,Z1121⟩,⟨Z2024,Z7771,Z2024,Z2024⟩,(R u120 Z2914 120)⟩,⟨⟨(R u7 Z336 7),Z4979,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1370,(R Z6842 u28 28),Z1370,Z1370⟩,Z2236,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z654,Z5299,Z654,Z654⟩,⟨Z1614,Z7364,Z1614,Z1614⟩,(R u109 Z2438 109),Z3575⟩,⟨⟨(R u65 Z853 65),Z5568,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1814 u67 67),Z7597,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R Z2638 u52 52),Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4845 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1163 71),Z5774,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z7839,Z2083,Z2083⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z368 71),Z5015,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1427,Z6873,Z1427,Z1427⟩,Z2259,Z3351⟩,⟨⟨(R u7 Z713 7),Z5434,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1658 u94 94),(R Z7448 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2482,Z3633⟩,⟨⟨(R u20 Z926 20),Z5608,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1846,(R Z7633 u28 28),Z1846,Z1846⟩,(R u120 (R u116 Z2698 116) 120),Z3878⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4870 u12 12) u76 76),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u120 Z1217 120),Z6758,(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2157,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u74 Z473 74),Z5225,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R Z1499 u125 125),(R Z6993 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2293 u76 76),Z3390⟩,⟨⟨(R u71 Z749 71),Z5468,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,Z7495,Z1706,Z1706⟩,Z2505,Z3696⟩,⟨⟨Z1032,Z5648,Z1032,Z1032⟩,⟨Z1862,Z7697,Z1862,Z1862⟩,(R Z2766 u125 125),(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z4926 u38 38) u102 102),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u121 Z1276 121),Z6810,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2202,(R u116 Z3106 116)⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z5259 u38 38) u102 102),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u63 Z1572 63),(R Z7217 u28 28),(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u126 (R u109 Z2377 109) 126),Z3475⟩,⟨⟨Z800,Z5523,Z800,Z800⟩,⟨Z1762,Z7561,Z1762,Z1762⟩,Z2560,Z3776⟩,⟨⟨(R Z1074 u69 69),Z5676,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1987 7),(R Z7743 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2825,(R (R Z4799 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4829 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1128 u94 94),(R (R Z5734 u38 38) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2053 u38 38) u56 56),Z7782,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R u120 (R u116 Z2921 116) 120)⟩,⟨⟨(R u7 Z340 7),Z4984,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1376,Z6848,Z1376,Z1376⟩,Z2240,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R Z678 u10 10),Z5308,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1637,Z7387,Z1637,Z1637⟩,Z2455,Z3591⟩,⟨⟨Z864,(R (R Z5587 u38 38) u102 102),Z864,Z864⟩,⟨Z1818,Z7606,Z1818,Z1818⟩,(R u116 Z2645 116),Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4852 u12 12) u38 38) u76 76) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1171 71),Z5784,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2112 121),(R u121 Z2962 121)⟩,⟨⟨(R u1 Z398 1),Z5036,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z6911,Z1461,Z1461⟩,Z2270,Z3359⟩,⟨⟨(R u7 Z720 7),Z5441,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1668 1),Z7456,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2488,Z3644⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5613,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u116 Z1850 116),(R Z7646 u28 28),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u120 (R u116 Z2709 116) 120),Z3883⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4883 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u120 Z1228 120),Z6786,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u74 Z2166 74),(R u121 Z3047 121)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z5233,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u62 Z1515 62),Z7003,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u109 Z2332 109),Z3427⟩,⟨⟨Z762,Z5489,Z762,Z762⟩,⟨(R Z1734 u38 38),(R Z7512 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u57 Z2512 57),Z3712⟩,⟨⟨(R Z1047 u5 5),(R (R Z5657 u38 38) u102 102),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z1871,Z7708,Z1871,Z1871⟩,(R Z2771 u125 125),(R (R Z4769 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4952,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u90 Z1316 90),Z6814,(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2219,(R u62 Z3189 62)⟩,⟨⟨(R (R Z621 u5 5) u45 45),(R (R Z5264 u38 38) u102 102),(R (R Z621 u5 5) u45 45),(R (R Z621 u5 5) u45 45)⟩,⟨Z1582,(R Z7249 u28 28),Z1582,Z1582⟩,(R u126 Z2390 126),Z3517⟩,⟨⟨(R Z807 u76 76),Z5530,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1768,(R Z7578 u28 28),Z1768,Z1768⟩,(R Z2586 u52 52),Z3789⟩,⟨⟨Z1079,Z5689,Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z7749 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2848 u56 56),(R (R Z4803 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4834 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),(R (R Z5741 u38 38) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2061,Z7788,Z2061,Z2061⟩,(R u120 Z2928 120)⟩,⟨⟨(R u7 Z344 7),Z4995,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1388,Z6852,Z1388,Z1388⟩,Z2244,Z3320⟩,⟨⟨(R u74 Z685 74),Z5421,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1642,Z7418,Z1642,Z1642⟩,Z2463,Z3613⟩,⟨⟨(R u90 Z895 90),Z5596,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1823,Z7613,Z1823,Z1823⟩,(R u116 Z2649 116),Z3864⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R (R (R Z4857 u12 12) u38 38) u76 76) u102 102),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1182,Z5807,Z1182,Z1182⟩,(R u121 (R u109 Z2121 109) 121),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5209,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1484,Z6953,Z1484,Z1484⟩,Z2276,Z3376⟩,⟨⟨(R u71 Z733 71),Z5447,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),Z7464,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2495,Z3661⟩,⟨⟨(R u20 Z971 20),Z5623,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u116 Z1854 116),Z7673,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2735,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4889 u12 12) u76 76),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u57 Z1250 57),Z6793,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u74 Z2177 74),(R u121 Z3060 121)⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5238,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1554,Z7023,Z1554,Z1554⟩,(R (R u109 Z2344 109) u125 125),Z3445⟩,⟨⟨(R Z780 u12 12),Z5511,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1746,(R Z7522 u28 28),Z1746,Z1746⟩,(R u121 Z2541 121),Z3729⟩,⟨⟨Z1054,Z5663,Z1054,Z1054⟩,⟨(R u109 Z1908 109),Z7729,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u62 Z2790 62),(R (R (R (R Z4773 u12 12) u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4960,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6831,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,Z2224,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u109 Z629 109),Z5273,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1591,Z7294,Z1591,Z1591⟩,(R u63 Z2409 63),Z3524⟩,⟨⟨(R u1 Z817 1),(R (R Z5536 u38 38) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1788 u3 3),(R Z7588 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u116 Z2599 116),Z3805⟩,⟨⟨Z1101,Z5698,Z1101,Z1101⟩,⟨(R u71 Z2010 71),(R Z7754 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u120 Z2858 120),(R (R Z4811 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4840 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1145 7),Z5754,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2074,Z7812,Z2074,Z2074⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z5006 u38 38) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1392,Z6864,Z1392,Z1392⟩,Z2250,Z3333⟩,⟨⟨(R Z702 u94 94),Z5427,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1653 u94 94),(R Z7444 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R Z2477 u64 64),Z3617⟩,⟨⟨(R u90 Z910 90),(R (R Z5602 u38 38) u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1831,Z7622,Z1831,Z1831⟩,Z2665,Z3874⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4863 u12 12) u76 76),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u20 Z1199 20),Z5858,(R u20 Z1199 20),(R u20 Z1199 20)⟩,(R u121 (R u109 Z2128 109) 121),(R u57 Z3020 57)⟩,⟨⟨(R u65 Z427 65),Z5217,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6976,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2285,Z3384⟩,⟨⟨(R u71 Z742 71),(R (R Z5458 u38 38) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),Z7478,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2501,Z3689⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5636,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u116 Z1858 116),(R Z7690 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R Z2744 u61 61),(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,Z4922,Z287,Z287⟩,⟨(R u121 (R u90 Z1268 90) 121),Z6800,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2194,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨Z538,Z5243,Z538,Z538⟩,⟨(R u63 Z1562 63),Z7182,(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2348,Z3469⟩,⟨⟨Z788,Z5517,Z788,Z788⟩,⟨Z1758,Z7542,Z1758,Z1758⟩,(R u121 Z2548 121),Z3756⟩,⟨⟨Z1067,Z5670,Z1067,Z1067⟩,⟨Z1977,(R Z7736 u28 28),Z1977,Z1977⟩,(R u126 Z2807 126),(R (R Z4778 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4972,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),Z6835,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2230,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u109 Z641 109),Z5292,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1603 u127 127),Z7326,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u109 Z2429 109),Z3546⟩,⟨⟨(R u65 Z845 65),Z5544,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,(R Z7592 u28 28),Z1802,Z1802⟩,Z2632,Z3824⟩,⟨⟨Z1109,(R (R Z5713 u38 38) u102 102),Z1109,Z1109⟩,⟨(R u71 Z2019 71),(R Z7759 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u120 (R u116 Z2909 116) 120),(R (R Z4816 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4826 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1124 u94 94),(R (R Z5723 u38 38) u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2030,Z7772,Z2030,Z2030⟩,(R u120 (R u116 Z2916 116) 120)⟩,⟨⟨(R u7 Z337 7),(R (R Z4980 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,(R Z6843 u28 28),Z1372,Z1372⟩,Z2237,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨Z656,Z5301,Z656,Z656⟩,⟨(R (R Z1628 u28 28) u64 64),Z7371,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u109 Z2440 109),Z3577⟩,⟨⟨(R u65 Z854 65),Z5572,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u67 67),Z7599,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u116 Z2640 116),Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4847 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1165 71),Z5775,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u57 Z2086 57),(R u121 Z2956 121)⟩,⟨⟨(R u71 Z369 71),Z5016,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u90 Z1433 90),Z6874,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R Z2264 u12 12),Z3352⟩,⟨⟨(R u7 Z714 7),Z5437,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z7449 u28 28),Z1659,Z1659⟩,Z2484,Z3635⟩,⟨⟨(R Z943 u3 3),Z5610,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u116 Z1847 116),Z7637,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u116 Z2700 116),Z3880⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4871 u12 12) u76 76),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1222,Z6773,Z1222,Z1222⟩,(R Z2159 u10 10),(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z5226,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u62 Z1504 62),(R Z6994 u28 28),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R Z2294 u76 76),Z3422⟩,⟨⟨(R u71 Z751 71),Z5471,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z7497,Z1712,Z1712⟩,Z2506,Z3706⟩,⟨⟨Z1041,(R (R Z5653 u38 38) u102 102),Z1041,Z1041⟩,⟨(R u116 Z1863 116),Z7699,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R Z2767 u125 125),(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z4931,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u121 Z1277 121),Z6811,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2207,(R u116 Z3114 116)⟩,⟨⟨(R Z545 u67 67),(R (R Z5261 u38 38) u102 102),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1574,Z7221,Z1574,Z1574⟩,(R u126 (R u109 Z2380 109) 126),Z3501⟩,⟨⟨Z804,Z5525,Z804,Z804⟩,⟨(R Z1763 u102 102),Z7563,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2581 u52 52),Z3778⟩,⟨⟨(R Z1075 u69 69),Z5678,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1990 7),(R Z7744 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 Z2836 63),(R (R Z4800 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4831 u12 12) u76 76),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1129,(R (R Z5736 u38 38) u102 102),Z1129,Z1129⟩,⟨(R (R Z2054 u38 38) u56 56),Z7783,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R u120 (R u116 Z2922 116) 120)⟩,⟨⟨(R u7 Z341 7),Z4985,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1379,Z6849,Z1379,Z1379⟩,Z2241,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u74 Z679 74),Z5418,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1638,Z7405,Z1638,Z1638⟩,Z2458,Z3593⟩,⟨⟨(R u20 Z868 20),Z5588,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1819,Z7607,Z1819,Z1819⟩,(R u116 Z2646 116),Z3861⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R (R (R Z4853 u12 12) u38 38) u76 76) u102 102),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u71 Z1172 71),Z5796,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 (R u109 Z2115 109) 121),(R u121 Z2963 121)⟩,⟨⟨(R u1 Z401 1),Z5042,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1469 u61 61),Z6926,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2271,Z3372⟩,⟨⟨(R u7 Z722 7),(R (R Z5443 u38 38) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z7458,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2489,Z3645⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5615,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1851,(R Z7648 u28 28),Z1851,Z1851⟩,(R u116 (R Z2716 u84 84) 116),Z3884⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4884 u12 12) u76 76),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R Z1229 u84 84),Z6787,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u74 Z2169 74),(R u121 Z3048 121)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z5235,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R u62 Z1516 62),Z7010,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u109 Z2334 109),Z3430⟩,⟨⟨Z774,Z5492,Z774,Z774⟩,⟨(R Z1735 u38 38),Z7515,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z2518 57),Z3713⟩,⟨⟨(R Z1049 u5 5),(R (R Z5658 u38 38) u102 102),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R (R (R Z1893 u5 5) u38 38) u45 45),Z7713,(R (R (R Z1893 u5 5) u38 38) u45 45),(R (R (R Z1893 u5 5) u38 38) u45 45)⟩,Z2772,(R (R Z4770 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4953,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z6819 u28 28),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,Z2220,(R u62 Z3191 62)⟩,⟨⟨(R (R Z623 u5 5) u45 45),(R (R Z5266 u38 38) u102 102),(R (R Z623 u5 5) u45 45),(R (R Z623 u5 5) u45 45)⟩,⟨Z1584,(R Z7251 u28 28),Z1584,Z1584⟩,(R u126 Z2393 126),Z3519⟩,⟨⟨Z808,(R (R Z5532 u38 38) u102 102),Z808,Z808⟩,⟨Z1770,Z7581,Z1770,Z1770⟩,(R u116 Z2589 116),Z3792⟩,⟨⟨Z1082,Z5691,Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R Z7750 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u120 Z2852 120),(R (R Z4804 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4836 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1139 7),(R (R Z5743 u38 38) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2062 120),Z7798,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z361 71),(R (R Z5002 u38 38) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1389,Z6856,Z1389,Z1389⟩,Z2245,Z3323⟩,⟨⟨(R u74 Z689 74),Z5422,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1649,Z7428,Z1649,Z1649⟩,Z2467,Z3614⟩,⟨⟨(R u90 Z899 90),(R (R Z5598 u38 38) u102 102),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1825,Z7618,Z1825,Z1825⟩,Z2651,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4859 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1183 20),Z5838,(R u20 Z1183 20),(R u20 Z1183 20)⟩,(R u121 Z2123 121),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z5211 u38 38) u102 102),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1485,Z6955,Z1485,Z1485⟩,Z2279,Z3378⟩,⟨⟨(R u71 Z736 71),Z5452,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),Z7469,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2497,Z3663⟩,⟨⟨(R u20 Z973 20),Z5632,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1855,Z7684,Z1855,Z1855⟩,(R Z2740 u61 61),(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R Z4890 u12 12) u76 76),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R u57 Z1251 57),(R Z6796 u28 28),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u74 Z2180 74),(R Z3069 u127 127)⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z5240,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u63 Z1557 63),Z7026,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R (R u109 Z2345 109) u125 125),Z3446⟩,⟨⟨Z782,Z5512,Z782,Z782⟩,⟨Z1752,(R Z7525 u28 28),Z1752,Z1752⟩,(R u121 Z2542 121),Z3732⟩,⟨⟨Z1056,Z5665,Z1056,Z1056⟩,⟨(R u109 Z1911 109),(R Z7733 u28 28),(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R (R Z2795 u38 38) u56 56),(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4966,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,Z6832,Z1341,Z1341⟩,Z2225,(R u126 Z3201 126)⟩,⟨⟨Z631,Z5275,Z631,Z631⟩,⟨Z1600,Z7301,Z1600,Z1600⟩,(R u63 Z2411 63),Z3525⟩,⟨⟨(R u1 Z823 1),(R (R Z5537 u38 38) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1793,(R Z7589 u28 28),Z1793,Z1793⟩,(R u116 Z2602 116),Z3806⟩,⟨⟨Z1102,(R (R Z5710 u38 38) u102 102),Z1102,Z1102⟩,⟨(R u71 Z2012 71),(R Z7755 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z2877 u127 127),(R (R Z4813 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4842 u12 12) u76 76),Z35,Z35⟩,⟨(R u7 Z1146 7),Z5755,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2075 120),Z7814,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z365 71),(R (R Z5007 u38 38) u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1393,Z6865,Z1393,Z1393⟩,Z2253,Z3337⟩,⟨⟨Z705,Z5431,Z705,Z705⟩,⟨(R Z1654 u94 94),(R Z7445 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R Z2478 u64 64),Z3619⟩,⟨⟨(R Z913 u84 84),(R (R Z5603 u38 38) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1833,Z7623,Z1833,Z1833⟩,(R u120 (R u116 Z2693 116) 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4864 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1206 u56 56),(R Z6721 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2136,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z428 65),Z5222,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6978,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2290 u76 76),Z3385⟩,⟨⟨(R u71 Z745 71),(R (R Z5460 u38 38) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z7479,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2502,Z3690⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5638,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1859,(R Z7691 u28 28),Z1859,Z1859⟩,Z2757,(R (R (R (R Z4740 u12 12) u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨Z290,Z4923,Z290,Z290⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6801,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2196,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5245,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1564,Z7189,Z1564,Z1564⟩,(R u62 Z2360 62),Z3470⟩,⟨⟨Z794,Z5519,Z794,Z794⟩,⟨(R Z1759 u102 102),Z7552,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u121 Z2550 121),Z3762⟩,⟨⟨(R Z1070 u69 69),Z5673,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1981 7),(R Z7737 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z4779 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4973,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1364 u28 28),(R Z6839 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2232,(R u63 Z3231 63)⟩,⟨⟨(R u109 Z644 109),Z5293,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1604 u127 127),Z7337,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u109 Z2431 109),Z3550⟩,⟨⟨(R u65 Z847 65),Z5546,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,(R Z7593 u28 28),Z1805,Z1805⟩,(R Z2634 u52 52),Z3825⟩,⟨⟨Z1114,(R (R Z5715 u38 38) u102 102),Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R Z7765 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z4817 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z4827 u12 12) u38 38) u76 76) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1126 u94 94),(R (R Z5732 u38 38) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2035,Z7776,Z2035,Z2035⟩,(R u120 (R u116 Z2917 116) 120)⟩,⟨⟨(R u7 Z338 7),Z4981,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,(R Z6844 u28 28),Z1373,Z1373⟩,Z2238,(R u126 Z3302 126)⟩,⟨⟨Z667,Z5303,Z667,Z667⟩,⟨(R (R Z1629 u28 28) u64 64),Z7377,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R Z2452 u127 127),Z3579⟩,⟨⟨(R u65 Z856 65),Z5573,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1816 u67 67),Z7601,(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u116 Z2642 116),Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z4849 u12 12) u38 38) u76 76) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1167 71),Z5777,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u57 Z2093 57),(R u121 Z2957 121)⟩,⟨⟨(R u71 Z370 71),Z5017,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6878,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R Z2267 u12 12),Z3353⟩,⟨⟨(R u7 Z716 7),Z5438,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z7450 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2485,Z3641⟩,⟨⟨Z958,Z5611,Z958,Z958⟩,⟨Z1848,Z7639,Z1848,Z1848⟩,(R u120 (R u116 Z2703 116) 120),Z3881⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4872 u12 12) u76 76),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u120 Z1223 120),(R Z6783 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R Z2162 u10 10),(R u57 Z3033 57)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z5229,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u62 Z1509 62),(R Z6995 u28 28),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u109 Z2325 109),Z3424⟩,⟨⟨Z758,Z5475,Z758,Z758⟩,⟨Z1726,Z7506,Z1726,Z1726⟩,Z2507,Z3708⟩,⟨⟨(R Z1044 u5 5),(R (R Z5654 u38 38) u102 102),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u116 Z1864 116),Z7701,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R Z2769 u125 125),(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z4932,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u121 Z1279 121),Z6812,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2210,(R u116 Z3117 116)⟩,⟨⟨Z599,(R (R Z5262 u38 38) u102 102),Z599,Z599⟩,⟨Z1580,Z7232,Z1580,Z1580⟩,(R u126 (R u109 Z2384 109) 126),Z3510⟩,⟨⟨(R Z805 u76 76),Z5526,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1764 u102 102),(R Z7568 u28 28),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R Z2582 u52 52),Z3786⟩,⟨⟨Z1076,Z5687,Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z7747 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 Z2842 63),(R (R Z4801 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4832 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1132 7),(R (R Z5738 u38 38) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u56 56),Z7784,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u120 (R u116 Z2923 116) 120)⟩,⟨⟨(R u7 Z342 7),Z4986,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,Z6850,Z1384,Z1384⟩,Z2242,(R u126 Z3306 126)⟩,⟨⟨Z682,Z5419,Z682,Z682⟩,⟨Z1639,(R Z7413 u28 28),Z1639,Z1639⟩,Z2459,Z3608⟩,⟨⟨(R u20 Z876 20),Z5589,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1820,Z7608,Z1820,Z1820⟩,(R u116 Z2647 116),Z3862⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z4854 u12 12) u38 38) u76 76) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1174 71),Z5800,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2117 121),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z405 1),Z5043,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1470 u61 61),(R Z6936 u28 28),(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2273,Z3373⟩,⟨⟨(R u7 Z723 7),Z5444,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1674 1),Z7461,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2491,Z3647⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5618,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u116 Z1852 116),Z7654,(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2719,Z3885⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4885 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1235,Z6788,Z1235,Z1235⟩,(R u74 Z2171 74),(R u121 Z3058 121)⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z5236 u38 38) u102 102),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u62 Z1520 62),Z7016,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u109 Z2336 109),Z3441⟩,⟨⟨Z778,Z5509,Z778,Z778⟩,⟨Z1740,Z7516,Z1740,Z1740⟩,(R u121 Z2535 121),Z3722⟩,⟨⟨Z1051,(R (R Z5659 u38 38) u102 102),Z1051,Z1051⟩,⟨(R (R Z1894 u5 5) u38 38),Z7723,(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,(R u62 Z2777 62),(R (R Z4771 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4955 u38 38) u102 102),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z6823,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,Z2222,(R u62 Z3192 62)⟩,⟨⟨(R (R Z625 u5 5) u45 45),Z5271,(R (R Z625 u5 5) u45 45),(R (R Z625 u5 5) u45 45)⟩,⟨Z1585,(R Z7253 u28 28),Z1585,Z1585⟩,Z2401,Z3521⟩,⟨⟨(R Z809 u76 76),(R (R Z5533 u38 38) u102 102),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1773,Z7582,Z1773,Z1773⟩,(R u116 Z2590 116),Z3801⟩,⟨⟨Z1088,Z5694,Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R Z7751 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u120 Z2854 120),(R (R Z4807 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4838 u12 12) u38 38) u76 76) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1141 7),(R (R Z5745 u38 38) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2064 120),Z7799,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z362 71),(R (R Z5003 u38 38) u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1390,Z6858,Z1390,Z1390⟩,Z2247,Z3326⟩,⟨⟨(R u74 Z691 74),Z5425,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1650,(R Z7434 u28 28),Z1650,Z1650⟩,Z2472,Z3615⟩,⟨⟨(R u90 Z907 90),(R (R Z5599 u38 38) u102 102),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1827,Z7619,Z1827,Z1827⟩,Z2655,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4861 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1187 20),Z5841,(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R u121 Z2125 121),Z3018⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5215,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1487,(R Z6961 u28 28),Z1487,Z1487⟩,Z2280,Z3380⟩,⟨⟨(R u71 Z739 71),(R (R Z5454 u38 38) u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),Z7470,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2498,Z3665⟩,⟨⟨(R u20 Z976 20),Z5633,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u116 Z1856 116),(R Z7688 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R Z2741 u61 61),(R (R Z4737 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z4896 u12 12) u76 76),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R u57 Z1254 57),Z6798,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R Z2183 u122 122),Z3071⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z5241,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1558,Z7033,Z1558,Z1558⟩,(R (R u109 Z2346 109) u125 125),Z3447⟩,⟨⟨(R Z783 u12 12),Z5515,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1753,Z7533,Z1753,Z1753⟩,(R u121 Z2544 121),Z3750⟩,⟨⟨Z1058,Z5666,Z1058,Z1058⟩,⟨(R u109 Z1914 109),(R Z7734 u28 28),(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u126 (R u120 Z2800 120) 126),(R (R Z4775 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4967,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,Z6833,Z1358,Z1358⟩,Z2226,(R u126 Z3202 126)⟩,⟨⟨(R u109 Z632 109),Z5279,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1601 u127 127),Z7314,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R Z2423 u45 45),Z3528⟩,⟨⟨(R u65 Z840 65),(R (R Z5538 u38 38) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1796,(R Z7590 u28 28),Z1796,Z1796⟩,(R Z2611 u122 122),Z3817⟩,⟨⟨Z1103,(R (R Z5711 u38 38) u102 102),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R Z7756 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u120 (R u116 Z2905 116) 120),(R (R Z4814 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4843 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),Z5759,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2076 120),Z7823,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z5008 u38 38) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1421 90),Z6869,(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2254,Z3339⟩,⟨⟨(R u7 Z707 7),(R (R Z5432 u38 38) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1655 u94 94),(R Z7446 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R Z2480 u64 64),Z3620⟩,⟨⟨Z917,(R (R Z5604 u38 38) u102 102),Z917,Z917⟩,⟨Z1836,Z7627,Z1836,Z1836⟩,(R u116 Z2695 116),Z3876⟩⟩,⟨⟨⟨Z141,(R (R Z4866 u12 12) u76 76),Z141,Z141⟩,⟨Z1210,Z6725,Z1210,Z1210⟩,Z2141,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z430 65),Z5223,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6986,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2291 u76 76),Z3386⟩,⟨⟨(R u71 Z746 71),(R (R Z5462 u38 38) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R Z7491 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2503,Z3691⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5639,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u116 Z1860 116),(R Z7693 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2758,(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4924,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6802,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2198,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5247 u38 38) u102 102),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u63 Z1566 63),Z7196,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u62 Z2364 62),Z3471⟩,⟨⟨Z798,(R (R Z5521 u38 38) u102 102),Z798,Z798⟩,⟨(R Z1760 u102 102),Z7556,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u121 Z2551 121),Z3763⟩,⟨⟨(R Z1072 u69 69),Z5674,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1984 7),(R Z7741 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z4780 u12 12) u76 76)⟩⟩,⟨⟨⟨Z334,Z4974,Z334,Z334⟩,⟨(R Z1366 u28 28),(R Z6840 u28 28),(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2233,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z646 u69 69),Z5296,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1605 u127 127),Z7347,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2432,Z3572⟩,⟨⟨(R u65 Z849 65),Z5552,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,(R Z7594 u28 28),Z1808,Z1808⟩,(R Z2635 u52 52),Z3830⟩,⟨⟨Z1115,(R (R Z5718 u38 38) u102 102),Z1115,Z1115⟩,⟨(R u71 Z2022 71),Z7769,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4819 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4828 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1127 u94 94),(R (R Z5733 u38 38) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2052 u38 38),Z7778,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u120 Z2920 120)⟩,⟨⟨(R u7 Z339 7),Z4982,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1374,(R Z6847 u28 28),Z1374,Z1374⟩,Z2239,(R u126 Z3303 126)⟩,⟨⟨(R Z675 u10 10),Z5305,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R (R Z1632 u28 28) u64 64),Z7383,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2454,Z3589⟩,⟨⟨Z859,Z5577,Z859,Z859⟩,⟨(R Z1817 u67 67),Z7605,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u116 Z2644 116),Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z4850 u12 12) u38 38) u76 76) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1169 71),Z5781,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2105 u45 45),(R u121 Z2961 121)⟩,⟨⟨Z387,Z5023,Z387,Z387⟩,⟨Z1447,Z6880,Z1447,Z1447⟩,Z2269,Z3355⟩,⟨⟨(R u7 Z719 7),Z5439,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z7455,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2487,Z3642⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5612,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1849,(R Z7645 u28 28),Z1849,Z1849⟩,(R u120 (R u116 Z2704 116) 120),Z3882⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4874 u12 12) u76 76),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u120 Z1224 120),Z6785,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2163,(R u121 Z3046 121)⟩,⟨⟨(R u74 Z484 74),Z5230,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u62 Z1510 62),(R Z6997 u28 28),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u109 Z2330 109),Z3425⟩,⟨⟨Z761,Z5477,Z761,Z761⟩,⟨Z1732,Z7508,Z1732,Z1732⟩,(R u57 Z2509 57),Z3710⟩,⟨⟨(R Z1046 u5 5),(R (R Z5656 u38 38) u102 102),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1866,Z7707,Z1866,Z1866⟩,(R Z2770 u125 125),(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4935,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1280 121),Z6813,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2217,(R Z3120 u122 122)⟩,⟨⟨(R Z620 u5 5),(R (R Z5263 u38 38) u102 102),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1581,Z7242,Z1581,Z1581⟩,(R u126 Z2386 126),Z3512⟩,⟨⟨(R Z806 u76 76),Z5528,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1765,Z7572,Z1765,Z1765⟩,(R Z2584 u52 52),Z3787⟩,⟨⟨Z1077,Z5688,Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R Z7748 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u63 Z2843 63),(R (R (R (R Z4802 u12 12) u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4833 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),(R (R Z5739 u38 38) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2056 u38 38) u56 56),Z7787,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,(R u120 Z2924 120)⟩,⟨⟨(R u7 Z343 7),(R (R Z4991 u38 38) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1387,Z6851,Z1387,Z1387⟩,Z2243,Z3319⟩,⟨⟨(R u74 Z683 74),(R (R Z5420 u38 38) u102 102),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1640,Z7417,Z1640,Z1640⟩,Z2461,Z3610⟩,⟨⟨(R u20 Z877 20),Z5591,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1822,Z7612,Z1822,Z1822⟩,(R u116 Z2648 116),Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4855 u12 12) u38 38) u76 76) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1175 71),Z5805,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2119 121),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5208,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1471 u61 61),Z6940,(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2274,Z3375⟩,⟨⟨(R u7 Z725 7),Z5445,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z7463,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2493,Z3651⟩,⟨⟨(R Z969 u67 67),Z5619,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1853,Z7661,Z1853,Z1853⟩,Z2723,Z3886⟩⟩,⟨⟨⟨Z247,(R (R Z4887 u12 12) u76 76),Z247,Z247⟩,⟨(R u57 Z1248 57),Z6789,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u74 Z2175 74),(R u121 Z3059 121)⟩,⟨⟨Z493,Z5237,Z493,Z493⟩,⟨Z1553,Z7022,Z1553,Z1553⟩,(R (R u109 Z2342 109) u125 125),Z3443⟩,⟨⟨(R Z779 u12 12),(R (R Z5510 u38 38) u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1741,Z7518,Z1741,Z1741⟩,(R u121 Z2538 121),Z3725⟩,⟨⟨Z1053,(R (R Z5661 u38 38) u102 102),Z1053,Z1053⟩,⟨(R (R (R Z1895 u5 5) u38 38) u45 45),Z7727,(R (R (R Z1895 u5 5) u38 38) u45 45),(R (R (R Z1895 u5 5) u38 38) u45 45)⟩,(R u62 Z2781 62),(R (R Z4772 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4956,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z6829 u28 28),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,Z2223,(R u62 Z3193 62)⟩,⟨⟨Z628,Z5272,Z628,Z628⟩,⟨Z1590,Z7259,Z1590,Z1590⟩,(R u63 Z2407 63),Z3522⟩,⟨⟨(R Z810 u76 76),(R (R Z5535 u38 38) u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1787 u3 3),Z7584,(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2596,Z3803⟩,⟨⟨Z1098,Z5696,Z1098,Z1098⟩,⟨(R u71 Z2007 71),(R Z7753 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u120 Z2855 120),(R (R Z4809 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4839 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1143 7),(R (R Z5748 u38 38) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2073 120),Z7808,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z363 71),(R (R Z5005 u38 38) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1391,Z6859,Z1391,Z1391⟩,Z2248,Z3327⟩,⟨⟨(R u74 Z696 74),Z5426,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1652,Z7438,Z1652,Z1652⟩,(R Z2475 u64 64),Z3616⟩,⟨⟨(R u90 Z908 90),(R (R Z5601 u38 38) u102 102),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1829,Z7620,Z1829,Z1829⟩,Z2656,Z3873⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4862 u12 12) u76 76),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u20 Z1193 20),Z5855,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u121 (R u109 Z2126 109) 121),(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u65 Z424 65),Z5216,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1490,Z6965,Z1490,Z1490⟩,Z2282,Z3382⟩,⟨⟨(R u71 Z740 71),(R (R Z5457 u38 38) u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),Z7474,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2500,Z3670⟩,⟨⟨(R u20 Z982 20),Z5634,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1857,(R Z7689 u28 28),Z1857,Z1857⟩,(R Z2743 u61 61),(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),(R (R Z4899 u12 12) u76 76),(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6799,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2189,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z535,Z5242,Z535,Z535⟩,⟨(R u63 Z1560 63),Z7175,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R (R u109 Z2347 109) u125 125),Z3452⟩,⟨⟨Z787,Z5516,Z787,Z787⟩,⟨Z1754,Z7535,Z1754,Z1754⟩,(R u121 Z2547 121),Z3754⟩,⟨⟨Z1060,Z5668,Z1060,Z1060⟩,⟨(R (R Z1920 u69 69) u102 102),(R Z7735 u28 28),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,(R u126 Z2803 126),(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z4968 u38 38) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1362 u28 28),Z6834,(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2228,(R u126 Z3207 126)⟩,⟨⟨(R u109 Z635 109),Z5283,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1602 u127 127),(R Z7322 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u109 Z2428 109),Z3531⟩,⟨⟨(R u65 Z843 65),Z5542,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,(R Z7591 u28 28),Z1799,Z1799⟩,Z2613,Z3823⟩,⟨⟨Z1108,(R (R Z5712 u38 38) u102 102),Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R Z7758 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u120 Z2908 120),(R (R (R (R Z4815 u12 12) u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4844 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1161 71),Z5772,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u102 102),Z7837,(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z367 71),(R (R Z5010 u38 38) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1424 90),Z6871,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2256,Z3341⟩,⟨⟨(R u7 Z710 7),Z5433,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1656 u94 94),(R Z7447 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2481,Z3632⟩,⟨⟨(R u20 Z924 20),(R (R Z5606 u38 38) u102 102),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1845,Z7629,Z1845,Z1845⟩,(R u120 (R u116 Z2697 116) 120),Z3877⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4869 u12 12) u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u120 Z1212 120),(R Z6754 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2147,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z5224 u38 38) u102 102),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6988,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2292 u76 76),Z3388⟩,⟨⟨(R u71 Z748 71),Z5466,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z7494,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2504,Z3692⟩,⟨⟨Z1023,Z5641,Z1023,Z1023⟩,⟨(R u116 Z1861 116),(R Z7696 u28 28),(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z2761,(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z4925,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u121 Z1274 121),(R Z6808 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2200,(R u116 Z3105 116)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5258 u38 38) u102 102),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u63 Z1571 63),Z7209,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u62 Z2367 62),Z3472⟩,⟨⟨Z799,Z5522,Z799,Z799⟩,⟨(R Z1761 u102 102),Z7557,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2556,Z3775⟩,⟨⟨(R Z1073 u69 69),Z5675,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1986 7),(R Z7742 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2816 126),(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4977,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,(R Z6841 u28 28),Z1369,Z1369⟩,Z2234,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z652,Z5298,Z652,Z652⟩,⟨Z1606,(R Z7356 u28 28),Z1606,Z1606⟩,Z2434,Z3574⟩,⟨⟨(R u65 Z851 65),Z5567,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u67 67),(R Z7596 u28 28),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R Z2637 u52 52),Z3833⟩,⟨⟨Z1118,(R (R Z5719 u38 38) u102 102),Z1118,Z1118⟩,⟨(R u71 Z2023 71),Z7770,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u120 Z2913 120),(R (R Z4820 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26873 ok26873)
