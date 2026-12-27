import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s40245 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227925) (lf 6494001592850987663380) (lf 155653)) (node (lf 11208532131) (lf 112159514853452) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 1117024657037197352) (lf 15235342531) (lf 15235342531)) (node (lf 1008927827197264028) (lf 8855355999663247949896) (lf 1008927827197264028) (lf 1008927827197264028))) (node (node (lf 614411) (lf 3178833) (lf 1044946174291296278) (lf 614411)) (node (lf 8633913991695816810634) (lf 1053968765970890854) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 128106595147973) (lf 8855473077860397006892) (lf 128106595147973) (lf 128106595147973)) (node (lf 1062977070778040516) (lf 1026938369496236116) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 7674638256168252833928) (lf 3473789) (lf 1044926384021225508) (lf 7674638256168252833928)) (node (lf 132504104607917) (lf 918839887569453120) (lf 132504104607917) (lf 132504104607917)) (node (lf 5436465227) (lf 8855419040162426601526) (lf 5436465227) (lf 5436465227)) (node (lf 15906726093) (lf 9150666049822886068324) (lf 15906726093) (lf 15906726093))) (node (node (lf 120407060603027) (lf 1008906381149601846) (lf 8781541988576371720240) (lf 120407060603027)) (node (lf 34638576050203) (lf 1008900880973791272) (lf 34638576050203) (lf 34638576050203)) (node (lf 14698569875) (lf 8634112156672061128762) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 828759097586614280) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1204363) (lf 3195173) (lf 1044949472692011028) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 123151745449995) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 8633913990591875072044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610245099679) (lf 9150548940839411433544) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 112710479093893) (lf 3318163) (lf 7305676349792728727578) (lf 112710479093893)) (node (lf 11068316686594672459788) (lf 112160655638568) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 50033081294923) (lf 7379562420672666271798) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407277777095) (lf 1035953265466703956) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1220629) (lf 10470088788) (lf 7674638259462424887334) (lf 1220629)) (node (lf 1466531) (lf 1035937875927810120) (lf 1466531) (lf 1466531)) (node (lf 16040714443) (lf 864793388674187322) (lf 16040714443) (lf 16040714443)) (node (lf 13503516619794991923246) (lf 101166479269930) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 88521223348365) (lf 981886982408585274) (lf 936859785516154954) (lf 88521223348365)) (node (lf 4362575917) (lf 102260219002920) (lf 4362575917) (lf 4362575917)) (node (lf 122060220809414) (lf 918839882737614912) (lf 122060220809414) (lf 122060220809414)) (node (lf 2040040) (lf 7674737322161552801800) (lf 2040040) (lf 2040040)))) (node (node (node (lf 4630814725) (lf 3309873) (lf 6494001593950499291158) (lf 4630814725)) (node (lf 127005875298467) (lf 1008923973604081750) (lf 127005875298467) (lf 127005875298467)) (node (lf 98530627489893313900199942) (lf 8412616112101741101100) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025212065) (lf 8634112164368642523208) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1695889) (lf 3391851) (lf 8191291202118238208026) (lf 1695889)) (node (lf 3288719399) (lf 981879287236476972) (lf 3288719399) (lf 3288719399)) (node (lf 8634058124478159274122) (lf 8412616117599299239990) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789404873) (lf 8486511197877514797142) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 84023517546408279781031942) (lf 9060384808) (lf 7674755353052736733222) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 128653330301012) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912858317001) (lf 918836584202731578) (lf 114912858317001) (lf 114912858317001)) (node (lf 1974385) (lf 5903624711100845686792) (lf 1974385) (lf 1974385))) (node (node (lf 6375596055) (lf 963875882433953856) (lf 1044949475913236548) (lf 6375596055)) (node (lf 12819325103) (lf 1008916274136809512) (lf 12819325103) (lf 12819325103)) (node (lf 52232909905947) (lf 1116998268757901376) (lf 52232909905947) (lf 52232909905947)) (node (lf 15973728446) (lf 7674539165976971395084) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 581639) (lf 3473729) (lf 936849887629803542) (lf 581639)) (node (lf 58827831894059) (lf 1117012563684425818) (lf 58827831894059) (lf 58827831894059)) (node (lf 8486430125394151096454) (lf 8265105209906579554348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789603) (lf 8486484170782192386124) (lf 15369789603) (lf 15369789603))) (node (node (lf 2214731785) (lf 3473779) (lf 7453367399271520305184) (lf 2214731785)) (node (lf 16040452263) (lf 1053942378832674870) (lf 16040452263) (lf 16040452263)) (node (lf 112713566560397) (lf 1026920777310175286) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355992209000575352874) (lf 9150612001129799385178) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 12416458889) (lf 94567328809004) (lf 7674737340853250474026) (lf 12416458889)) (node (lf 855784546461073558) (lf 1035951070067343456) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8855446076609906966728) (lf 8634040099078023069754) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367919587504) (lf 7305631303900850290696) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 123705863954589) (lf 109960491597896) (lf 8781587038866296668234) (lf 123705863954589)) (node (lf 106115288670369) (lf 136347495596072) (lf 106115288670369) (lf 106115288670369)) (node (lf 999920078253801626) (lf 9150593972437638709312) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260681) (lf 7453250294686092181516) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548875) (lf 3211543) (lf 1044928581970771988) (lf 548875)) (node (lf 11476983971) (lf 1008918473160097803) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 7527091331768779194412) (lf 1613893) (lf 1613893)) (node (lf 12913153249393756520478) (lf 1008916274136907848) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 1663115) (lf 3293521) (lf 8781587010278994346006) (lf 1663115)) (node (lf 26941055131685) (lf 1117019160754192486) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 9150666019036560490540) (lf 128106595147913) (lf 128106595147913)) (node (lf 1062977070777794724) (lf 1117010363385823316) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1812127763) (lf 102263909990407) (lf 882806693040783396) (lf 1812127763)) (node (lf 1080969475564880044) (lf 1008911880117026880) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5302214727) (lf 8634085132875273601078) (lf 5302214727) (lf 5302214727)) (node (lf 16175177901) (lf 9150666053121420951658) (lf 16175177901) (lf 16175177901))) (node (node (lf 120409073868947) (lf 1053942375476805639) (lf 8781587024572645507120) (lf 120409073868947)) (node (lf 94905178124558541550600218) (lf 900819985864507432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820741) (lf 9150639005135377612858) (lf 6241820741) (lf 6241820741)) (node (lf 15168323762) (lf 882806691161735176) (lf 15168323762) (lf 15168323762)))) (node (node (node (lf 1597587) (lf 3457321) (lf 1044919786011836438) (lf 1597587)) (node (lf 15369281699) (lf 126452897726548) (lf 15369281699) (lf 15369281699)) (node (lf 125907840344261) (lf 7527136367765052981292) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038111) (lf 8634058121173113978952) (lf 14967038111) (lf 14967038111))) (node (node (lf 7527046280383705464964) (lf 3375461) (lf 7674638252865355120666) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 123155772080168) (lf 130303739125925) (lf 130303739125925)) (node (lf 120410416455883) (lf 8043645207327418089526) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143526567) (lf 1053968763756265556) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 151738241949700) (lf 119857237549146) (lf 891813892429758502) (lf 151738241949700)) (node (lf 12282388627) (lf 112160655704140) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092566125297862) (lf 8855301948771138011194) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090799) (lf 882802292242808880) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 990879889489084556) (lf 1026922978950807610) (lf 130857454469230) (lf 990879889489084556)) (node (lf 35738356211743) (lf 1080966172666970152) (lf 35738356211743) (lf 35738356211743)) (node (lf 999917328870719638) (lf 8412634137495366893632) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007723) (lf 1044949471886704648) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13221568645) (lf 3522871) (lf 1044928582104989718) (lf 13221568645)) (node (lf 1035927981061849222) (lf 1117010364392734806) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768159698950) (lf 918828887621337132) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709958095008) (lf 9150639012831959007304) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1302663) (lf 3285391) (lf 7305658338692754096160) (lf 1302663)) (node (lf 4228243499) (lf 1053936881274535980) (lf 4228243499) (lf 4228243499)) (node (lf 42336231399437) (lf 9150485880549023481910) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803273) (lf 9150611998930776129622) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12282224791) (lf 123154362794024) (lf 828759099868315690) (lf 12282224791)) (node (lf 11437512780695877238806) (lf 1008923974744932438) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 132505178595529) (lf 8855355991966666555450) (lf 132505178595529) (lf 132505178595529)) (node (lf 1657386792661942320) (lf 7674512142180183867400) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14966595743) (lf 1008911878976176192) (lf 7674755370644922777670) (lf 14966595743)) (node (lf 7084410014100092207262) (lf 1080973869248479272) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 104576584825608357357961242) (lf 8634040102376557953088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227907) (lf 7305631306099873546252) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1630343) (lf 3342661) (lf 1044939577221431318) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 1026943869671735392) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1646665) (lf 8412697176895033917484) (lf 1646665) (lf 1646665)) (node (lf 15772442819) (lf 8412724216084984234060) (lf 15772442819) (lf 15772442819))) (node (node (lf 5436088337) (lf 3375481) (lf 8781532972581023940640) (lf 5436088337)) (node (lf 35737416605737) (lf 900822190525055034) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724033677) (lf 1116992771199762486) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900137643) (lf 9150639022727563657306) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 101165137297544) (lf 1080958477897957420) (lf 1044949474168406058) (lf 101165137297544)) (node (lf 12953526455) (lf 1053967667600113764) (lf 12953526455) (lf 12953526455)) (node (lf 8855446076609906933904) (lf 8412697184591615311930) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958563) (lf 828752500516749320) (lf 958563) (lf 958563))) (node (node (lf 15100813469) (lf 981894675969933323) (lf 1071984268622544976) (lf 15100813469)) (node (lf 106115624206496) (lf 1008926169741606952) (lf 106115624206496) (lf 106115624206496)) (node (lf 6510321755) (lf 9150611986836148224064) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 1044931879968833548) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3326231) (lf 891813891221798932) (lf 1106053)) (node (lf 15235113123) (lf 1117004866834595916) (lf 15235113123) (lf 15235113123)) (node (lf 46734412161093) (lf 8264961094718503436332) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025195679) (lf 1080973869248577608) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 9887797105876965343236) (lf 3473749) (lf 7010483408616565243930) (lf 9887797105876965343236)) (node (lf 24741897609229) (lf 1117021359777448042) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035209) (lf 837769591886659638) (lf 128107132035209) (lf 128107132035209)) (node (lf 61029808136231) (lf 1053962166686400596) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12013707411) (lf 94568470110252) (lf 7674737337554715590692) (lf 12013707411)) (node (lf 1466419) (lf 1080969474155085888) (lf 1466419) (lf 1466419)) (node (lf 7449731143) (lf 9150611981338590085174) (lf 7449731143) (lf 7449731143)) (node (lf 8855504637150434525356) (lf 792714906532446228) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 8043618171440365453450) (lf 1080963975187660854) (lf 127556101013566) (lf 8043618171440365453450)) (node (lf 105015911211163) (lf 981884780365135912) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376054855) (lf 7896107289032050409536) (lf 6376054855) (lf 6376054855)) (node (lf 8121147495) (lf 127555697967112) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1409359877) (lf 3260715) (lf 7231844335302459260950) (lf 1409359877)) (node (lf 15369281669) (lf 131950724382804) (lf 15369281669) (lf 15369281669)) (node (lf 1026932878649893058) (lf 8633941012189639344172) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6510338081) (lf 8486511190180933402696) (lf 6510338081) (lf 6510338081))) (node (node (lf 385041) (lf 3506533) (lf 7674728324857902694426) (lf 385041)) (node (lf 130303739076749) (lf 136349911810088) (lf 130303739076749) (lf 130303739076749)) (node (lf 129207314784459) (lf 8633941017687197483062) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071984270166999206) (lf 1117021358502264916) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1286293) (lf 123155772432480) (lf 1071957877524906022) (lf 1286293)) (node (lf 12416606357) (lf 1053954473460580428) (lf 12416606357) (lf 12416606357)) (node (lf 62127843418185) (lf 7896107285733515526202) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194319) (lf 114361558327376) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214846491) (lf 1116994971229945914) (lf 1044949475510583358) (lf 2214846491)) (node (lf 106115691405471) (lf 963875879145439272) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510272585) (lf 9150503900445091135552) (lf 6510272585) (lf 6510272585)) (node (lf 761917) (lf 7231799293808627335180) (lf 761917) (lf 761917)))) (node (node (node (lf 11074183301) (lf 3473723) (lf 7231916392896497319958) (lf 11074183301)) (node (lf 22542605918217) (lf 1008926169741606923) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211393167559) (lf 981879282807242796) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859683) (lf 1008918473160163404) (lf 1859683) (lf 1859683))) (node (node (lf 1695903) (lf 3408241) (lf 7305703374689027883040) (lf 1695903)) (node (lf 11879702699) (lf 864791194482769974) (lf 11879702699) (lf 11879702699)) (node (lf 12249052440094493458444) (lf 8265060179407863906358) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1117020816129425608) (lf 9150639020528540401750) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10134659209) (lf 131950724382760) (lf 7453277332776530870314) (lf 10134659209)) (node (lf 105015777091751) (lf 1080981568782991446) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912724066449) (lf 1008908577555513402) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192074449) (lf 5903633718300100444168) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12819095703) (lf 1116998269764829248) (lf 8191291226307494019142) (lf 12819095703)) (node (lf 1441187619047702576) (lf 1026932871938015272) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 122610379350219) (lf 8412697187890150195264) (lf 122610379350219) (lf 122610379350219)) (node (lf 3350935) (lf 8781370831999322030092) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9731907717) (lf 3260743) (lf 7674728322658879438870) (lf 9731907717)) (node (lf 129204227498147) (lf 1117015860944044039) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436416071) (lf 9150566939844758159404) (lf 5436416071) (lf 5436416071)) (node (lf 1603345245797105732) (lf 9150611993433217990732) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 11879456909) (lf 3473785) (lf 7674755349754201849888) (lf 11879456909)) (node (lf 62126769446953) (lf 981886983817871418) (lf 62126769446953) (lf 62126769446953)) (node (lf 130305886822541) (lf 8486466144289054965814) (lf 130305886822541) (lf 130305886822541)) (node (lf 129207851638955) (lf 8855464099248444571744) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 50031738740763) (lf 837769595577647158) (lf 936849889374634032) (lf 50031738740763)) (node (lf 16711688377) (lf 1117019161895043174) (lf 16711688377) (lf 16711688377)) (node (lf 6107603027) (lf 9150566947541339553850) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 6494001586253917896712) (lf 974931) (lf 974931))) (node (node (lf 12953329809) (lf 1026930672914726919) (lf 12953329809) (lf 12953329809)) (node (lf 5033730115) (lf 1053965465221333032) (lf 5033730115) (lf 5033730115)) (node (lf 6510321741) (lf 9150666030031676768320) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 1044942875085275148) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 7674737328758622568468) (lf 1597573)) (node (lf 55528357404707) (lf 119855827861588) (lf 55528357404707) (lf 55528357404707)) (node (lf 46734412128261) (lf 7379535393577343860780) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101321423) (lf 8412679177889687191624) (lf 15101321423) (lf 15101321423))) (node (node (lf 95118293082253) (lf 3440987) (lf 8781370839695903424538) (lf 95118293082253)) (node (lf 33538393350157) (lf 100066027552808) (lf 33538393350157) (lf 33538393350157)) (node (lf 1044945627757707400) (lf 8486340043499488362550) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13208400242012120989734) (lf 1035951066443415636) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 14161207443) (lf 105563586388032) (lf 7231889380094826070054) (lf 14161207443)) (node (lf 3959840803) (lf 963880281889751112) (lf 3959840803) (lf 3959840803)) (node (lf 14966989007) (lf 9150639002936354357302) (lf 14966989007) (lf 14966989007)) (node (lf 62129856929839) (lf 792724801734443046) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 121506840682651) (lf 900822189384204346) (lf 127556503666756) (lf 121506840682651)) (node (lf 104466155389082) (lf 1053942375476805672) (lf 104466155389082) (lf 104466155389082)) (node (lf 122609976631495) (lf 8486403099391829803072) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798647) (lf 7453367386077380771848) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2483134469) (lf 3440941) (lf 1044923084546768918) (lf 2483134469)) (node (lf 56628003282983) (lf 981902375839809622) (lf 56628003282983) (lf 56628003282983)) (node (lf 1026932878448541828) (lf 900814489111822380) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332555735073) (lf 8486529204579442917448) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1187979) (lf 3424615) (lf 7674737332057157451802) (lf 1187979)) (node (lf 1062944631225090188) (lf 900814493943660588) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8043708269824413548682) (lf 900819986669961270) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132506789404901) (lf 8634058128869695373398) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 47832447049751) (lf 136349911933048) (lf 1044942876830105638) (lf 47832447049751)) (node (lf 12349489300) (lf 119857237147732) (lf 12349489300) (lf 12349489300)) (node (lf 62128917192721) (lf 8486403096093294919738) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943791) (lf 7231754255613330292744) (lf 16040943791) (lf 16040943791))) (node (node (lf 2080595991) (lf 105558753935367) (lf 1044943978355015748) (lf 2080595991)) (node (lf 12953575599) (lf 918844280247222312) (lf 12953575599) (lf 12953575599)) (node (lf 8120967253) (lf 1026926274868314176) (lf 8120967253) (lf 8120967253)) (node (lf 16040845503) (lf 1044917586317459468) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1105927) (lf 3350935) (lf 8191147084731138834454) (lf 1105927)) (node (lf 1333088032240467976) (lf 1053962168901124186) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 127007486173379) (lf 1053936877918912556) (lf 127007486173379) (lf 127007486173379)) (node (lf 7181459523) (lf 8265105227498765598796) (lf 7181459523) (lf 7181459523))) (node (node (lf 1140957193) (lf 3539313) (lf 127555698163744) (lf 1140957193)) (node (lf 11745452199) (lf 963870386285101110) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323595) (lf 9150503894947532996662) (lf 130306155323595) (lf 130306155323595)) (node (lf 61030076801099) (lf 8634085152666482901082) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 12416376969) (lf 918828891312324652) (lf 936849888971980842) (lf 12416376969)) (node (lf 855785096552530086) (lf 1053962170041974874) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 132506252353737) (lf 1080966172667183162) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 7674521149379438624776) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1297071879269629968) (lf 918844284475113544) (lf 8781650087062056714310) (lf 1297071879269629968)) (node (lf 1441187618913386528) (lf 123151745450024) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122610245001371) (lf 8412724209487914467392) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 1044926382410612748) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138699) (lf 3244363) (lf 7674737329858134196246) (lf 1138699)) (node (lf 129205167055019) (lf 1035953267949748324) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535120437257) (lf 8855446056262632734764) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474425509) (lf 9150639015030982262860) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 14026940553) (lf 3375485) (lf 8781587015776552484896) (lf 14026940553)) (node (lf 106114751783085) (lf 1053944577855930426) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132620) (lf 8265123229802647207990) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1062978719843958954) (lf 9150639026026098540640) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 85232590957989897410068490) (lf 100064886947894) (lf 7305793455477668479024) (lf 85232590957989897410068490)) (node (lf 34638710399003) (lf 837764092583575592) (lf 34638710399003) (lf 34638710399003)) (node (lf 14698602707) (lf 8855446063959214129210) (lf 14698602707) (lf 14698602707)) (node (lf 1007667) (lf 7674593206973476683784) (lf 1007667) (lf 1007667))) (node (node (lf 8265006124671624773776) (lf 1117002666804314119) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161584323) (lf 1117018059967332392) (lf 14161584323) (lf 14161584323)) (node (lf 14832853149) (lf 8265060189303468556360) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 8191291194421656813580) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286725) (lf 3277077) (lf 7231871355800711905300) (lf 286725)) (node (lf 11476967587) (lf 981896878281670732) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 6863008545114027376684) (lf 14161633475) (lf 14161633475)) (node (lf 1826911) (lf 9150503904843137646664) (lf 1826911) (lf 1826911))) (node (node (lf 1155211) (lf 3211601) (lf 8781559988681230073878) (lf 1155211)) (node (lf 8633913990596238000266) (lf 1080990363466727526) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 110514274869385) (lf 9150620983040286703660) (lf 110514274869385) (lf 110514274869385)) (node (lf 1062977070778040484) (lf 1035945568885194836) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1204243) (lf 3506557) (lf 828759099465662500) (lf 1204243)) (node (lf 132503030833297) (lf 105563585937472) (lf 132503030833297) (lf 132503030833297)) (node (lf 5436465223) (lf 9150566945342316298294) (lf 5436465223) (lf 5436465223)) (node (lf 15906726061) (lf 8855491124144743727206) (lf 15906726061) (lf 15906726061))) (node (node (lf 120409073885339) (lf 1008906381418037302) (lf 8191264192615101841456) (lf 120409073885339)) (node (lf 32439015923739) (lf 1026915279751708712) (lf 32439015923739) (lf 32439015923739)) (node (lf 981902380672499858) (lf 8855473085556978401338) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1859795) (lf 7231916385199915925512) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1335435) (lf 3309863) (lf 5903651740395191353366) (lf 1335435)) (node (lf 10773348921001831055364) (lf 123154631229524) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 112713432342723) (lf 8855274919476792344620) (lf 112713432342723) (lf 112713432342723)) (node (lf 14967070927) (lf 8265123239698251857992) (lf 14967070927) (lf 14967070927))) (node (node (lf 112711552966797) (lf 3342687) (lf 7674611231267590848538) (lf 112711552966797)) (node (lf 97318390292645) (lf 10469670952) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979623499) (lf 7527136373262611120182) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407277777063) (lf 1053967664244621396) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 151734014066692) (lf 10470121556) (lf 1044931881713664038) (lf 151734014066692)) (node (lf 1466515) (lf 1053952274437324872) (lf 1466515) (lf 1466515)) (node (lf 14966972615) (lf 8043645209526441345082) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090855) (lf 909820591069544490) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 121506840682637) (lf 981886982677020730) (lf 127556906319946) (lf 121506840682637)) (node (lf 1564735) (lf 981886979388424232) (lf 1564735) (lf 1564735)) (node (lf 122060220809366) (lf 7896125303430559924288) (lf 122060220809366) (lf 122060220809366)) (node (lf 16712007864) (lf 8191246156226359771144) (lf 16712007864) (lf 16712007864)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 7305658333195195957270) (lf 9463472261)) (node (lf 127005875364007) (lf 1035945571099918422) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 8486403088396713525292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025113761) (lf 8855473093253559795784) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1302667) (lf 3441003) (lf 1044949473094664218) (lf 1302667)) (node (lf 4228259887) (lf 1008900885000749100) (lf 4228259887) (lf 4228259887)) (node (lf 1679437) (lf 8486403093894271664182) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 8634085150467459645526) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671546515) (lf 9328820264) (lf 1044946175365038118) (lf 10671546515)) (node (lf 11437260579116744491030) (lf 131951865233492) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709085573325) (lf 8043699252721969889338) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856716849) (lf 6124985639985762959368) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805829787) (lf 981890280943468608) (lf 8781587035567761784900) (lf 10805829787)) (node (lf 12819325087) (lf 1026930672914726952) (lf 12819325087) (lf 12819325087)) (node (lf 52232909840411) (lf 8043744292016778559552) (lf 52232909840411) (lf 52232909840411)) (node (lf 15973728446) (lf 8781343810401557757964) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 1122439) (lf 3522881) (lf 127555698081814) (lf 1122439)) (node (lf 58827831861283) (lf 1026943867054456839) (lf 58827831861283) (lf 58827831861283)) (node (lf 8486466154191170060422) (lf 8855401020266358947884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772475619) (lf 8634058123372137234508) (lf 15772475619) (lf 15772475619))) (node (node (lf 3288473609) (lf 3506547) (lf 7674728328156437577760) (lf 3288473609)) (node (lf 16040583343) (lf 1080963976596946998) (lf 16040583343) (lf 16040583343)) (node (lf 121509793849485) (lf 1035927976699134006) (lf 121509793849485) (lf 121509793849485)) (node (lf 13355992207350703931434) (lf 8634112174264247173210) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 828750302433935496) (lf 963864887317676076) (lf 1044943976610185258) (lf 828750302433935496)) (node (lf 12953526455) (lf 1053965468576858208) (lf 12953526455) (lf 12953526455)) (node (lf 8265082710607389065360) (lf 8855401027962940342330) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367919390896) (lf 7674566185375712411656) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 15100813471) (lf 963880280480464968) (lf 1044957172897398858) (lf 15100813471)) (node (lf 869299194036617376) (lf 1008923970718318632) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 990912328639266970) (lf 8486529200181396406336) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293449) (lf 828759097855049740) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286739) (lf 3227927) (lf 7010555462912068419604) (lf 286739)) (node (lf 12013854883) (lf 1008918476045942860) (lf 12013854883) (lf 12013854883)) (node (lf 42336097181763) (lf 819749695819005996) (lf 42336097181763) (lf 42336097181763)) (node (lf 12913153249393488019486) (lf 1026930672914825288) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1155085) (lf 3342673) (lf 8781650060673777647638) (lf 1155085)) (node (lf 33538393350187) (lf 1080992562489983082) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035269) (lf 7084387493895012302902) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 1008926169741606996) (lf 1892455) (lf 1892455))) (node (node (lf 5570224147) (lf 123154362793995) (lf 909828290805055524) (lf 5570224147)) (node (lf 1080961229026328720) (lf 1026926278626541632) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6375989323) (lf 8855446061760190873654) (lf 6375989323) (lf 6375989323)) (node (lf 15906676941) (lf 792708309060026376) (lf 15906676941) (lf 15906676941))) (node (node (lf 6862900449933387776138) (lf 1053942377423388726) (lf 1044957171152568368) (lf 6862900449933387776138)) (node (lf 94905178115550791936065562) (lf 918834384642424872) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5704818709) (lf 9150666026733141884986) (lf 5704818709) (lf 5704818709)) (node (lf 991349) (lf 891813890416492552) (lf 991349) (lf 991349)))) (node (node (node (lf 1597603) (lf 3522857) (lf 8781343815899115896854) (lf 1597603)) (node (lf 11611185285) (lf 128651921014868) (lf 11611185285) (lf 11611185285)) (node (lf 112713432342661) (lf 864785692092792876) (lf 112713432342661) (lf 112713432342661)) (node (lf 8265145767599913156766) (lf 8855419050058031251528) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 7527046286980775231620) (lf 3391845) (lf 1044931880908357658) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 125354795368488) (lf 97318390243469) (lf 97318390243469)) (node (lf 129206509478091) (lf 8265006136212335362102) (lf 129206509478091) (lf 129206509478091)) (node (lf 127008828350631) (lf 1080990361923141716) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10537312403) (lf 123155772080135) (lf 909828290939273254) (lf 10537312403)) (node (lf 12550824099) (lf 963882480913006668) (lf 12550824099) (lf 12550824099)) (node (lf 1712209) (lf 9150449853951027707962) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 127555160940592) (lf 16175194343) (lf 16175194343))) (node (node (lf 990878240020267148) (lf 1035930178205564986) (lf 7305793463174249873470) (lf 990878240020267148)) (node (lf 11732412989545260630046) (lf 1116994970222805032) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510272597) (lf 8486421113790339317824) (lf 6510272597) (lf 6510272597)) (node (lf 1007707) (lf 1044957168468213768) (lf 1007707) (lf 1007707)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 8781415873493153955862) (lf 10000375941)) (node (lf 1035927981531652230) (lf 1117010364661170262) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113812943986883) (lf 8265060173910305767468) (lf 113812943986883) (lf 113812943986883)) (node (lf 1013431976714698912) (lf 9150666034429723279432) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1433735) (lf 3309935) (lf 1044926383752790048) (lf 1433735)) (node (lf 7449468971) (lf 1080958479038808108) (lf 7449468971) (lf 7449468971)) (node (lf 51132458688525) (lf 918834385179476022) (lf 51132458688525) (lf 51132458688525)) (node (lf 9150666052579048063176) (lf 8855473100950141190230) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14429905047) (lf 125353654517800) (lf 7010555475006696325162) (lf 14429905047)) (node (lf 11437512784544503480342) (lf 1026938373254447190) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 132506252353743) (lf 9150503897146556252218) (lf 132506252353743) (lf 132506252353743)) (node (lf 202317723467824) (lf 8191020976244990836744) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10671579287) (lf 1026926277485690944) (lf 8191264204709729747014) (lf 10671579287)) (node (lf 1581121) (lf 1117002666804314152) (lf 1581121) (lf 1581121)) (node (lf 104576584825608357357895706) (lf 8855401031261475225664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260675) (lf 7453205258689818394636) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122313) (lf 3162439) (lf 8781505945485701529622) (lf 1122313)) (node (lf 102816082665643) (lf 1035951068658057312) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120453701) (lf 8486484153190006341676) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772442787) (lf 8634085144969901506636) (lf 15772442787) (lf 15772442787))) (node (node (lf 5436219409) (lf 3408249) (lf 7674737335355692335136) (lf 5436219409)) (node (lf 62125695672361) (lf 918836589034569786) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510062301325) (lf 8043744286519220420662) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407411962059) (lf 9150666044325327929434) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 101165808402568) (lf 1116987273641295879) (lf 855785096081817648) (lf 101165808402568)) (node (lf 136902151184567) (lf 1080989265364385892) (lf 136902151184567) (lf 136902151184567)) (node (lf 8855446076609772716176) (lf 8486484160886587736122) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958547) (lf 7231862342004387381256) (lf 958547) (lf 958547))) (node (node (lf 106113677893777) (lf 981894679258415176) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115221553312) (lf 1035947767908483112) (lf 106115221553312) (lf 106115221553312)) (node (lf 6241869909) (lf 8855473088855513284672) (lf 6241869909) (lf 6241869909)) (node (lf 3260685) (lf 936849886958714892) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138821) (lf 3162395) (lf 936849887495585812) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1117004867103031372) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 8633895976193365557292) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025162959) (lf 1117002666804412488) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 81000834017446539126980612) (lf 3490133) (lf 7305631313796454940698) (lf 81000834017446539126980612)) (node (lf 33538124898317) (lf 1117024658043895920) (lf 33538124898317) (lf 33538124898317)) (node (lf 1044949476249747652) (lf 7896044233139708969014) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13208400242012121219142) (lf 1080983764853276756) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 14161191059) (lf 100066028216374) (lf 1044949473765752868) (lf 14161191059)) (node (lf 3959873587) (lf 1116998271174115392) (lf 3959873587) (lf 3959873587)) (node (lf 7449862223) (lf 8855473083357955145782) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 127553281941524) (lf 1957999) (lf 1957999))) (node (node (lf 8043618172539877081226) (lf 1080963975456096310) (lf 1071961177267748926) (lf 8043618172539877081226)) (node (lf 102816351084699) (lf 1008906378532012072) (lf 102816351084699) (lf 102816351084699)) (node (lf 6376054807) (lf 8043681241621995257920) (lf 6376054807) (lf 6376054807)) (node (lf 8121147479) (lf 1071957875511640072) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 2483101701) (lf 3309867) (lf 7305631311597431685142) (lf 2483101701)) (node (lf 1026915284114751620) (lf 136348502523988) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 918844288368394372) (lf 8855301941074556616748) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332689952801) (lf 8634085142770878251080) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 385055) (lf 3539301) (lf 1044942876024799258) (lf 385055)) (node (lf 792728653582860428) (lf 819749700650844204) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410416439491) (lf 8855301946572114755638) (lf 120410416439491) (lf 120410416439491)) (node (lf 1044962122311188646) (lf 1117024657037197396) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1220741) (lf 125354795688036) (lf 7305793449980110340134) (lf 1220741)) (node (lf 12013838485) (lf 1080976071224852556) (lf 12013838485) (lf 12013838485)) (node (lf 62128917192781) (lf 8043681238323460374586) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 15570763899) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214846487) (lf 1116994971498381370) (lf 7453376426261984362564) (lf 2214846487)) (node (lf 12953575611) (lf 981890277923356712) (lf 12953575611) (lf 12953575611)) (node (lf 8120967255) (lf 963875879145603136) (lf 8120967255) (lf 8120967255)) (node (lf 1711434936395464764) (lf 7305586270103599759372) (lf 1711434936395464764) (lf 1711434936395464764)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 7305703369191469744150) (lf 13221666949)) (node (lf 26940786663433) (lf 1035947770123173978) (lf 26940786663433) (lf 26940786663433)) (node (lf 127007486189767) (lf 1008900880974118956) (lf 127007486189767) (lf 127007486189767)) (node (lf 6913040483) (lf 1053954470104957004) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695919) (lf 3441009) (lf 1044931881311010848) (lf 1695919)) (node (lf 11879702695) (lf 900819991501799478) (lf 11879702695) (lf 11879702695)) (node (lf 12249052438445024641036) (lf 8486421108292781178934) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1117024664621465800) (lf 9150666042126304673878) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 12416376981) (lf 136348502523944) (lf 7674638261661448142890) (lf 12416376981)) (node (lf 105015642841255) (lf 1117010365802020950) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353741) (lf 1026922976333430842) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 6493929528659879837704) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14966579351) (lf 1116998270033264704) (lf 1044949476047454278) (lf 14966579351)) (node (lf 1441187619047702560) (lf 1080976068271767592) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 122610379350171) (lf 8486484164185122619456) (lf 122610379350171) (lf 122610379350171)) (node (lf 3449251) (lf 828752500785184780) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13490004101) (lf 3293511) (lf 1044942875756363798) (lf 13490004101)) (node (lf 129205167038635) (lf 1117015861950873696) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120453641) (lf 8412724198492798189612) (lf 44535120453641) (lf 44535120453641)) (node (lf 1603345245797105700) (lf 8634112166567665778764) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 14026940557) (lf 3539321) (lf 8781559994178788212768) (lf 14026940557)) (node (lf 62126769446929) (lf 1008908581582143546) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707854109071898132676) (lf 8634040096878999814198) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1071986469458690250) (lf 9150612004428334268512) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 50031738707987) (lf 100061195714567) (lf 127555698294832) (lf 50031738707987)) (node (lf 2039993) (lf 1080992563899269226) (lf 2039993) (lf 2039993)) (node (lf 6107619411) (lf 8412724206189379584058) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 828753600028393480) (lf 974899) (lf 974899))) (node (node (lf 15100813457) (lf 1026930672914726923) (lf 15100813457) (lf 15100813457)) (node (lf 5033746499) (lf 1080987063388209192) (lf 5033746499) (lf 5033746499)) (node (lf 6241820749) (lf 918844280784126024) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 7674737324360576057356) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204359) (lf 3211553) (lf 8191246162823429537812) (lf 1204359)) (node (lf 55528357437477) (lf 119856096297044) (lf 55528357437477) (lf 55528357437477)) (node (lf 55530505150469) (lf 837764094328520748) (lf 55530505150469) (lf 55530505150469)) (node (lf 15101321375) (lf 8486466154184659615816) (lf 15101321375) (lf 15101321375))) (node (node (lf 112710479126669) (lf 3473755) (lf 828752501724708890) (lf 112710479126669)) (node (lf 33538124849165) (lf 102265050841128) (lf 33538124849165) (lf 33538124849165)) (node (lf 1044949476249747592) (lf 8633913996089433210934) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407277777123) (lf 1053965465221333076) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 12013756563) (lf 109961632899144) (lf 828759099599880230) (lf 12013756563)) (node (lf 3959840787) (lf 981894680399265864) (lf 3959840787) (lf 3959840787)) (node (lf 16040730831) (lf 9150666024534118629430) (lf 16040730831) (lf 16040730831)) (node (lf 62129856897103) (lf 792724802137096230) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 86322065875085) (lf 918836587893719098) (lf 936857586492899398) (lf 86322065875085)) (node (lf 102816283967642) (lf 1116992771199516712) (lf 102816283967642) (lf 102816283967642)) (node (lf 122609976631447) (lf 8633977051981774651456) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 7674728314962298044424) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 8781370837496880168982) (lf 4630618117)) (node (lf 56628540153895) (lf 1008923970718318599) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026932878649892996) (lf 7896107278036934131756) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6510223393) (lf 8634103157169387765832) (lf 6510223393) (lf 6510223393))) (node (node (lf 1187975) (lf 3457383) (lf 1044943975536443418) (lf 1187975)) (node (lf 1062946280693858444) (lf 918828892453175340) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8634004080183119200394) (lf 7896107283534492270646) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835916005) (lf 8855419057754612645974) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10256632915856606773254) (lf 136349911965816) (lf 7453376409769309945894) (lf 10256632915856606773254)) (node (lf 11946721428) (lf 123155772080212) (lf 11946721428) (lf 11946721428)) (node (lf 101553310987325458780586000) (lf 8633977048683239768122) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911055) (lf 7305541231908302716936) (lf 16040911055) (lf 16040911055))) (node (node (lf 4228112411) (lf 105562176651328) (lf 8781541999571487998020) (lf 4228112411)) (node (lf 12953575583) (lf 109956800512040) (lf 12953575583) (lf 12953575583)) (node (lf 8120868937) (lf 1035933474257272896) (lf 8120868937) (lf 8120868937)) (node (lf 1949918) (lf 8781325796003048243212) (lf 1949918) (lf 1949918)))) (node (node (node (lf 73735) (lf 3375425) (lf 1044931880639922198) (lf 73735)) (node (lf 1333091880732491784) (lf 1080983766396960858) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 127008023044291) (lf 1080958476085788716) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504023779) (lf 8855401037858544992332) (lf 15504023779) (lf 15504023779))) (node (node (lf 2214731789) (lf 3359091) (lf 7674701306558673305632) (lf 2214731789)) (node (lf 12819226795) (lf 981884784794615862) (lf 12819226795) (lf 12819226795)) (node (lf 114912724082829) (lf 963870381587464246) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076604459) (lf 8855446081551400173658) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805747849) (lf 94563637493767) (lf 127555698245674) (lf 10805747849)) (node (lf 855785096552530070) (lf 1080983767806247002) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 123709085524113) (lf 1116994970223018042) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507057660081) (lf 1044917586049024008) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1297089471455674384) (lf 109956800512007) (lf 1071984267951456326) (lf 1297089471455674384)) (node (lf 106115691389105) (lf 125351037141032) (lf 106115691389105) (lf 106115691389105)) (node (lf 120410684874907) (lf 8486511185782886891584) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 6494019602851450667020) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106507) (lf 3342667) (lf 1044943975268007958) (lf 106507)) (node (lf 129205167022243) (lf 1053967666459263076) (lf 129205167022243) (lf 129205167022243)) (node (lf 4899512329) (lf 9150593961442522431532) (lf 4899512329) (lf 4899512329)) (node (lf 125909316706469) (lf 9150666036628746534988) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11879587985) (lf 3391869) (lf 8781650066171335786528) (lf 11879587985)) (node (lf 132503030849709) (lf 1080966175620202554) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854107422429315212) (lf 8412697182392592056374) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071985919098699946) (lf 9150666047623862812768) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 102815008792731) (lf 963870384875814966) (lf 7674737344151785357360) (lf 102815008792731)) (node (lf 33539064487963) (lf 900814488306286632) (lf 33539064487963) (lf 33539064487963)) (node (lf 14430134467) (lf 9150593969139103825978) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 1044926382142177288) (lf 811091) (lf 811091))) (node (node (lf 2617548835) (lf 1117002667811340360) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 1117019159478976552) (lf 15235326147) (lf 15235326147)) (node (lf 15101305037) (lf 8412634141893413404744) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 1044949472155140108) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 548869) (lf 3326229) (lf 7305658332095684329492) (lf 548869)) (node (lf 12013838499) (lf 1008918473160097799) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 7084369473998944649260) (lf 15235375299) (lf 15235375299)) (node (lf 53332690034775) (lf 963880277192114248) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1269899) (lf 3244369) (lf 8191291199919214952470) (lf 1269899)) (node (lf 8633913991695749628042) (lf 1080990363735162982) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128107132035271) (lf 8855491092258906521644) (lf 128107132035271) (lf 128107132035271)) (node (lf 1044961022799544484) (lf 1053959967663112276) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1543675923) (lf 3539325) (lf 7231916400593078714404) (lf 1543675923)) (node (lf 132504104607889) (lf 963875883843240000) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376005711) (lf 8412724203990356328502) (lf 6376005711) (lf 6376005711)) (node (lf 16175177957) (lf 9150639029324633423974) (lf 16175177957) (lf 16175177957))) (node (node (lf 102815008776339) (lf 1026920779927552054) (lf 1044946176036126768) (lf 102815008776339)) (node (lf 94905178124558541550665770) (lf 1053936877918584872) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51132995625029) (lf 9150620990736868098106) (lf 51132995625029) (lf 51132995625029)) (node (lf 1859763) (lf 7305703361494888349704) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597579) (lf 3408169) (lf 7010456384819777716246) (lf 1597579)) (node (lf 11611185315) (lf 125353386082388) (lf 11611185315) (lf 11611185315)) (node (lf 125907571876035) (lf 9150422824656682041388) (lf 125907571876035) (lf 125907571876035)) (node (lf 14967070879) (lf 8412697192288196706376) (lf 14967070879) (lf 14967070879))) (node (node (lf 6346382602072256233604) (lf 3490145) (lf 8781415875692177211418) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 117658213859368) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291179273090748661770) (lf 864791189650931766) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608413863) (lf 1080989262411497556) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1243039678052057092) (lf 117658214260822) (lf 8781442903887011250214) (lf 1243039678052057092)) (node (lf 12550856883) (lf 1080973872201597000) (lf 12550856883) (lf 12550856883)) (node (lf 16040714439) (lf 8265006138411358617658) (lf 16040714439) (lf 16040714439)) (node (lf 16175194347) (lf 101166881873968) (lf 16175194347) (lf 16175194347))) (node (node (lf 720662262378037388) (lf 1008908580172857402) (lf 127557308973136) (lf 720662262378037388)) (node (lf 35738356244535) (lf 1008908577555300392) (lf 35738356244535) (lf 35738356244535)) (node (lf 118211594469526) (lf 8043699256020504772672) (lf 118211594469526) (lf 118211594469526)) (node (lf 2039992) (lf 1044943974328483848) (lf 2039992) (lf 2039992)))) (node (node (node (lf 10000343173) (lf 3408183) (lf 6494019608349008805910) (lf 10000343173)) (node (lf 819750800901554310) (lf 1080981567373705302) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 8633977040986658373676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890896033) (lf 9150620998433449492552) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1433739) (lf 3457387) (lf 8781587012478017601562) (lf 1433739)) (node (lf 7449485359) (lf 1026915283510263852) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921925) (lf 8633977046484216512566) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803301) (lf 8855446079352376918102) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12282159251) (lf 117656804573224) (lf 1044949473899970598) (lf 12282159251)) (node (lf 11437512784544503578662) (lf 136349911810132) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 132505178595533) (lf 8265060181606887161914) (lf 132505178595533) (lf 132505178595533)) (node (lf 202317723713616) (lf 7231790284410349322248) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10805829783) (lf 981890281211904064) (lf 1044957172494745668) (lf 10805829783)) (node (lf 12819292335) (lf 1035937872303685672) (lf 12819292335) (lf 12819292335)) (node (lf 50033349713947) (lf 8265105220901695832128) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162371) (lf 6493974566855176880140) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1237127) (lf 3547567) (lf 1071957876451164182) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 1026943869403299936) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486466157489772093574) (lf 9150548925446248644652) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15504007363) (lf 8855419052257054507084) (lf 15504007363) (lf 15504007363))) (node (node (lf 5435957257) (lf 3539315) (lf 8191237162221244547104) (lf 5435957257)) (node (lf 1450033) (lf 1116992773615976502) (lf 1450033) (lf 1450033)) (node (lf 121510062301381) (lf 1053942375477051446) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407546245323) (lf 8855473103149164445786) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 87970997764232) (lf 1008900883591462956) (lf 8781541985277836836906) (lf 87970997764232)) (node (lf 1515703) (lf 1080987066341130336) (lf 1515703) (lf 1515703)) (node (lf 8855378520966094717072) (lf 9150548933142830039098) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367650955440) (lf 1044923083607244808) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10805813393) (lf 981894675969933319) (lf 1071984268219891786) (lf 10805813393)) (node (lf 106115624272048) (lf 1080981565829988392) (lf 106115624272048) (lf 106115624272048)) (node (lf 999919527894007962) (lf 8634103152771341254720) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178765) (lf 7010555458514021908492) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548883) (lf 3277079) (lf 7305703368091958116372) (lf 548883)) (node (lf 15235080355) (lf 1080976069815566412) (lf 15235080355) (lf 15235080355)) (node (lf 55530505150531) (lf 7896026213243641315372) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025195735) (lf 1035937872303784008) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 42334217707533) (lf 3375445) (lf 1071984264730230806) (lf 42334217707533)) (node (lf 26941055131661) (lf 1080992562758418538) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 7379535399074901999670) (lf 114912455598217) (lf 114912455598217)) (node (lf 56631493189671) (lf 1026940568519524436) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10134659219) (lf 128652189450247) (lf 127555698196516) (lf 10134659219)) (node (lf 1080969475564880016) (lf 1035933477881299008) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 7449731147) (lf 9150593966940080570422) (lf 7449731147) (lf 7449731147)) (node (lf 15906676909) (lf 792708309462679560) (lf 15906676909) (lf 15906676909))) (node (node (lf 8043492070650799079562) (lf 1053942375476805643) (lf 1071984266475061296) (lf 8043492070650799079562)) (node (lf 105015911276715) (lf 100061195714600) (lf 105015911276715) (lf 105015911276715)) (node (lf 102762974726246480931749908) (lf 7527172407557188288576) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958565) (lf 909828288926007304) (lf 958565) (lf 958565)))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 6493974572352735019030) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 128652189450324) (lf 15369347237) (lf 15369347237)) (node (lf 125907571875973) (lf 8043645201829859950636) (lf 125907571875973) (lf 125907571875973)) (node (lf 1843297) (lf 9150566955237920948296) (lf 1843297) (lf 1843297))) (node (node (lf 139275) (lf 3424613) (lf 936849887898239002) (lf 139275)) (node (lf 130304007577765) (lf 128653330300968) (lf 130304007577765) (lf 130304007577765)) (node (lf 120410282221763) (lf 8412580088802280210486) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143297191) (lf 1117019159478976596) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1220755) (lf 123155772399712) (lf 936849888703545382) (lf 1220755)) (node (lf 12550824083) (lf 981896879422521420) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192783) (lf 7527172404258653405242) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192058063) (lf 127555160989744) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 990879889489035404) (lf 1053944576715079738) (lf 1044942878440718398) (lf 990879889489035404)) (node (lf 106115691405495) (lf 900825483422728232) (lf 106115691405495) (lf 106115691405495)) (node (lf 5839167561) (lf 8633995066380284166208) (lf 5839167561) (lf 5839167561)) (node (lf 1007675) (lf 5903633720499123699724) (lf 1007675) (lf 1007675)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 828759098526138390) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 1008926169741606919) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497987) (lf 9150503889449974857772) (lf 118210990497987) (lf 118210990497987)) (node (lf 123709957996704) (lf 963882476215369804) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1695879) (lf 3342703) (lf 7010555469509138186272) (lf 1695879)) (node (lf 7449468967) (lf 1116987276057837612) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 7896125297933001785398) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621465828) (lf 9150621006130030886998) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7896026205551422750854) (lf 126453166161960) (lf 7231916403891613597738) (lf 7896026205551422750854)) (node (lf 93696104730988573316399126) (lf 1035945572509204566) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709085556937) (lf 963872580610719802) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107241) (lf 1044916486537379848) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12819095707) (lf 1053947875249963072) (lf 1044946177512521798) (lf 12819095707)) (node (lf 35738356260913) (lf 112155823800360) (lf 35738356260913) (lf 35738356260913)) (node (lf 104576584816600607743361050) (lf 9150548936441364922432) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3318163) (lf 7674566187574735667212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061023700435124228) (lf 3211591) (lf 7305793441184017317910) (lf 9740061023700435124228)) (node (lf 129204361732267) (lf 1053965467167572064) (lf 129204361732267) (lf 129204361732267)) (node (lf 4899528773) (lf 8634058105779951190060) (lf 4899528773) (lf 4899528773)) (node (lf 8634112179769926238370) (lf 8855446073854818779212) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9731940489) (lf 3424633) (lf 1044943975939096608) (lf 9731940489)) (node (lf 62126769446957) (lf 102265051054138) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306155323533) (lf 8265105215404137693238) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407411962027) (lf 8486529217773582450784) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 101165808386184) (lf 1116987274648551468) (lf 891813893100847152) (lf 101165808386184)) (node (lf 16711622839) (lf 1117018062383415396) (lf 16711622839) (lf 16711622839)) (node (lf 1728595) (lf 8634058113476532584506) (lf 1728595) (lf 1728595)) (node (lf 1007735) (lf 7305649318299359805448) (lf 1007735) (lf 1007735))) (node (node (lf 123705863938193) (lf 1008916276754251848) (lf 123705863938193) (lf 123705863938193)) (node (lf 1597507) (lf 1117012562409111592) (lf 1597507) (lf 1597507)) (node (lf 6241869901) (lf 9150620994035402981440) (lf 6241869901) (lf 6241869901)) (node (lf 3293453) (lf 127555697999884) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1044939577087213588) (lf 1204357)) (node (lf 1351717) (lf 117656804573268) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 8855256905078282829868) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321431) (lf 8043744296414825070664) (lf 15101321431) (lf 15101321431))) (node (node (lf 9887797121270329483274) (lf 3359067) (lf 7674566195271317061658) (lf 9887797121270329483274)) (node (lf 33538393350181) (lf 1117024658312331376) (lf 33538393350181) (lf 33538393350181)) (node (lf 936859236700815496) (lf 8043618185729653817398) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13208400242012121219110) (lf 1117012562409111636) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10403111059) (lf 100066028249142) (lf 1044957170347261988) (lf 10403111059)) (node (lf 3691405347) (lf 918844285615964232) (lf 3691405347) (lf 3691405347)) (node (lf 14027448523) (lf 9150620988537844842550) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929895) (lf 101165137092630) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 88521223397525) (lf 1116992772206690358) (lf 891820490707484740) (lf 88521223397525)) (node (lf 104466155454634) (lf 1026920777309929512) (lf 104466155454634) (lf 104466155454634)) (node (lf 5839052823) (lf 8265042170506912530496) (lf 5839052823) (lf 5839052823)) (node (lf 8121147447) (lf 7305766411889671651336) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630585349) (lf 3375405) (lf 7674566193072293806102) (lf 4630585349)) (node (lf 1368103) (lf 136348770959444) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 9150449846254446313516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510321745) (lf 8855446071655795523656) (lf 6510321745) (lf 6510321745))) (node (node (lf 647215) (lf 3359079) (lf 8781532969282489057306) (lf 647215)) (node (lf 1062946280693907620) (lf 837764099160358956) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 129206509461699) (lf 9150449851752004452406) (lf 129206509461699) (lf 129206509461699)) (node (lf 1071984270166769830) (lf 8265123247394833252438) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 10537312389) (lf 128653330571370) (lf 7453367402570055188518) (lf 10537312389)) (node (lf 12416491669) (lf 1117004868243882060) (lf 12416491669) (lf 12416491669)) (node (lf 62127843418129) (lf 8265042167208377647162) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040943847) (lf 127556503167044) (lf 16040943847) (lf 16040943847))) (node (node (lf 4228128799) (lf 900825487919087680) (lf 7674737355146901635140) (lf 4228128799)) (node (lf 106115691372719) (lf 1008911876090232872) (lf 106115691372719) (lf 106115691372719)) (node (lf 8120885321) (lf 981890277923520576) (lf 8120885321) (lf 8120885321)) (node (lf 1941725) (lf 7453160222693544607756) (lf 1941725) (lf 1941725)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 7453277321781414592534) (lf 13221798021)) (node (lf 26940786647049) (lf 1035947770391609434) (lf 26940786647049) (lf 26940786647049)) (node (lf 127008023060679) (lf 1026915279752036396) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181475939) (lf 1080976068271833164) (lf 7181475939) (lf 7181475939))) (node (node (lf 7600842271574581133446) (lf 3457393) (lf 8781442900588476366880) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 918834390011314230) (lf 12819243183) (lf 12819243183)) (node (lf 114912724082885) (lf 8633995060882726027318) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117024664621449416) (lf 8412724223781565628506) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 10805764233) (lf 136348770959400) (lf 1044931881982099498) (lf 10805764233)) (node (lf 105015642841239) (lf 1008926173768187994) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085556881) (lf 1035930175722389562) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 7231799291609604079624) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14966841503) (lf 918844280247222279) (lf 8781587036667273412678) (lf 14966841503)) (node (lf 11806208975238779502624) (lf 1117004865827602472) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 122610245066955) (lf 8855419045659984740416) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 828753600296828940) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13490069641) (lf 3342663) (lf 8781532967083465801750) (lf 13490069641)) (node (lf 102816082649251) (lf 1117015860944044043) (lf 102816082649251) (lf 102816082649251)) (node (lf 4899528713) (lf 8486511174787770613804) (lf 4899528713) (lf 4899528713)) (node (lf 13134604253569890156580) (lf 8855473095452583051340) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 10805715081) (lf 3187075) (lf 8191291205416773091360) (lf 10805715081)) (node (lf 91880723694654925561987088) (lf 1026922980091658298) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8117504253868195217548) (lf 8855401025763917086774) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1071986469458690218) (lf 9150621011627589025888) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10404224882845061103626) (lf 100064618512438) (lf 1071957878195994672) (lf 10404224882845061103626)) (node (lf 16711688377) (lf 1117021360918298730) (lf 16711688377) (lf 16711688377)) (node (lf 6107586627) (lf 8486511182484352008250) (lf 6107586627) (lf 6107586627)) (node (lf 1007715) (lf 7231871349203642138632) (lf 1007715) (lf 1007715))) (node (node (lf 15101075617) (lf 1026930675532202056) (lf 15101075617) (lf 15101075617)) (node (lf 13356277955) (lf 1117015860944044072) (lf 13356277955) (lf 13356277955)) (node (lf 15101305051) (lf 7896125307828606435400) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 1044943974596919308) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335431) (lf 3244321) (lf 1044943975133790228) (lf 1335431)) (node (lf 55528088969221) (lf 123151745449991) (lf 55528088969221) (lf 55528088969221)) (node (lf 55531042021381) (lf 8043618180232095678508) (lf 55531042021381) (lf 55531042021381)) (node (lf 122610245099727) (lf 8634040106774604464200) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 112711552868493) (lf 3490139) (lf 7231871359099246788634) (lf 112711552868493)) (node (lf 11068316686594672508964) (lf 105563585773608) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1044949476249731208) (lf 8855274924974350483510) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108608643271) (lf 1080987063388209236) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14161240211) (lf 112160656154700) (lf 7231916401692590342182) (lf 14161240211)) (node (lf 1499315) (lf 1008916278163537992) (lf 1499315) (lf 1499315)) (node (lf 13893198023) (lf 7379562422871689527354) (lf 13893198023) (lf 13893198023)) (node (lf 62129856897071) (lf 882796794684669990) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 121506572230805) (lf 102263641767994) (lf 127556637884486) (lf 121506572230805)) (node (lf 4362575931) (lf 864793387331960872) (lf 4362575931) (lf 4362575931)) (node (lf 118211661586583) (lf 8855337980866691924032) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 8191237149027105013768) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483200005) (lf 3522861) (lf 828752501456273430) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 1008923973335646294) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 8043681230626878980140) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600452128) (lf 8855464086054305038408) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1302673) (lf 3539303) (lf 8781541976481743814682) (lf 1302673)) (node (lf 1433647) (lf 94568469659692) (lf 1433647) (lf 1433647)) (node (lf 8634058124478226456714) (lf 8043681236124437119030) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 128108608659657) (lf 9150566962934502342742) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10256777031044682629126) (lf 94567060045864) (lf 7674737338654227218470) (lf 10256777031044682629126)) (node (lf 12349374612) (lf 125354795368532) (lf 12349374612) (lf 12349374612)) (node (lf 101553901283135817486237712) (lf 8855337977568157040698) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911023) (lf 1044912088490803208) (lf 16040911023) (lf 16040911023))) (node (node (lf 6375596059) (lf 105558753935371) (lf 1044946177378304068) (lf 6375596059)) (node (lf 105015911309471) (lf 963880277192015912) (lf 105015911309471) (lf 105015911309471)) (node (lf 8120967241) (lf 1053947873035190336) (lf 8120967241) (lf 8120967241)) (node (lf 1949886) (lf 7305604284502109274124) (lf 1949886) (lf 1949886)))) (node (node (node (lf 188423) (lf 3408193) (lf 8781442895090918227990) (lf 188423)) (node (lf 1400875) (lf 1080983766665396314) (lf 1400875) (lf 1400875)) (node (lf 127008023109831) (lf 1116987273641623596) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772459235) (lf 9150548943038434689100) (lf 15772459235) (lf 15772459235))) (node (node (lf 3288473613) (lf 3391859) (lf 1044939577892519968) (lf 3288473613)) (node (lf 16040452267) (lf 1008906382558887990) (lf 16040452267) (lf 16040452267)) (node (lf 121509793849541) (lf 981884780365381686) (lf 121509793849541) (lf 121509793849541)) (node (lf 13355992209000575549514) (lf 9150593986731289870426) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 12416458901) (lf 94567060373548) (lf 7305793452179133595690) (lf 12416458901)) (node (lf 828762948696850582) (lf 1117012564825276506) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 132505178546321) (lf 8043744288718243676218) (lf 132505178546321) (lf 132505178546321)) (node (lf 132506789224625) (lf 7305604282303086018568) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10625756967207516225552) (lf 109960223162440) (lf 8191291228506517274698) (lf 10625756967207516225552)) (node (lf 106115691389089) (lf 128649974677544) (lf 106115691389089) (lf 106115691389089)) (node (lf 999920078253867210) (lf 8634085138372831739968) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211529) (lf 7231889365801174908940) (lf 3211529) (lf 3211529)))) (node (node (node (lf 221195) (lf 3457357) (lf 8781541974282720559126) (lf 221195)) (node (lf 6862972516324592599178) (lf 1117018060974129252) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436416009) (lf 8634103141776224976940) (lf 5436416009) (lf 5436416009)) (node (lf 130307766132901) (lf 981902372551442516) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14027071633) (lf 3416479) (lf 828753601907441700) (lf 14027071633)) (node (lf 132504104607919) (lf 1116994972639232058) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854109071898083468) (lf 8486484158687564480566) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177963) (lf 9150621013826612281444) (lf 16175177963) (lf 16175177963))) (node (node (lf 120407194837147) (lf 981884783385329718) (lf 8191246178216592326704) (lf 120407194837147)) (node (lf 33539064422427) (lf 94563637493800) (lf 33539064422427) (lf 33539064422427)) (node (lf 14430134419) (lf 8634103149472806371386) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 828755799051681800) (lf 811059) (lf 811059))) (node (node (lf 2885984291) (lf 1117002668079775816) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 1080992560946429992) (lf 13624729795) (lf 13624729795)) (node (lf 15101304989) (lf 8486421118188385828936) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 8781587004781436207116) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155659) (lf 3162391) (lf 1044926382947483668) (lf 155659)) (node (lf 15235063971) (lf 1008918475777507404) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 7379517379178834346028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690034767) (lf 981894675970031688) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1400971) (lf 3260753) (lf 1044949472826228758) (lf 1400971)) (node (lf 1417261) (lf 1117019160485757030) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 9150638997438796218412) (lf 114912455614601) (lf 114912455614601)) (node (lf 1062975421309026468) (lf 1080981565829988436) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1812111379) (lf 3383707) (lf 1044931881579446308) (lf 1812111379)) (node (lf 864788446912544912) (lf 981890282352754752) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449747535) (lf 8486511180285328752694) (lf 7449747535) (lf 7449747535)) (node (lf 16175177933) (lf 9150666050922397696102) (lf 16175177933) (lf 16175177933))) (node (node (lf 120409073901723) (lf 1035927979182309430) (lf 1044949474571059248) (lf 120409073901723)) (node (lf 94905178124558541550665754) (lf 1116987273641295912) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 46734814781461) (lf 8855491099955487916090) (lf 46734814781461) (lf 46734814781461)) (node (lf 1728691) (lf 1044931879700398088) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1335443) (lf 3424553) (lf 7674539171474529533974) (lf 1335443)) (node (lf 125905692565667) (lf 125353654517844) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 7379562415175108132908) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967038159) (lf 8486484168583169130568) (lf 14967038159) (lf 14967038159))) (node (node (lf 7526974222789667537028) (lf 3514795) (lf 7305703371390492999706) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 119857237147688) (lf 95119232770189) (lf 95119232770189)) (node (lf 113813212455107) (lf 7896071254737473241142) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407143526599) (lf 1117018059967332436) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1243039678052057092) (lf 117658214293590) (lf 882806693175001126) (lf 1243039678052057092)) (node (lf 12282388643) (lf 1117002669220626504) (lf 12282388643) (lf 12282388643)) (node (lf 16040845519) (lf 8633941019886220738618) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090831) (lf 101166881923120) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 990879889489084564) (lf 1008908580441292858) (lf 1071971072872398928) (lf 990879889489084564)) (node (lf 35738356211759) (lf 1053944574500093992) (lf 35738356211759) (lf 35738356211759)) (node (lf 122060220711062) (lf 8265060184905422045248) (lf 122060220711062) (lf 122060220711062)) (node (lf 16712007864) (lf 8191291192222633558024) (lf 16712007864) (lf 16712007864)))) (node (node (node (lf 11074084997) (lf 3424567) (lf 828755799991205910) (lf 11074084997)) (node (lf 1035923583015338118) (lf 1080981567642140758) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768226848774) (lf 9150485875051465343020) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709958095056) (lf 8855491107652069310536) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1695883) (lf 3506539) (lf 1044925284241145888) (lf 1695883)) (node (lf 3154468903) (lf 1035922482765021228) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921869) (lf 8855337975369133785142) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789388489) (lf 9150593984532266614870) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14429642899) (lf 117657073008680) (lf 1044957170481479718) (lf 14429642899)) (node (lf 11437512784544503578646) (lf 981902376980660310) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709085573321) (lf 8633995063081749282874) (lf 123709085573321) (lf 123709085573321)) (node (lf 202317723713584) (lf 7305577260705321746440) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12819112095) (lf 1008911878707740736) (lf 1071984267817238596) (lf 12819112095)) (node (lf 12819292319) (lf 1053952271081603112) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357961290) (lf 8412679173491640680512) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195139) (lf 7231844329804901122060) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1368199) (lf 3178821) (lf 7674701301061115166742) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 1026943867054456843) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486466157489704943750) (lf 8265123224305089069100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007331) (lf 9150566957436944203852) (lf 15504007331) (lf 15504007331))) (node (node (lf 3288604689) (lf 3252619) (lf 1044942876427452448) (lf 3288604689)) (node (lf 62126769446959) (lf 864793393506025530) (lf 62126769446959) (lf 62126769446959)) (node (lf 130306155323589) (lf 1080963973643927606) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407546245291) (lf 9150621008329054142554) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 101165808402580) (lf 1008900883859898412) (lf 7674755355251759988778) (lf 101165808402580)) (node (lf 16711622839) (lf 1117015863360159840) (lf 16711622839) (lf 16711622839)) (node (lf 8855446076609906966672) (lf 8265123232001670463546) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085497268139327664) (lf 6272631650169745866760) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12953329821) (lf 981894678989979720) (lf 8781650092559614853200) (lf 12953329821)) (node (lf 106115624272032) (lf 1117010363385823272) (lf 106115624272032) (lf 106115624272032)) (node (lf 1810525) (lf 8855464081656258527296) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 7305703363693911605260) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293463) (lf 1044931880505704468) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 1080976070084001868) (lf 12013887651) (lf 12013887651)) (node (lf 55531042021443) (lf 8043600165833586163756) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321435) (lf 1053952271081701448) (lf 15101321435) (lf 15101321435))) (node (node (lf 9887652990688889487364) (lf 3391829) (lf 6493974574551758274586) (lf 9887652990688889487364)) (node (lf 33538124898341) (lf 1117021359509012586) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595131529) (lf 7527109351664846848054) (lf 128106595131529) (lf 128106595131529)) (node (lf 65428391780423) (lf 1035947767908483156) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 10403094675) (lf 10470121512) (lf 1071957877390688292) (lf 10403094675)) (node (lf 1080969475564863632) (lf 1053947876390813760) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6375989319) (lf 8855464076158700388406) (lf 6375989319) (lf 6375989319)) (node (lf 15906480301) (lf 127552476635144) (lf 15906480301) (lf 15906480301))) (node (node (lf 8043618172539944263818) (lf 1053942377691824182) (lf 936853188446388286) (lf 8043618172539944263818)) (node (lf 105015911276699) (lf 963870381587218472) (lf 105015911276699) (lf 105015911276699)) (node (lf 1761367) (lf 900825484228100160) (lf 1761367) (lf 1761367)) (node (lf 958549) (lf 936849886690279432) (lf 958549) (lf 958549)))) (node (node (node (lf 872488965) (lf 3244331) (lf 7010483406417541988374) (lf 872488965)) (node (lf 125905692565637) (lf 131950455947348) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 8265006130714777223212) (lf 125907840311429) (lf 125907840311429)) (node (lf 6510338129) (lf 8412724213885960978504) (lf 6510338129) (lf 6510338129))) (node (node (lf 253969) (lf 3457381) (lf 7305793443383040573466) (lf 253969)) (node (lf 130304007577741) (lf 131951865233448) (lf 130304007577741) (lf 130304007577741)) (node (lf 129206375243971) (lf 8486367065097252634678) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071984270166999238) (lf 1080992560946430036) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 10537312403) (lf 123155772080139) (lf 127555698212902) (lf 10537312403)) (node (lf 12416606373) (lf 1008918477186793548) (lf 12416606373) (lf 12416606373)) (node (lf 53331750395977) (lf 900822185693216826) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 114361558278224) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302559) (lf 1080966174479351866) (lf 1044943977952362558) (lf 1302559)) (node (lf 106115691405487) (lf 105558753935400) (lf 106115691405487) (lf 106115691405487)) (node (lf 8120885333) (lf 8855355995265201438784) (lf 8120885333) (lf 8120885333)) (node (lf 1007677) (lf 6493929530858903093260) (lf 1007677) (lf 1007677)))) (node (node (node (lf 13221601413) (lf 3440955) (lf 7010555464011580047382) (lf 13221601413)) (node (lf 26940786663461) (lf 1008926172358901850) (lf 26940786663461) (lf 26940786663461)) (node (lf 127007083520195) (lf 963864884029325356) (lf 127007083520195) (lf 127007083520195)) (node (lf 123709823778976) (lf 981896874993287244) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 1433759) (lf 3375473) (lf 7231916398394055458848) (lf 1433759)) (node (lf 7449600047) (lf 837769596718497846) (lf 7449600047) (lf 7449600047)) (node (lf 12249052440094493458500) (lf 8043699250522946633782) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1080992019110461640) (lf 8855491115348650704982) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10805764245) (lf 128652189450280) (lf 7305703380186586021930) (lf 10805764245)) (node (lf 101717107957927) (lf 1053959971018719318) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178579145) (lf 981886979388637242) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107217) (lf 8781316786604770230280) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14966579355) (lf 1080969473014235200) (lf 8781560015069509140550) (lf 14966579355)) (node (lf 35738356162593) (lf 1008918473160097832) (lf 35738356162593) (lf 35738356162593)) (node (lf 104576584825607806998102042) (lf 8265123235300205346880) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326211) (lf 8191075021639542636556) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205138888510980100) (lf 3227975) (lf 7453367393773962166294) (lf 9740205138888510980100)) (node (lf 102815948431523) (lf 1080987064931844192) (lf 102815948431523) (lf 102815948431523)) (node (lf 40136939708425) (lf 8855419034664868462636) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 9150593979034708475980) (lf 1876069) (lf 1876069))) (node (node (lf 10805715085) (lf 3449251) (lf 8781541979780278698016) (lf 10805715085)) (node (lf 35737416572945) (lf 963872585308356666) (lf 35737416572945) (lf 35737416572945)) (node (lf 121509793800333) (lf 8412679167994082541622) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407411765419) (lf 8634103170363527299168) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1269787) (lf 1116987274916986924) (lf 909828291610361904) (lf 1269787)) (node (lf 1581241) (lf 1080990364876013670) (lf 1581241) (lf 1581241)) (node (lf 5839167571) (lf 8855419042361449857082) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 1044925282630533128) (lf 974947) (lf 974947))) (node (node (lf 123708011454621) (lf 1008916277022687304) (lf 123708011454621) (lf 123708011454621)) (node (lf 4765294659) (lf 1026943867054456872) (lf 4765294659) (lf 4765294659)) (node (lf 6510321749) (lf 9150639008433912496192) (lf 6510321749) (lf 6510321749)) (node (lf 3326221) (lf 7305793435686459179020) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3293467) (lf 1044942875622146068) (lf 1335429)) (node (lf 55528088969251) (lf 117657073008724) (lf 55528088969251) (lf 55528088969251)) (node (lf 55531042086981) (lf 9150404810258172526636) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025162911) (lf 8265105225299742343240) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 95117487743109) (lf 3391835) (lf 8191075029336124031002) (lf 95117487743109)) (node (lf 26941055082509) (lf 94568469332008) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560226109437932765320) (lf 8264979114614571089974) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13208400238163494748198) (lf 1026943867054456916) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 12013723795) (lf 102265051504698) (lf 828755801064947750) (lf 12013723795)) (node (lf 3691405331) (lf 109961632448584) (lf 3691405331) (lf 3691405331)) (node (lf 14027448519) (lf 8855491097756464660534) (lf 14027448519) (lf 14027448519)) (node (lf 62129856929871) (lf 101165405528090) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 88521223397517) (lf 1116992772475125814) (lf 936856486981271620) (lf 88521223397517)) (node (lf 104466155454618) (lf 1035927976698888232) (lf 104466155454618) (lf 104466155454618)) (node (lf 52232641372183) (lf 8412616123096857378880) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 7305793433487435923464) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1409392645) (lf 3391789) (lf 8191075027137100775446) (lf 1409392645)) (node (lf 30239724216359) (lf 981902375571374166) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026930679425286276) (lf 7527172396562072010796) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6510321697) (lf 9150593976835685220424) (lf 6510321697) (lf 6510321697))) (node (node (lf 81605370723245044590002182) (lf 3408231) (lf 7453376403172240179226) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 864785696924631084) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 129207314768067) (lf 7527172402059630149686) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071983720075411622) (lf 8486484176279750525014) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1237015) (lf 131951865454704) (lf 7674728331454972461094) (lf 1237015)) (node (lf 12349489316) (lf 117658213859412) (lf 12349489316) (lf 12349489316)) (node (lf 62128917192777) (lf 8412616119798322495546) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943823) (lf 936859781019861066) (lf 16040943823) (lf 16040943823))) (node (node (lf 6375612447) (lf 918839886428602432) (lf 8191246189211708604484) (lf 6375612447)) (node (lf 12953575607) (lf 1116998268757737512) (lf 12953575607) (lf 12953575607)) (node (lf 6510256201) (lf 1008911876090396736) (lf 6510256201) (lf 6510256201)) (node (lf 1933532) (lf 7674521151578461880332) (lf 1933532) (lf 1933532)))) (node (node (node (lf 7231862348606289805445) (lf 3277119) (lf 7674638250666331865110) (lf 7231862348606289805445)) (node (lf 1333091880732508196) (lf 1053962168632688730) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 118211393151171) (lf 1035922479140995116) (lf 118211393151171) (lf 118211393151171)) (node (lf 7181492323) (lf 1117004865827668044) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187857) (lf 3482023) (lf 936849888300892192) (lf 1187857)) (node (lf 16040468655) (lf 100066027798582) (lf 16040468655) (lf 16040468655)) (node (lf 121510062301387) (lf 8855355989767643299894) (lf 121510062301387) (lf 121510062301387)) (node (lf 1925227) (lf 8486511200076538052698) (lf 1925227) (lf 1925227))) (node (node (lf 12416458903) (lf 837764098019508268) (lf 909828291207708714) (lf 12416458903)) (node (lf 105015642742935) (lf 1035947771532460122) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178579089) (lf 1053944574500307002) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856721) (lf 7305586267904576503816) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1318945) (lf 918844280247222283) (lf 1044957172628963398) (lf 1318945)) (node (lf 1441187619047604256) (lf 117653516222504) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245066907) (lf 9150566950839874437184) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 7231871351402665394188) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900799099506311300) (lf 3195211) (lf 7453376400973216923670) (lf 900799099506311300)) (node (lf 129204361715875) (lf 1117015862219309152) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436416069) (lf 8634085127377715462188) (lf 5436416069) (lf 5436416069)) (node (lf 1603345245796859940) (lf 9150621000632472748108) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 11879456905) (lf 3219847) (lf 1044949473497317408) (lf 11879456905)) (node (lf 91882494582086001678942224) (lf 1035930179346415674) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8707800064226900869260) (lf 9150548930943806783542) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071986469458493610) (lf 8855491120846208843872) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10404368998033136959498) (lf 100061195714571) (lf 7674701315354766327856) (lf 10404368998033136959498)) (node (lf 1531963) (lf 1117024659453182064) (lf 1531963) (lf 1531963)) (node (lf 6107586579) (lf 8634085135074296856634) (lf 6107586579) (lf 6107586579)) (node (lf 1007699) (lf 7305658325498614562824) (lf 1007699) (lf 1007699))) (node (node (lf 123708011454609) (lf 1053952273296474184) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624713411) (lf 1053967664244621352) (lf 13624713411) (lf 13624713411)) (node (lf 14832853197) (lf 8043699260418551283784) (lf 14832853197) (lf 14832853197)) (node (lf 3260687) (lf 8781541968785162420236) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1597575) (lf 3277089) (lf 8781541973183208931348) (lf 1597575)) (node (lf 55528357404677) (lf 123154362794068) (lf 55528357404677) (lf 55528357404677)) (node (lf 97926090784102505085681668) (lf 8264979109117012951084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967070935) (lf 8855401035659521736776) (lf 14967070935) (lf 14967070935))) (node (node (lf 95118293049477) (lf 3539291) (lf 1044926383350136858) (lf 95118293049477)) (node (lf 11068316686594672508940) (lf 109961632350248) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1663051) (lf 9150422830154240180278) (lf 1663051) (lf 1663051)) (node (lf 128108608643239) (lf 1117015860944044116) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7748434236364146507923) (lf 10469670919) (lf 7305703377987562766374) (lf 7748434236364146507923)) (node (lf 1532083) (lf 1026930676673052744) (lf 1532083) (lf 1532083)) (node (lf 14966972619) (lf 7527136375461634375738) (lf 14966972619) (lf 14966972619)) (node (lf 13503521126143398363182) (lf 127554489901094) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 121506572230797) (lf 102263910203450) (lf 1071965575314260038) (lf 121506572230797)) (node (lf 4094124077) (lf 900822184887795752) (lf 4094124077) (lf 4094124077)) (node (lf 122609976533143) (lf 9150485886046581620800) (lf 122609976533143) (lf 122609976533143)) (node (lf 206716307161204) (lf 1044942874816839688) (lf 206716307161204) (lf 206716307161204)))) (node (node (node (lf 4630683653) (lf 3211569) (lf 7305649325995941199894) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 1008923970718318603) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687899719) (lf 8265042159511796252716) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025212113) (lf 9150611991234194735176) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1433745) (lf 3359083) (lf 7674755346455666966554) (lf 1433745)) (node (lf 3288719403) (lf 963864888726962220) (lf 3288719403) (lf 3288719403)) (node (lf 8634058123378647646346) (lf 8265042165009354391606) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905372803303) (lf 8412724221582542372950) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10256777044239291965446) (lf 102263909990440) (lf 1044943976341749798) (lf 10256777044239291965446)) (node (lf 1499191) (lf 126454307012692) (lf 1499191) (lf 1499191)) (node (lf 101553901350691461298454544) (lf 9150485882748046737466) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8855513644349823500462) (lf 5534689829625983565832) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 4228112407) (lf 105562445086784) (lf 8191291225207982391364) (lf 4228112407)) (node (lf 12819325111) (lf 981894675969933352) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 1080969471202066496) (lf 1794139) (lf 1794139)) (node (lf 1818814) (lf 7453178237092054122508) (lf 1818814) (lf 1818814)))) (node (node (node (lf 319495) (lf 3440961) (lf 891813891356016662) (lf 319495)) (node (lf 58827831877675) (lf 1117012563415990362) (lf 58827831877675) (lf 58827831877675)) (node (lf 7896134315035445444742) (lf 8043744281021662281772) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369789635) (lf 8265123241897275113548) (lf 15369789635) (lf 15369789635))) (node (node (lf 5435957261) (lf 3424627) (lf 7305793446681575456800) (lf 5435957261)) (node (lf 12819226791) (lf 1026920781068402742) (lf 12819226791) (lf 12819226791)) (node (lf 130305886871749) (lf 1008906378532257846) (lf 130305886871749) (lf 130305886871749)) (node (lf 13355992209000575549482) (lf 8486529214475047567450) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 12416360585) (lf 94563637493771) (lf 1044942877098541098) (lf 12416360585)) (node (lf 855785096552431766) (lf 1026943870812586080) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 132506252353681) (lf 8265105217603160948794) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587536) (lf 7231844327605877866504) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10805829789) (lf 109956800512011) (lf 1044949476315889738) (lf 10805829789)) (node (lf 106115691323553) (lf 131948912214056) (lf 106115691323553) (lf 106115691323553)) (node (lf 999920078253867162) (lf 8855446067257749012544) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227913) (lf 7305676342096147333132) (lf 3227913) (lf 3227913)))) (node (node (node (lf 352267) (lf 3490125) (lf 7674755344256643710998) (lf 352267)) (node (lf 8633859947400709554314) (lf 1117018061242564708) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614661) (lf 9150611975841031946284) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474179749) (lf 1008923970718318676) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14027202705) (lf 3441021) (lf 7231871364596804927524) (lf 14027202705)) (node (lf 106114751766673) (lf 900825489059938368) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695823) (lf 8634058111277509328950) (lf 1695823) (lf 1695823)) (node (lf 15906726117) (lf 9150639028225121796196) (lf 15906726117) (lf 15906726117))) (node (node (lf 102814874558611) (lf 981884783653765174) (lf 1044943977012838448) (lf 102814874558611)) (node (lf 34638576115739) (lf 963864884028997672) (lf 34638576115739) (lf 34638576115739)) (node (lf 14698569923) (lf 9150611983537613340730) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 7305676339897124077576) (lf 679987) (lf 679987))) (node (node (lf 2886000675) (lf 112159246417996) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 1117021358502264872) (lf 14161600707) (lf 14161600707)) (node (lf 14832738461) (lf 8633995070778330677320) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 7305586274501646270484) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p40245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2140c8446380d2118a232c06908c9117e034845ea4bb0ff492e5241808e4902126c06704994cde17192eca5d34ba403653358cd200b241dc8d710754b9607192e4a66713b4322530f8466205638587b68fef1c3c15a44678376017c1a0930e82f301f40bc43ab8fee0eaa134c06908cd05e60bc881504d14cc638182b690631c943e048159062205243dc85910f5204e47a8812a65f041409d532d805210e2995c1c501a94ca61008232a64f11542d2482d905a09a290fc087243d4c96031804700ed4c8e3608076a64315bc910531f81fe4c7628c80d4a5bb4b7404948039192200a98dc7430a794c0e98181dc90ef23dc43b44bd811212f2968c30301a902de05b92d10279130604484c0a633019c16980d4847b0d0411e52c1a582130298bc8810a794b0600f80d48ff71fec05b52b98c6648ea46ec4270d0d1fc63f880b6847f4ae411f47f78fee02da42bc8fd11ba1e0241fc75d0619208e0708253058208f2407c36506b508f602d880f1142208c11e800b00064b02407c05b0fc6203c41f47f78fee232442b52c7801e02dc96387c69067228441952c9810e4b2243ac85910e94b7696e80b68fe71fcc05b523b816e14fc91d87f0a62b0b5c3af53138ffe048a988c42524554ba697481d8a59f080496747df80b60364047806f0fbe1fa2987c109027509961c08264a61b17a42b986050b914abe03392aea61701fc132530984ae4c1e41488f0a60b0e8417483d8909b23f4426530390162072418c8c910611fb641988a10fd94b8e04180f105564b8a980c8ed10bd4bfe10a833aa5fb0b4c12252fb8f3e1ecc47588fd11f520a646b8828a55f0b4c957489791fa225a42dc2f107a1212e425890710b523b647788ec8ff31fe405b52f986c60f9a447c8fd111d4bde09883388fb30f443ec884aa5eb07bc1f452f387d64ace07792b2a5e3009c00a823306751ffe3ff88f70fb94bbe2b89220a5db146c06a52db81da4b6a975c267105b02dc963882ca5d320743efc8e70fbd4b9602f825325c94b9e483884aa5cb00c403647e791ee1f9a910c7810f66488446d52bb8f024aec45452e3809a0292970c8f710594b7e0d880b701224b763f888f50fc94b6e041804301491f4643a80b70fa21fea3fac7f5016d4b6605b84430fea21be473886ea5af0424420483f80da000409d42f5811e0bd43f388f7107d4b56044851501a94b4e96880b69083210405b480b91ce202a968c80b11ce1fd2420c7f7101a04ea3e6c7cd10814ace04181a12565201e47a8806a59f0b7c033835104894b364648814a59706e409d52c984060a12435c8f510d54b1e47b87f2a58b20640ed52b5816e4ad440c418f810a063a961c0bd060d4b0609d806d100e23d43ed52bf83b2048c40d92bd91ee1ffa95dc90711b54ade04392b6a4b7022492d48c191fa230295cc823016e1f343fc52b785b60a020c9c085022a064a95ac8f50fe14ace02580a4a563019c16f92af84020912956c06705be080412348d58e8e1f563ea88d4891b012424652ab81ee0c2a954c0850325212639587bc8faf1f5c42452a7841608343c4485b90b60f4a952c14b06b94a8e0988164a54307940d647d391da1f4c42f83d0a53f0c7419c529d86d61e9294dd25f00591f663ec885aa533080c0268232a52704c4949529787a60d1c94ac85b1087241c4215293863e0dcc19c52918bee1eda46fc8df0f014a3e2ab8762a51b03f41f54895920e2252945c895120e23a2944c6bf0f414a1e07d8306a50b1f4c4238346a5070e5c1cc832b04fd4a06940878885fb0c1417e80d4a503009c014866ca4ff17fc04d81ed035149f610882dd04fd49ee16d827ca4f30b6413f52778ae215dc20f800f10ce23d43e2456b8e0217dc25884f28ac31584060856aa4eb00540148432a4e70814101839aa4e30e5c1cd926f810e080c16d827ea46f0ff491b526d811214741fe84c083a7148c0e9859f0c5549ae2388fa4a4a31694928526990e22036464880c8d3b1a743c45267863e0cda932c0c7019a00b2931c78d0cee49863d988ad11de23fa92fc205040e1e2292ec0690a3a117a92dc51f0981496629380d4a4af044c2c152558bf613e2929c7830b4549460e4862aa49f17ec27e524d817603240fc524b8e1e1eda924c643248f14642b45245861a490e06781f8a483018c07b8076a47f018c2478076a47b03ec1f0830ca47723d44405239825a089401652378112147425c46458c8a1eda91ac63f0f6d48ce04483f72465123603180f9091a01da919c4d50a2a12e2918c517090e117a917c57b0afa1e1c9158336a45b1ecc1e888fb11fa2172915c231045200b2914c70f244f17fc3db52258bda1eac25192238b8e1ecc44a9221920e23e290fc2dd05014876104827c8dc31eac25186e0a4371e2c3cf8673243323ac455c8fd1155485e3d585ed242b0a74909c7b31076235c48052118e1e483e2fd87b6a41b1e1c0e581cd06b5482e39d86aea4131eac2f684a30b99481e2f485c8a40b151c2ad80d4a4070db43d25201823a06328ffc7830d661abc17082449d8b47fc74e85af1d8947fe2d985b91d0d47f6588839d15f547ee6df83a118b547e658883a1159547de176874aa3eb1eb418983a5073a0e12126c20905b209328f9c5e90f5618142b985c6a3e317c426751ef85da0a728f6c23b04ad47ae29885371cdd) (q (ReplayFast.packedGroup 6 0x50b61fb8432a8571e143435429845a0ceaa13c6c70d0150961169423863e0ceaa10c36f0679507e2ac864ea83b239446286e2a8371e0c341868100aa0fe4219541982960d6aa0bc2730735505632e86f2a82717dc25885dca82317e4a06540f8296168aa06c1830bbd502e330802ca813198432f802ca80f17d43db54058bf64cba968c2fb25a14f6e2f593daa8071ccc39880d503c2157c32554018e6603529ffd30107a51d3e3a787b683c307b40f080d4a7fb0bb414f53fb85c61cfa9fcc51b0c8d4fde2958646a7eb0e8c1e953f384e61bd29f8c87d11354fbe18f8394a7db0c043b153eb85ba4fa6101827ea7cf020403f93dea7cb23b446153e38a6613429f0c5190abe03529efc6550dc54f761dc85210e7d4f6e2b885cca7b3020428687f0a7af020c07780d4a7ab17dc2f1481b8d2a22ec46d41d983b2206c04753d3809e029a9e8c4bd09820fdc927537781fa4dda9e7c7e710d93f9616282cf1fc91f9640387e4a79b198c37953cb81ba132401d8092a7930374264803b11f945e62fe81aca1c311d423d91789f973f2c26690e0a78f010c05353c58c3a4f0e2bc85dca783072c08a818aa77f1c3c27d53bd8bae48029ddc2d526e60c2a9dcc08f1036076a9dbc11b063e062a91fc0f7009248fa974c3cf036a4ba29dac1bf068204ea9d9c5790bea18342ee535d84660c8419c533581be00ec2668092a5c31bfc9ae51dd8316063c08e85dc84cf1f9c97082668cd719ac99a51cba396141428791c8a397477428191caa7631a9c3c453af8cda1e229d6c08303554eae1348496a753185432353a788020ffc3c4482d80fe0b241c0882c834713ac0d180a6a74b0fec21953a383461eda9d0c51708c14e7e45c88990b8d4e7639887baa7370b5407d83df060d4e6618e8336907f03fc41f53978a4609a29cac06503a203529c9c6150f7d4e4638086f8a71f4a541e8538d8e02489a9c5c7370f754e2632e8680a70f1bf49c2c7250ded4e0e16b875306154cae032932aa70320bc4058466a6ff130c048537d8eb61eda9bdc0fb0ac615943ad8644a6f319142b153778c8607e29bac1d507914dce38387b6a6e30e040dd8174a6df0ec406a536d85aa075498f536b80860b5407b92e305560c2c05493698e0e489a92cc1d524b14d9e33186f8a6cb0fbc2205363821a053299bc1d100ca4cda40dc7e710354d861fd8436a6bf0d543c4525985c649629aec65d0df14d2e9a58122a6b718ec0ed5359901a1f2a480d35512014d5e28b8562920303bc48053558eae1eda9a9c2b10f6d4d461fa8432a69f497c119534d827a4d2e40387fca58b1fc496253178fe24c5a9a4c8030f954d1e1fa8268a68b0c7c1cd5343870648829a0c3eb07914cfe1e482e30f754cf61f78442a677145c13453398ab21d9a999c54f0ecd4cbe38087b6a6471c2c91352df8cfe10da96ec8950b8d099e047800304cd49de08481b10fd21f943f5880b1026207c09d817503b20cfc1bb83cb079149ae04787e91002048a922c3f5086d48e63d9886307a5481e2fd81f887f70fec1fc8788a3e3013415884f1015147be1e482e3120f18543dd42f58582093c06e8039052e0bd2482c4892649240e43f88fe920315a4999856485eb01ec17a48fd80f64b7211fc05f047d23ee06d92de91ef15d493b48f5826648e2132c07f04c91f7e03d87de91df03ec92248e783664cba46fc0632645208e0d9882291af11f4935406d80b601b2037c05b00dd1b8e3d486e28dbf1ea436f46dd8f521b722e7c7ab0b9d172e3d585ca8b8f1eac2e346758f1a19d20bac07d02e9024e03d809284cf01fc133417780fa05da222c0610889110e0308442811f01ec04744a581021292220c061088111260308448888f0184223414180ba050209ec05d027904fe02e813e8277017409d409180f6024204ac07b0129233629991f08b1b1e3c2c6479f8f161e7a1c2c7ad070917363d585cc8b931eac2e448cb8f56481a1c5c7ad07150e263d68388870f1eb41c348c9874247ba33bc78d0ced19c63c686708ce71e3433948b991de237a456c8ef1171211e4778846904f23bc41348a791de22b2432c8fd11f520de47e88368f93239c3e4480191ce20023f8c8f50fe11f1647a87c490c72194431485590ca215241ec865107920ae432882a914b229c452489d914e2272449c8a7112521fe453887e918b235c46248bb91ae22ea43ec8d710f922be46b88ae8f9f241c3e748bf920e22fa45ac9071169216642c88cc91472164451488b90b2222a434c85910d1228645088ca903f232440f47c791ee1f1a410c8f710411ece48287b291ff240c3d948fb91f61eca47cc8f90f65239648087b291c723fc3d9478191ca1e02470c8e30f01236e47087808f9f236c3c0400f8f9e003a3e5c7cb001d1f263e4800e8f8f1f1c00747c58f8a003a974c0e100b64ba2965c10900ba4b2a97ec06725f94c363d5930ca4fb021c93e5279810e49e293dc08724f548c60349230a49303f492444b9811212e2055c083015502a604180a8848b019c12244bb811212ea25fc089097d09260338248848f019c123424b80ce092a142c087050909f6043827c84ff021c13f4281810e0a0290ec08724390a0e043828288c301a4230414d80ca0532053c083014d029604180a480ef018c03b5201810a48020c6c0850319062e042818a8323) (ReplayFast.packedGroup 6 0x1c4c3aa893b07ca0e8c3dc83852a42214453088c50dc13f7648a8fdd270a2a427eec915142628d44b7836f01060094009808704be54bc382875b14fe10e420b914d052e3f72a97c215221254b63418785066d54ae1b78915125225bca818a770112021ca958a9522124b843639513152144264aa8a13146a25bc0128013004629fc21c8233082e086c884552b942628d404480250026021c299952915224b8453f8439082e465aa94c25f22b1540e5098a3514ee031c05c80250026540c4fe5527843619daa92c6530f1a4882a91c73f0f75548604480850bf217827d8d5211f6e13147d85521898e132483855118ea215a2a81c563086614bc2089196a96b24544cb892986de1e9248ad4b51252245294bc5fb2a05455e0fa816692cf07d41f5492992ce4a5ca5a9157125124ce2a6864e9263022404392e101060094009951092530dbc0448083004a004c0438931124624cc48e8929126a4b84a88c7012a2124a6a9085eb29fa24a2a90c3130f16535c1d19393124f16bc493493386260e7c3c587ad0be623e445f8933126a097ca6b83a329fa24a42b892250dc2547e301951b8e261f02499c39f0f161eb42f988e3114e23fc4498089010e4b84499841724c619c410a877b067a04842c653858dfa4e128abc36f12ce4a5ca5a8089010e24c42fa85fb2a36097c49491571239546e4b39297296a24c42fa85e70f6a0c4c3ca839f0f161eb40448087124624a449a85712a35547620b8670aa371be43289220a2af128c8ab55198e0a1eda94bd4b5252d545e2ff84f8a96b020c04294b4aa2b198c39a86faaa27097c8ad496792c22444a7b85b912cd540e3839502aa2313ec27c854d086d543e38987bca9c3020c043870d29c15436041808706025362a85c7b5056d53de041808529ed54263ca879eaa0f17d4a7e47f98a1a1c7c45087f8aa0b1e2ca6b54fba9f60e1a4c3c7950f22261aa81c0890106154c27c55018f2a53fe3c592faa9fb0224042860f0bc153ee42794f991da1e7aa7bc5fd03de06a2a7ac4a30b8d53ce32a825f09461b8aa77c7b503514a1630185c893a74a144e994ef06e624eaa78c69b0f1153be3d2893aa9db14aca75c8e50faa1d12a6dc7030f6d536638482b68717097c1c586df2967231442848d591aa2392942c9d329664a14a6c94daa9d323944578670a9cf231436f54e5810e538e04182b701720c32a70c22d057153661d185e70f6a020c04389150f2a0e9448c87bd0e26538448882b729b20b9449b9473a8e61e7aa70c79529bf1e2c3d6839f25f55376475879ea8771af4a1d54db93a652cc09b94d3122953663da8083010e0c0415b54d78f5a0e7ca5154d591ca1f543a454ad81120214a5654d38f2a0c4c1a387d711e61e7a9c2c089010e4e12a68c14f07cd532e32a8672a97f1eb4a515285818600840a694b7250a52faa5ec84d10894a160618021029a274ca5980c529960f2494293932979533e4328844a997030c010814d299653360fa94c2a997274ca6254c9a4820faaa63c1ff0f89531694b8930a987185432454c18ad213e2942c78b0f5a04dc1898795124624642f5839d074a4a1447154bf93a624a2a5bc089010a15e42f152978b72248a4e9d4b3026e52dc4e99297018603140418085079252d60f394b49417282c2dc8a00a52f4a5ca5dc1e707cd4a5e0418085026252e40d281d7297a52ec1ce9296a97b25e42dc8982a97726fc2dc89c8a973020c04285fd03d206a294bc79506260e9494b54b7810602140ab81530349274ea5987ad01060214a5b81d703ce053c0ab81ab0bce1e944cb8a3513a61e3c1ce83a5247152de0418085296b04c40d254b3922e04c448b899f010602140d2815703d2269c3d285b9136552c606280b9061552be45588650eea19caa56c5790c3e1792a55c2d90412091aa54c0fb04024bf4169830707be0c7419c814f06b5529e169949ea94b2f6c5e684131775528e12f88f925ce0e12107c20f04221e22a50c78904220e6aa4fc201048d527607f8566a93703ec1f08306a9331a442235497821202daa4ac0810a161fc2a49c6310c763e9aa48c59d07fe09a2a47c62f0c154396317863b21c952360e683910315522e0e380d4a91303eca43c1c901a952162928464a9070b441519481840609f2a34c1c728d151fe32a921aa8fb19dc90cd2190f3d51ee1d083d2a8db0194a36540d8af25032a3cc6550ce951dea3080d5010a0e6aa3ac3a105da48b29f2d3e50dbd51ce3a394718faa23c2a37c6fb0e0212e2a36c0690b4d0d2e29287ba86870d0c3b9834a8fdb0a3404787ed261551ae36d84a4a8d30b541e4546785aa0c1aa32c5712449518e3c7922ca6ff0364017864326fe158aa30c08705b60352a2fc2df048951762fc81aa8fff11ec2c587ff00dd516e08d838f0c3e4aa23ffc7ff0249516608d92a88f8f1f1c3ee40b780ba02daa2bc055005951563328788a8a7034c0608247002e01daa28c1cb022a0532a27c52308c950de28e9436a5a706cc969813ea89b0e4493d544b85a60c2aa24c25d07290abe157830f81e202a2184c30f017e0c22a23c3ad064a0e52a22c5ff014606b2a21c6530ce551062fe8648a87f15e42ef543d821e062aa1dc4290d0150e637e87b6a86f0ff42305435914e230a21dc7050ecd10c62188019087550ce47294318faa1d2aa17c0f30151))) (q (ReplayFast.packedGroup 6 0xb8c30a87910f2a28c42e78c63078e26445428a831e061cdc4b48b6e93230e2c9c987950f22241c2e78c63078e28c41bb873516e64e4c48382e30e761cd45458a8d0c2a25a62fe81e11d56192a2e7ca310b9e0ddc1c59393120e0b8c38986150f221e543c589691a26264c4c88d010e763c5c66b85fb141e071c3244a0f8bf60f2406a8a0d83ee155432549699462173c1c589070e261e2c4b485fb0bfa358a4b4c38b120e18549fc838b27261dcc3c5876d0746173ca518a31120e1c4c506896914ba3c5c9258a0e941b0e2c9c98615120e0b8c51883c70b9e33d4323838b2726241c171878b0e26283406a861514b703f43244a0d941a3c5c52d4eab81aa07840798e5b835245e408792a89ac72d6c78b8b3299eb191c2aa946d01a928c61bb838b120e18542fa94b70af228c4a1f4c639a261cd468b45cf86ee0e2c48393930c2a1e443ca85e70b9e0e2ca7e85790c2a50fc4838a31a76614845184a478a421bac20284ba94634e4c48382e30c2a530c2d1946d03c24f022e7c2e30b9e17b42f58e5519ce28c45178eab16860f1c39d81e11366155406a45cf85c634047728a5b1d2629741e3873b0be603545ad903d1cc90e2e3c887930f2a33d45228a471d960e2c75d860f0f7e1eec4d583a3078a0f1c1df87130e761cd46e58d6301aa3b3c1ce85cf1d0e17cc82645cf8bea1e2c3b9876d0ede1ecc47c8855117e0e1c36e816f093e17821c5c7910f263b2c3ca8cf50ee61dc43b6878b1e2a372c1c583a3078a0f1c1df8d63073a3c8430186190f72173c3318c630f6623e442a8895070a171c12e849f0df5318e2f385ed265e396a2e7ca47148a03546b18ecf0b9e489472d870f18c6535c2f58e869e43291c52287bb0e261cec39a80d51e4217b4826ce5b16a240f62aa8fd383c226ca790cecf0ee61db43b794a318c63c5c72d870f1fa53c5e3b6876f0946214e47288c50db9173e76792251cb6155478b838710a622742e7849f16a2026c92a438b8f261dbc3b887730f2a1e4478a8dcb1d96291c5228cf50f161efc3de86030c361864389873d0e6a03541c58d63064a3b3c2df8a47148a0e541cb825d02de3c8472d92090dc23f56462889a9e4303542aa8fd504fe02743878f209fab03540138241031a0d841ac81e10136054c8bc438b9d9e0e749128e5b1fa61c3c6318f1707153f4e2aa8ecf0b7e3c5c1c58c63013a3c869e892549e2f05bc93f8b509e2b33d476583b71356186c3de873d0c32291c52280d503ee4be254ac8eb115619c2544c72b0f752a0624c933b093929e620a8a618caa19c24d9c5fd0c9526b61b2929e93570edc3df49a98af21774a1b85a8934f104c338499b896213ea4cbc65b2a55261e43f88b092071a0c3408055285923362f88903119925c638a86570db9255e38780a3056d2546212842d0059253e00a932c929b0e8410d82e90541252e044808726cd08de1b787a502f2543411b94e10d99242688b912b0db644c211bc0c5004609140bc950d06de08dc4c9895110a22a1211bc1792a1a0dbc0448083010e242411b894d25c21c0c37c894b056e0ae437b865105ca08543898747127e19ca4a6c94d018e03144a7873f0e2a46a211bc98702f254341b780c7018a0224043823722b6468c3cf88eb1156255c39f8a810db646a24abc0890106021c97087030df229e415c8651042a19ca11bc0c5004609140bc950d06de031c428823712ae1cfa11bc0c50046091442882372351255e11b80890106021c9708703130a0adc15c82e5042a1d1ca21893f914e234a11bc089010e1c4c38a8237131d24260628023048a0dbc544899712aa214611d912e846f1c0c37b417990a224a44d9823706de25c43ca89d313360e8c3cf89090f2a1e2c043808511d623a4421893f10ca1eac3bc87a91e423c5478b8345058e07fc0dc810902f124fe4d78957018a02e40418087127e0c2c1758fe3052645224cdc851046e26bc1b7897112ae274c06280b9004626a449f49099212266c4d349a985d60914185904d22360d048b5423786de214449489b30f1625c44ab82371352269ca84890911d626ac4328083010e456c1498fec93571ea49c289ac935321444cdd4f7122d24262f7899e846f0dbc428895712e2274c06280b90106004c0118245127e266c11b823b1356237c35c89a90466086c7b48fd301b240f4042909b0112442c4d58741121201e40dc872b0ff2443a4cdc9570112020c00980870046445c7ea912b051a0a4488d90fd0eb21d74119867f09ee44b489384c5133524560fa83e690a30dbc3d2885129ee245449d4851922a24a44b7839f14ee52d418987ad06de28d43c785ef10a2298488488e5118a540c548825f29ae0e8ca908a890f7a1c4c36f86510caa29fc3858a9514ee031c05c9529287615a2a95c6bd0d0154a60448083010e13dca9484290a6e27f2a90c7990cae4882a81c089010e1c0437c86510cc648843cc8a88a2132454494885114ee02240418707221213e42ff893aa21328d42a785b713f93f761d187bc94c30224042856d0ae24f545304851922a24a41b780c70172540ca95856710a21b1c8844851922a24a44b794b52a56031c05c8567270a2a4412f8a1314ee28d42f7878f073e0c4c3d6836f1fba2144a9082e5242954863b0870507ca29fc1d184170caa0e1433a88a7109d214612f839f06de) (q (ReplayFast.packedGroup 6 0x2ec23480cd0aca180c031859108da208c7c1806328da032c008801d0f6e1c3c38084ed12c609fc79c897ba61e3d9a1b6c469019a02ec2b48a3d0e8216f4524836d12f523f6234806900c623f47a08f491e8e11b44118f449e9323f423a8f41019601a40328063202240740b283e1107d3d060348f4108ea3d227a0c06900c63d047a34f638c623d8a47ec469019a02ec034806500c623f47cc901b1f1611b49be8f89203215a280dcf9908d2033405d806900ca018c97c875d0ad211d423d91952033139c322816a9f3301a47cc847508fa466a47ec8fd01c128c623d91b891fb180c23480690f6e05743248ecf11fa406c8b5875914623d0c49e4a3188ea4cb247ec4691d9e018c518847106ea525c47e4a3188d23b3c034893d1e860dd4a4b493d8c0651b4034806500c63d84a498f570b2628f247ec4751f51038649e847514623d3c49e846900d2038423d847d236a540c8cd40e1927a11ec7a791110c7e11a403480e12372208e3db84e7819a02ec273916b0ac9038649e8f4f222218fc9aa893d08f63d3c88886430c7e11a406680cb017601a42b2951121be0384870924b06150386034806520da06cc07080672266208c1a091ab00d2019c89982c1017603342b284c30196016400e87b923761edc80c870f0e0213b48d9827f1fde14348ae802f11f9544605d8469019a15947a7893d222218fc27387b6a9fb26ec1768a2ea36f16d42d68a32a22311a406680bb00d211ec23e91b723ae4744a7e9110847b06fc11e493d9e9e28c4234806900c624f47cc95111f4211dca818f96aa233e64031846908e211b47cd95039f3a05743274f9d803e00442fd84329f3301a40318f8b08e23e3a49ecf4f1f3a0194031864302d63d3c7ce893d017611a406685651f3211a405d80cd0aca45ac91a4f999f324cb603480631f4f3e942368f9e9f3318fc9aa4f5f8e121eda49ecf4f14623e747d383350aa6190c31f8f5f246a018c0348f6d00ce3ddc06580bb003a1c3c38084ed061609fc79d8f851ece093c49e4f5f88d2032c05d806700ca018c2368f751eaa3d7c7b58f9f03f606cc3db90190e161c3c2768f990d9e0c2c79c80810a121a2c7c180db047f093c11f41dd836607727d3c4e71e9e48d47ce4f67851a0a5c7b34a45948a270417689629f3b11a403480631f4611c42368fa71f3a4cb4a7ec01f00224d9e2728432a65b018c0348fa308da3e747d584711f4e11a406680bb22234d543db84e70ac923f614688fca037032c05d830ca033033405d875709b21592806c5650e161b5240ac01f002210dc40a84329e9f4cb481e8a730b76287a78bc06900ce3c5c89e4f4b88fa44427a1c47d23a528c6518806900c63d1c7a18f4988fa40627a1c06300d228c480d80651e86190c0b24f43a65a28c49b3806300d23d1c033900508d2033405d85690eba3cfc8064a3188ea28c279fc253129128c60318f4d265a018c7a58f3f1e8611a45188f409e8701940318f4902c928c603180671e8601a40328a311e9e1a4453594b50d6d3d263218f4188e23d2279fc0631e96019479f932d29fa3d0423885951e92190c51e54fd80c601940eb8164a9ef21c4437880d0fea001c09e54b78cb61a0aa5ac7830b493b2e7658f7aa9471b54369865b0d0d525e06580bb0eb21b54386830aa8770b1447dc07d11f550b69aa8568a857194c33853c58f7246b29b3c06920394cee2f39354a65b40f42de85b714654be623a919ca5bf11bc8cb52cd803e004496f527f8012112288bc5f7222d493625886f2a2db1c3c05184fca2d7007c00887070e0a10d2893c1b9292d445e064801b244e0632887d1031f151f1e3e3806ea2171c14340510986020faa4bdca450d7e25ea781cf031281440e23984792329434e1b587a2a1370dc43d1504d8e1a1eda81ec3730f493e1e0b5816902624932790c36718c53c5e034806700c611c423e8f769e2b3c542d585b713c53c564f685ad14793c0e514823b12e9290e4c08a6b047625224bdca4312f608ec4a24ecf819a02ec2b487070ac53b2e1278f869d7717e40c181a69b3b01a4033872b0d691fae3f58f649ac70a8c1834d498bf21eda67ac06700ca0efc192836099af094c1289102998f1c341168c9da8560cda631c06700ca2a3618e835c951709447d44a8580d2019c541c65b0d65297603480631f16094c8b64a31819a02eca88435f80ce01941db835e800b1f84438847308820014037423f858208fa507c5f90359273e1f7846d088126be93284609067149423048178cc61bea3f6c6a5293d1fae8698253219505d61fb84b88017175c9544003a54e0912000c381051a000c0ba800100161fb2001c817259a20cc3f582650006023a3f6c2bf0fd9264e2bd8991880a1e224b4c5f709524f122e7c0ed00ed0e2e3c887950f160e2c9c989070c2a0b8c2e789691322264c4d78c9d1ab20f1c50785bb1a79264e1c5878b0f2a1e449c989070b9e18544b48991077e339c17189930786283c2dd8cc69323179c2fd85fd0bea26441df8ae293231c4c6c18d491ade47f439a8f171b0d25a64d583b31939173e1c593930f2a0ddc2e789690bfa2b8c1db91fc92d31e541c593930b9e0e744b489cf120e0b8c30a8649038e283c2dd8990941f191ca369204939f273ca7b89369323331c1db8d9c92d3339c1db8dbe8b9f0ddc1c59393120e) (ReplayFast.packedGroup 6 0x3e8e19283589f3b0b941f54f99876e1ef27cac8d10e8d3e2e10d94429f0b0b4c12541278b16049a7c1c34f04910f861f081f89eff08041244f6d8cba1bfc3414f67a8de1bd27b1c78706b93d8618f8396888b0fbc2224f5da6c605b27acc52105ba1bbc39f4f578af2187c2d04f558c3e50fa7a8caed073a2c0a7a7c39d16092cb62f58b2c9e97468c8d486db22b53d2620b9478965b17cc5964e73a88619cc32a8e729e7f11cc79f4f478cb61aba7a2c0f706193d0e1cd82a324e1235e7a188d71f513d0e23a8f429e77105c20a8bb89e2f3ab420b8e769e2b19dc767c93f0e8d002e08e800a952b03b49e34a45854619fc4bdc203046525163c483fb1203199c01648fd8d4220ca410c20924f120563808669095e1bca3f1c3070e120c323e6c5fd1ebd01b601880e300d91d5e3ab8db70b5e37823abc5ab0b663702321c2730569139e169824689ab013c05241258f22194c54a879e806700cc50f85b3142900ce2dc85af1479006e00d803308ea0194031846908e211b47ac8f5509ce04947a744358bfe06b21bac197014d0bde385920e847f07ec11f41d981b6076214bc4eb26a9088e2c1878880673d3c00d80330b2a01a40328223047b18542d3422382420194031816503d22492110c3731491068e032806302d104967ce87b6803700cc032801b00c6024e09081688037049400d846900d2007c0088815047a024c23e917b0c8645fa049c469047a0494019801b006201a400f8011012608840d18f1704a64b943ee8821259a3d2c0fd84370cde088a110c06908d2033405d83751e863cec9bc40938126038c23480cd017601a4033805904423d0c7fa8297227e473416092e50fb61f743f3937f05ee475a14bc01f00221354219422181c600c423480690eae3c5c12992e50fba1f9c41092cd1e96088423e8ff2844307ec00f801101220a5c26182210cde10d23abc01f0022190e21984e7019a02ec272864528590bde0e094948127038c018806908d2019c0328011003a410c129847d20f201b483d87dd0fc61f9c3e681a31f660bdc2618093050e0a5c47e903e85ef0194034806720860b0406680bb003e00442b284350e8219fc17b8297207d068e06680bb0022068c480423d803601a45188125003601a411e8f1489d30bb41d083d8847b20540348469019a02ec870823d0c8651b427487570aca1c3c4a28a4512f616b44ae497b8b5a53f24a2c371128913a6322823d902a11a476784e907ba01a4033806521c2038c23d906d226646ac12982c1047913a623480cd017619142748562902b2054065897b1e753cfe8dc847923a53cee23480691e86139c518481580d211a406688151e764dec7a14f3b87c2032c41f846900d2007c00884331e2b11f423d91b4902b0f84274c7b7019202ec2ff920686eb3d0c2748a30824b0494019401b80d2018c0198f8b1e2a006a01ec0db0121006e031806908d2032405d801f0022006c2db858b0b763e5c219803d024a20542fd81f906ea29ca092c06300ca3d1201ec4690036007c008806900c6162c7cb84330bfe205200dc06300d2019409080c900363cfc7a38f3b007a3d740c6819702c900f603180691e7e3d1c79d80bb002200f405380a50e1e1edc034806309d613bc7d084771f2d00f6031806900ca3d5c08281b9027a202495e8f471e760484092803f007a3e5c7b68165017647c49d14f4780c601a40328f57020a3d1c7ae81b9269a3d227a3c03700c601a40328f57020a019c7bb80cb0192006c95481250ffa200440387e9276a04f47ca80af03660e440478f611efe0a1c146949b1f093cfe0348065142a169c306903d143e16f45194f1580c601a42348f151e7e3e8423b8f471f2d3d2601b81249e8f3e7440a4f458242059279fc0331e2a048479f8f4180c601940b24f3f80c601a40328f570c86164c7d14f398e6a1ada78ac5b10b6a297681e8a7292f71d6491e496380d2019c3594945819a02ec3ab900c927b228c40841b780ca018c0db81c11ea123f633f823281c303843fd482384be47d2070c8a30c1500ce234801f002200cc41180e126ce01a403188fd1f1611ec8ca48fd88ea11b47c440e181c2180ca368373236e28542dd8a4890470384301946d1f323d041b6815d104624f4234806900ca3c5423e90790b262852411c60306da51b42348f150b2228521b6c15d0c9900ce07088fd00663e647a0836d1046180ca36806308e216443238a3d02ba3d8a411c06900c6180ca3680651f423d5c31785930c8e28f21b6c60328da01a403284751e2e11f483c917b0b262512019c96308ea258c234806900ce00cc23d8823226500ce07088fd12c629741b68469019a02ec034806500b225ec7ff905308f6038c12982c120da41ec2739355066a19142b2903f2066135401981b720ee01b4a4a87da92f723f44b1846900d225ec41190e092f7258c12980e10c0651b44bd436d8c0651b403484751e7228f41b68631203a05748764f3988ea01a403380650b2616c48298f3f20850db60348067147a0db4318900502ba432252ec96311fa29724a2c2531289297603480e10c0651b4033806508ea417c8948a5d12f7164c4a2496381c223f4234896310464cb24b1d3550c0651b423480cd019602ec034806500c6004400e85651e723e147ab85930f6e1c3c38084ed12c609fc4bd8f3a9e73)))) (q (q (ReplayFast.packedGroup 6 0x591eb2385f10bd2393ab23ce510bda3a2ab19d63324e21a0ab22c65b0f11590e6f985f11c115906330865f2c3545ae30f916aa7cb4f943cf563f8f2a1e44657563d8f561ea4748563b8f2a1e44671563985d650cab1bc2eb053958d668685b7199158ce3c286612b9958c62f785eb1db95306a608db6ac5b0ba41e856299dba15c474f54c18b7a363aa16ccdf0b7632fa90ec083011202e406394c08b6358a490e942d0b6157ce01385832be558ae00e821304ea0352b14d62d2c5658a2b17c5e91d2958b673f8e9f0b6a3822b15c5af0b76385a011c08500465732b14ce370b5a3b1a2d8ce890b62384ab13c4bd2c4b147c29087baac47195c38a86deac43071c0d3561f872e0e640439610ac3b02140438398ac375844016961982fe5732b0bc0c10c555856638930d18c9584e77486051da15846195832d00594eb604293acac1f07940d680ed02c9329e3ca8793194d4a0e1cc80872505583606980c10615582e1d983e6ac1348249868e5cac0f3c241768c86ac0b1eac3d48ee8ac071eac3d48cfeaa93552427d560185a209fa941c3b325060e64affc2dd0f7957f63c9879519d9573e19283bf2b9e0d82afdc0d30c5557e61ca90e10f1157de1d987beabeb23e444a9208abe70cac3308788a5af017496b55f18a6614bc71555ef894639daaf6c1eb07d10eb61d683691f45565e34095970d1154a63859528abd705bc2e655e99072217c1e883d90746075c1ca81ad04ba022c14f55e783ae069aaf2c325077e0e5aaf1c325077e0e52af0c8652bbf21741ec55dd87ee12faaedc2e917e157662b985c6abaf575c2f685e91cdd575e76e85f11ccd57563338788aba72d9c2f48b5caba323b4ac155cf90420e52ae4c7832b91555e1929557021e0e6aae6c39b072e0b6c13f55cb960e17a458455c984821adaae3c7050cb61ae434055c5966a17c45b3423f81ce08faae1cb090be22c02ae0c2e924594dee9bd827eab7f33742f48cdeab7b31442f48c52a7db1c249f655bb967217a459d55b98fa61e7a3f1c75f0fc61d9290cd21914c156de10a921aab6b15bc75e4873914221caad9c2450d6d55e6abc84bca6f719849bd540d8bd617bc76c489fa81a227aad8c5eb0bde2d52ad2c5152b4956be02a8436ab5b05bc12e839aab57086c90d55a98b72388aad3c3a111fd397e2f585f30bde397aad2c5530979568e2dc8d04aaaf0c941cd95570319563e2fd958eab4315643b244d38ade1f3a14dc4170be6230c46388a710fe3d2414d84d2ab3f17bc56e559d916a23a2acdc8f111761a4a9fac1d727e9566632987912435502e3448683085e502a98ad3150ecd565e3c29270ab2b218c98245db8bb61e22a07c579281d564e2a9864aab231afc3d1558f8aa6191aac6c5530ebd562e22a85a0ab13153c360875e90a71c4c42955878f1a4beaac2c4d3130e19d2ac1c7910f3d560602680aaaaff16e45b04291882e1e3c47f88e3242621fc45384d305223d224c8c40313211b263d186bf0d9238e275fc5af0b723afaabcc0d3018255e2abec0ff060d55ee4538f48aaf30c1cab355778d0e1a0c3638432aaeb55d459485f1167555d62f985ef165d55ce02680a6aae30b9415a556f849e0f42ab6c0f3014d55ae36086b4aad30e8c1e855678a2a14843b155658b0206242ef55638a2a12eaab0c4170249557e1df87beaabb16ac764555b87fa147425d55598b5e2d22aabc325077a0e52aaac5af1d85554e1cd8395039a0632aa8c01b13d9553e3d486552a9b4984339554b8f52195442955498982145427e55479186229c53054f9a9f2230aaa2c79525f5550e2a880d4aa8315ec016553f8296169aa9ec1df01a954ee1df87c2aa734b443b155378a561d12a9ac7a90cae1e4442b94dcaa67196c35b534d8b1a224c458503fa07e1da43b586e31faa173281fc8f9269a225481f55318afa00b2a97c5b90b7638caa95c5b90b7638d2a94c429132d54461ad8115839604540c6550381fa15a2a74c18d072d52664c984c0a92f10242c654958ca653a2a49c8c1291f23443a2546f8cae4d32a2dc0ff0619512e1de835aa8830bc4556542d8b6616f4702541d805a0cb4a0ac57d0f11503643183d0a62f03ac98b53c7a6021e7a945d28b0f3d4ef622a8f569ebb3d740b553b9803a032c142537f9172230c371537b84061a1a9bcc6b70d621b0c22f537788521a1a9b3c42f045e1a1a9b1c54f0d8e10a424b52d380ba4b4a9a6c7a928394ccea1a8672a65b16dc2dc8e3ea61f16dc2dc8e48a5f30b4418652cd8036277293ec78d242549e610482d9050948f624286b70d9948762db85b90b563882909c7a90caa507272dc5fd1cb500061618000905b036c9dc4127837620b2072c03f024d00160728004a40f1414a4751f183aa516a1f0c0fb07c13cfe2958f3e8c871c0c3214a3188ea28c24cdc5f71335475e0f49440a36f1444a4c51ab806e023a8d4c7072665099616482648fbf00bc3ef501d8bf240727c1c20b1f05291602a8a44807b00dc01e516d8bfe45b2498c5fb1261465607b944aa2d717e4a0641c983924dda473c05d11cd44fe37f94148017073c0055129826226b22e7c0430b9d44460e793bca1c31bb493e50c985b24872821c6570dc540fe3bd85cca03b060c2f0501b8bbe1e1c1cd50198a4e404616e80d4a01b07bc4d95005840209127ffd213053d) (q (ReplayFast.packedGroup 6 0x59cc0118a511cde281cb20922b0b5e5a1c72c4a518f1e0c7cb3980232c9e227447f83a123e6378250ec3b327de57fc13f489f863e0eb4a8c8a09033a0cec10a8e5f113e2874b1e8e911b7a31647298bdd25260e841748eb10f16485a50ec89f075a287452b8a2114bd287644f9293143a16e46434a1d9cbe0eb444f87ab25260c7ca8c8a09033a0cec10a816f143a29446d64a1d913e4a4c50e85b91bdd28763d5878f063e0eb4a8c8a09033a0cec10a8e5f0b720e845ff8a1985d2485a44fc3ad1cbe2874949889f14325a2cb40489fa526227c62e895d0b7a5a2c61c489f8f524a4c18f95191412067419d8215113e395c6d08bcd0f160e8417487b3245a20f46e7c3a32d2e0a7244fd293063e28240b7876b1b8226ecb4594c08ed7128c3d483a1207e09749f783a31b9e1e2c3b58be124120ba444f4dcf8742219447c88ff245a217444a887f051a51ec2e5863309a1287650e9293075a297e52f86c70b6e31e62dc8e2c94bf16dc2dc8e2d14be4c4250ec7a9063e0eb4a8c8a09033a0cec10a816f1cbe28745028c7914a216e46264c798b7236c2528c78f0742219447c8825112a59543018a892abe16e45ea8e7719b2293617491ec94431b1418f8a0902fe008c9889670943b0c7c1d68a0902de397c50e83ad140a288436393110b7225b2510c5b70b72311a50ec7a90f1e593c44e88ff0b6e28141d08a1d0d8e4c442dc89d0943b16e46cf4a098e0a4dec3639632940b1b143d0489b8e261b8630187ba875b0c7cb3b889b2c9a1b843c58e5f140a3b6474d8c771cd637741d094ff10ca23e43d9879511a2225441e83ad1a11281644d964d0dc2397c1bb8a0518a628745108e9d1b6e55a45ec4a05913659343708e5f06ee28146338a51149a3b6c6e7956917d1281644d964d0dc2397c1bb8c7923f628245028c4b1b4e2f3cab4c78b07422194468885d05da53fc98294330e8e48b43ca81b50a0e03a438c83aaa3f7128c72f86e11136593463c831f2ce6008c18491fb12ca30bc5c0964105e216ec61f956918ea53e63c894f912e155a635e8789230a100c25f51fbac9a1e2c18f967300465984b4191f3938e59044e385af2ad23712736c57b245531e63c5831f1cda31e46ef83a111f22254b27816f1d2749c4733489b863e59dc370878b1cbe226c8f985b92c7a31647298e931b7947ce2dc8eae9d270bb4299967e91373a4c3d486e10f16397c44d91f3189236841d0886510ba23445e693050c7647da8f9c53323e630ac5be82f10e96234c476879f22521e5460551f38a665a4c8f9874b11a644a44769509194947ce29987a90f1659fa749c6e123e616e474951f38f521b843c5831f2ce6008c72f889b1caa28bc8fd84a32c8223e444a91f31d0e55a63c4857d0af648ac733c1310675226e2dc86e19cce55a494183b32b2e05bc9f78ef91dba39bcb29825d11362314a8786e0aad3399c9499431ac9a397c77d8c7b1d3e37843c782ed0742219447c885d112a594c0b795691ec1399ea188e6725263ba2733c31f2cee399ab03c62b0f81399e3d494311cbe4a4c7338c711d2a3bac6eb85330f1e5a42a18c31f1cbe50c4b3b87ab063e4a4c7588c871cf237bc3c79607074204c419d8215242f48b4b4c9216a8630c7cb3b9430ab2f59f484d5431a862565c9498c5cab2f50c4acb87ab063e397c9498dc11cae0bb41d0813109460cec938816f207e09749f783a307a248b442e876b112e4822b49c2ed05d62ebaa18d597063e5a4c9498c35189a14cc098833b170e49c41789430ad271e3cacb87ab063e397c94996931b620bb41d081310f660cec41e8215245a2324b4cc3a32d2f09749f75693863e14ccb49813106762edc93882eb286305bcb27943111355a5622786aead2714cc3c787ab2d230bb4b3f561b8e265352acbd59725263acaacbc31f2ce6008c098929306762a4cacb82292c821814b0d96871da55a3e2bd844d080d51c6a38874aa9ab0bb41d094d4ad1b0bb41758bb2ad070e8447c922d112a0e8cb41964ead171b1c988567786de4bdaacad5950f65565e2b8878f1be23224b3b8e7aa6230c7c01196732c821c14acb942726221a0ab44c51f09794c460bf9310ad0f15ec3c456858a2a12f2b41c16f1ec15a0674a85bd1c0d59fe1d09432acfb0c7c1b88337067249c433e819d0f6d59ee17688d4acf322542e4567787424892b3ac8952c9d59ce09a8231067559c6a8c8705033a506c19d87890cbe48aab37c5330a5e3842b36ce9305da3142b35c4a32412172c3bd965b8c06596c36e5669894625c2b33c2ed0e8d59962168684919f22d446756638be639b2b30c2ed05d62ed2941c3b32505597e28f84baa6f70e6c1cb82db26f5597612e86de8e93196c3a4565b8e261eeaaf3c16f2bcd509e3829426ab2f1b1c38296332b2e0cac1968950ac971cc42a4875eac8f1abca9dc2e104893bde0a595ce83fb07f43e4882f26151d2622a86ae875b31dc2b895e52b9e578c0b7817b2c9609749ed85c9075a3bdc3018ddd05da54ec14f8713098e1d2272fce5f2c8d596617683d8acaf05bc0d256558ae2232ab29ce6f2c523b749048ef8aca3069c0d580ef0151593e2b89208a6f74dec13f9447802e00ac21943ada88e20841d6564d8f561ea476c564b877e0c94aaf87bd0e624384315859b0f115926b23963d1ca23a2c74d84a3207d) (ReplayFast.packedGroup 6 0x532c767816f0722593c9ed88b3189a1b6c431854122a618ec1eb48698c4e1eea14dd293074645acb02831f0bde1e3414d88690742553c465c2151ccd21a68b596050bde375c147828b90d20a263c6828b10ca23e4aa788d1117e1d1c144969a90d316dc6cf89d1063e586401187130e2a37b422a8bb704360baca6588a9116622ac44a882b11a2095c3a582350a5614cc35b8db10f06199c33285ff294200b40b780a108565a849ed429b9bde0e8491682e917fd0a3e32a8dd71be24da46d884a3082e0a4414d86e3051e5612145c28b11a222ac46094cb051e5a6a10fc75722d60eb418f8023043e4a0c1d995f702f61ef49f78627143a1c4caa182dd21c20974410801d040658acaf6833b03d606740cd83e90f6e0b9498f871109ea10241508c591d5e58cc5ee42a1aa8e5a6a10fceb50eae45ac10f87b10bce17a4ade8e5f26d20a8477b8cdc854336d4b36831f0f2a1e7c47681312bd1087e75a87571dee0c7c43491f327de09747b0816f22d658f43c6821f194a33944b9897719ba0e8450488f92426227445f84a32d36332c38985ff26d21f0c673860305da3ffc15088cb28665a6401d82190a6e23da10fd16b2c7a1e343ca821f137236f210fc79522d658f43c6821f13730e8497d421f8f2a4fbc12e8f6102de26f44dc8db52a1223ac46092e927be128cb5b85bd043e086447b9218a5d3225c46085c92a3e5a6a434c31f10d247ce62c8c0b0caa1e5409895b7067521a61d1916b2c7a1e344348ca5074248b41748b8c90d31e348b5963d0f2a4bec1d087952d6e0e8410d8bae883f21a420f4eb58eae4a4c8b58e950bd23ac4b1e8eb51d870c7c94183b32bee05bc3de93ef0c061c4cafc825d0ada5a6c7ea85c89d6b0c7c2f48c5d0f1a3ad42b68ec3074657e43de4ec39b820e8491682e917c13ad62f48dc11d261e3462e8eb11412227418f821524e205bc90485cd1cae17fc15093691d653a4e18f8e668eaf1d5c528c31f2ced28ee12992e88ed71e343d493108eaf3a4c3b5929314a228ec9b48e5f1cfe1d5c75a85af1d863184b098e589cff3be476e8c7b1bc2584c7374a3b94a23a4c3b5964d063e4a4c1bb8e7f0eae44a409895fd0676085451d947f281928ee2d78ec51d86318451d8a3f2ad22f8a75ac5af1d691d5e3ab8dc49cff2944749876b2c9a1e349498c7b2862378477d963107422194472885d107659640eb813117ea10d4045894c94a34a4c3b58e9f1cfe1e4c74d865518a656ac5ec476b9d264a4c52893691cbe1dac8f985b92c1216ac72e8ed118ca584e1d08290ac1316ac75e51f38b7239363ab8dcc8ed73a4c52893691cbe0c7c9498131067649c40b791f32c12584c2d98e85189e1dac72656138b6639f2b04ce9518ba3ac43b58e56a3e737042d98db294a33a4c18f92932c2a397c098833b042a49c40b7969f23e616e4b028a512d6a15c4b0496132ca947ce2dc91f2ac2b3a4c18f92930bfe5a7c098833b042a49c40b785b90bde58148f98a512d6a5854b2a93db261a584c1508ed2ad6b1e3444c889d114e23fc1d094cb190d29463c68ee914a231c28f9cdd71b9a47cc6f7569f9d260c7c949912902620cec10a927102de05ecb4f83a327de080c13f80d305ba581ab4fd63d0f1a5ad4b4f879529ba22ac44b921b29961dec7488e850c0a232ab5bd47f1b795a7eb4f8ce7194a51d460556b59d2a31746e08eb30bd251d2749c183063e3a4ab59d03f28f157b639982fd2bda0352b58c417082a3802b57c417082a37e29f8d3f1099d4b7696e88a8ad5b128cabd42918f520a42ac2c2932b093b3e1788ecf29955aae10d8be8ab5b56b42e65619804e5862b54c3a1245a51d41748bf2ad4f1efcb30862aad4b028421a52c181124b02b51cc53074236dab50c49f09e95a0632988568523128c148559186ce5642a6ac2ed29aa18cc1ec533385e21d1a14ac215066d0a2e32a874705160a54999969a8543127c17683a10f1a1ecc41e82a10116232447288af28f21b6c204968129a95a7e2f795bead3b17bcade569b8caa1b7ab4bd69729955286a5095ccad331ea49308a60ad2f20f44594fff87420bb47ff4e8d8bde17a47464c6d8f561ea4636569387425a4617691f72d1728141e8493f927e1d2ab40c52b09e9539e472865529cd59fe1788c84acfb195c3cc87152ce308ec34a56618f7a594e29387beac83054c0ab81a68953188c25485e0ac67086c78a55f384763c62ad3c62708a2169aacbc51f0c55550e2908991098115062a09542aaf74f6ca4bcfd50db94dee228873e912322442c65311aaf6238a90bc57323f71e6c9104891912222bc53051f38caa19cc986903f912a22a2745d3a704d1297e3c6954e94a30e84aa74a21805657ca50cc2e100050eb618f83ad03063a4a504c7a92b4d0eb699183ac940b1f54430489f8bd615c419d86870242525a1d6c3ad2a32397c18f8a09033a0cec10a8229143a227cb268a051db23a6c63b8e6b1bba2fc43c783a1143128161d6831f141254640ce833b0452287444f964d02de397c5028a1f18a63a2c7288db717b2288425183a105d23a7c81f878b04ba48b41d193ee940b0eb418f8a092a32067419d8229143a227cb26817f2ce6008c72f8a05149e59049158a211dba16bcb438eb4940b0c7ca8c8a09033a0cec0bf816f140a29444b28c7b0b765a2c61f4a51863e))) (q (ReplayFast.packedGroup 6 0x56d474a56a182fa177ab4fd56709795a5e65c8cbf0b72332287ed66d0f113dce45f86de9ed30fd4b364cd79ee63da466b90fcad0716f469756798d061e1432f8661067659d6097802cacdb0c84191802cacab0c9cb2a5659988e31ec2db8c5caa6b1e2ca9a4f818af257fa7b9cf731f015956194802cac9b14642b14f5b9eb6165c7d2564985c2091a7b9c255049e3dcab1ac17d03be069ab19cf9122e6094c897562b835a06ac0ef92a8ac5308b415d55178146545ab0dc13106795866b1a8ce8ac2b53046cf8dc10b6e3782a60d4c10b7616e46ca561383d2193288dcd7123ea340a7c0d11b19ae3e02088c11102261e22a9ec1e52a7958262ff93beabff17e42ee55fd9aea21445d255f7813206a2afac1e101aa026472d55e98b02177a9b7c5372be237da1d7c3af26dd576e008801f00c601a421c8494ab9f15fc25d55b78a46126aac3d25527a2129c92d5585ab0a16ec2d78e1cab0b383c2da8e84aad3363c2da8db29cfb39f42dd85af1c2939f673e85b51c0d484e2b885eb24255576a288164aa8f008c2fe87b72a8e193c27681310359551e0f48022aa8b113424d49a78caa269aa6ac25d29a9550e0c185e2aa3f5acc90454d5893e1b8aa3fc3f508c550c62a5855f28ed504632a86dca81b0ecc1ca540389463972990c1e90c9d333e2f585f3199d398e2f585f31cc54c461de9476a5f715c42b78dc29d87105c76152e98c2a2a22942c1e9298547ee32a91faa3af18548eb52838c1e5042909d67911f147ce0118fff8bfa1eda77bc8b70d253bc695d94429db30f0c0bd83969d8710547014e81882e3a0275ac3c11d5f1ccc3de4e8da88637b2740c4151bed39fe2fe94030f7531ce3cd932097df15c42b98e8897d3075c4d94a678e2a0a22531c3c12bfe0e52528c5550a86035250ec5eb19f1282617e83ea93731b747ea85ca92ef1ea42f695f492e71e24480c665120123deaea802c8eaf1e5426946d9805608ca269c6552b550eb62d985b9189d0a6e3c9879519d50a4626988a8843f20dc42e41958af65152011c3ad0046065410f8e97063e59dc1d68bef075a31cc77787a905223b542f58dd914ce298c3c583772ad20ba4778968326d239a2148d16b1d7d087e5288195075a008c2dc8291043e3a32148cc551d460a448948ce085231e2c6dc83a10f525512147c8ed2a11087e8b5819b8b663a020cac02325260eb4753831f2cee0eb49498c7f1dfe1ea477985ef0f1e37a41d08a0910ca227442e81951dc215c40cd8f6127de05bc12e964f27b659541478e710db24da4a6a8f0083370e841d1922d05d22fe20cad16b2ab9008e3ab8023043e0a44afb8627250605ec04283b30f7a45ac1d6831f143a4fbcaa195f9003a080c13a859b2bda0cecae7819d033606543db83e90e224c7c4b984f518ee2fc4684840904361e54a3e429180461d5c148829b1dee304214dc21f00460a444bb8c7685230a6c10f875722d6008cb26878d05223d840b789b907422fa476c940d11ed2fa69f7825d17d217ac72f93691db65aac4654be98caa0e849f7825d0f1a23e445f950f0dbd26e677b89b885230efc1d1916b2c9a1e344dc83a105225034aed922c85230e841df83a30f1a39fc75793691cbe57045f48291179d3abe76d85eb2d5139fe1d082ed1cfe17ac67c87952b7139fe3c6922c9373377465589778caa1e54adb8e9285371d5c8b580232c9a3a6c50f8a2318a60a6c94183b32bee1ef40bd86270e2657b474e82890bce397c4b9c3b30f7a4a0c0bd95f70c4e57b4389916b25260eb418f8a1d27de550cafc8203042209d412e88210b320cec39f82a10d66066c20486d50a8213d2465d69711910a6e0118db72d46314c74d821f0eae45acb26829b1ec24fbc0b7825d2c924da474e82ed17b2086cb4b829c853736dc8b583a3077e337c3ca829b1cbe4da474e888d85da56e214dc3bf19be1e54ac3421f8eae45ac011964d25263be474f8edd2c5258c410f8ec325263be432a8c7b0f1a37847b093ef02de0974147c3a1141223e444e88bf0b92547c36f421f80464a4c74f875722d64a4c1d98de1074658c463d964d0f1a39fca3a93691df5008e3ab8023043d0a2e3958a890ec24db43af40238bde45ac94983ad063e008c1459283076657dc0b7817b0f7a4fbc3018627143a57e416e90e110420074101962b0ada1664af69267067607ac39f812107d21acc0af931f0daa12542dc84090b1a22444468ee9112a5952145c5b9063e45ac949829b1ec24fbc0b7828b190e31c432a828f19124da43de88cb18990a3e12e85ef02de31c42b88c8725d223443de8c870caa31c412e816f0e26550c16e957b05421d1413f84a3081214ac1018c4d067617fc0cd84f485170a6c9f7825d1ec205bc949916b2c0a17bc3c6828b051e37bc77483a111ef15c447f87bf113a4a12147c5ef22d61e3414783a111f222fca87969a91971c4cb56428b9ec205bc8b596050bde1e341458def1dd20e842b8886511fe217444e85c92cb2180c319961b0f850a2e8b596050bde232c1458dd691974fbc12e831f0bde1e341d088e51076232c464429b863e45ac949829b190e31c447b8c8926d2313420b813106760854938947902de59d445448f7a52645ac14d8c71190e30d44b683c107860e8cb02831f004617bc3a085b7188e04c419d8309170e085493882f12d6a) (q (ReplayFast.packedGroup 6 0x29ac066806900ce018c00f89651f1629943829363140e0d7c521892d0f6e17e452784b92286128c5368725227d038601988c1003627b45378a6b0f16032c05d806900ce00444e380e1060e25948d483a105d2281c054918d224645fc7968fe90e261c943468865099629b2070ca6f14d61e443cf88f310c623c445d89c70066242c034806700ca018c02c8cd70e261c9453686570d2a1a4c521823919ea26941ce831d06c20e8c3dc83d107a60bbc12981d71f5606dc7ad850f01c1335e019870914de29ac3c8879f11e6218c474884311e220a44e3876105ca2a144c08a4323da08547ee8c63868a0c44733892c950b33d43de89a507465a42539c70906021d82537c033003627b451ec6c11b3900ce54280330f4229ca019ca3d130200cc5374a3d950a28f403480671e4244943594a85950a26041b28c62950b29bc51e801b13da1b0c5398033950a299401987130f2a1e7c47887d50e8e0bc44e3836f14de00cc389879f11e21f543a382e511d622ac51e806700c6335c10a94cb0e6a29b2542ca3d150a1af4aa84a85950a28f652e8a6f14d600cc38987910f3e23c43ea8a3d2666271a51eca6f14d61e44019879f11d2210c47887d511761c4c1af898114861a543be834507460dbc1f282e50e8d00ce52e8a3d006629ac3c8879f11d2210c7cc898114863f741a28313134a0ecc3de53f38e064fca019c06700d200cc35b4a3d80ce01a451e86b70d6a006c4f686c3224b29cc019c06900ca52d40194a3d94de271c178806900ce01945358a3d148640f453987910f3e23cc4318cf5134a0e741e883a306c21e1c2d28032947b29745358a6f0176032c1868067138e0bc4892871514da01a488f868f00ca41048c680cd003e1e7436686d30f3e165489f865d0dfe23c451e882928da187c12b84b9042a4dda8c6c06900ce46348bf869122455b5e2048494ad230e741e8435f86c60d7ab04c58f006628cc2d58a72a7a312f438395a527a1580e3569648800b140c002450b8c06142aaf4c6fd2dad56ee0519608926717ec49955438bf2550a254c5f7095156c6ad895baa6cf1c3c9b3499b8e02266a8d5c0db235554862fa96d8a9ef17e4af442278e1a089a755c5fd1d5552be3d495208ff302043fc484180ba210227bc05d29ed13d627b87b509e951c60d996c0a24f01f48934cf3808e4a6a66ac78d295d0be617f82f901a932c62f688e2993717d4b7d4c138cca117a5ccc7bb05c61efa4c4d6f913121864570c51b0f752626b81898906e634624c7c73d0f792626b7c9711196226249c98cf32e1e345c3c9852b17322636178898ba8e21e7a4c4d6f915c2263cb8697131a325c5c4c486490bf633942b285af19e6241c17193370e7e11542d34989ae2232c4b8b8d1707465c4c68c878b2e1a5be4295862d131e26344c4898b0c06183c30a861b19fe580c67980d50ae60af41e08c9b073a5c6466a969118261c3c91a5719873a17b447f87b3245a227443182f30b92171c1e9817109424b12b8bd7131a325c3cb7c571386e65c0ab86d7032df2156c66283732e1a3462b88c36f2e075be4570898f13165c0cb8a9713198a151cb8883e6ae2b4e4c48383bb0772146c06a80ff07d55c4e3d28d190b6a33cab88c3bb2dfe03e47ae57038f4a3464b7c97032e1f1564662970d8b763392b85ca890e56212435c936d0ec15c1e1458848ae071e9468c8ae12e0e234c476879f0f2633ccb8194c2ae0f32c4b7c852b1a2e5c1c3a5443380a610cab7cd70b120e5be4b86570bae165c3681e8d18ae175c2c9c996f8ae172b843dc864ca7f3071c17193f8ae1303f4976570785e22e629fcc1f327f20352570c1e915c10e663de82dd14c60e6408d818cae0b07dcb7f53ffa7fe1e7a1eac3a105da0f52a00c73128015c0e2fe8ae0ae030f94a44c2d729115bfe1dd83b901a95bf61dc87bd05ae4bd2b7dc60f0c955be667285af19e55bdea978e0f0b7a3a6ab7ac6f52de7432435b56cbad960c2a27dc083011213eab78d65528295bbe0a2835cadc30e941e85611ac2200b4095817f0afa5b82b76c0ed0151280e2f585f31405000606e8000add71a24341865f0865590e3c2835aac33590c2f785f31bf150b6a169618844f19841138682add3044c0d5472f8e461cbc14256e786524aa2b72c4a328dd55de3309576ac3f00b40bf961eadc715ec20356e1828e047a133c2670fe55b7e15c82bb05f60a12b6ec2012549515618e94548e531ca4b658762adb7097c14e5569aad216bc2dd8d90adb31834a1f44cb89961b72b6bc7230de95b56042808707355b4eb698e9f0be2395ab69c5ef0be639baabbc7052aed5b0e04496c2a54304c495056d183aa0e5ab67c17f025e06aab66c0b9018a0c1aaf4c1812bd15b2606996c8ad970b4416b86f4a587033c96156c981820c1ab63c31f0671158e2b18762ad8b073495454039d7a500c76856c387ee00b2b41d6831a6a16ec6a856838b725a0a25fc4bf0cbe0fdc3435577802e00acabb56c1820a04f28e5c3010575142e28591caad7f0b6c14256bd880612e2b5dc06503a20464aa0814ca85b50b42de96969cdb5054736562d874258b2b5cc14b254a0d6cb5bc2df048d5ad62918460ad6717bca6b56ad863a1e22b55c4b7227d5aa69d088330ec95a8e2fc858103025a8cb2f85e2ad4717e4aff85df0976060493255b597de) (ReplayFast.packedGroup 6 0x288a501c783263928065018a1b0bda2802bccc54f0e0e1d7aa4bc4a3292e171a23fc0b92b8e1c143af876108fe4d5c272937cab131c1cac45797818a030c1e48848af2b031c012872b120e1d7c2ac845e92971c0c4a5554b8f1a552aa6cc25f28dd205e0448087102d3dce3c286ae906b5b6c12f8f731069454e97391f4a2a3020c04394d889f71c2c90e842909f53f6e0448083010e0bac12f8fdb22a21324263914d091a454abc9c0c5018605e41e447e3818a02e43f1572390ea5c8a9a2c087010a4d12b9ec6632e795e462bc85e4a8171c2ca05578f8e161a02576caf30bde2bb2b7cc0290afe4f54b7c85dcaf1b2d142f78b66af1717bc59e578995e217ac576578795e217a45795785810e0224970578384e6190cbc0c2b92eff03c4053577d8c3e1eea46ac78b11a95dee93396c700a259c2bbcc41714c15ddea868178917b1f5c45e577583de192295dd2bb0ce15dce9c989072752530c1dc83bb2e11219e4358866aee306fcb60576fa802241a9ffc79527fd5db6313939caed7157cbad57699d4e4cb477957658b765d92bb3ce2f265a382abb2c5bd1d2d5d8e0ab85a2aec303cc076849aaebf173c0b2575d83d21922badc1f30c9d5d6622e85a69373128c2f689b8aeaf1ac435b84550da95c0638186630de959c6139827b046559863cc9670a7cb195c38a93e4abf30eccb3087bf2e021ef21c9c393222257e2b80d7012c155d5633197538e6a1bd2ba8c39d074a47d41e8974f84ba55c2ba6c1d50c555d2e1d297498f5a0e74916423985ca08e2ba3c5e5278216a2ba2c25f1195082e16f92b1048a082c19b574385be000aba0c4030baa1302b9fc11100595b6e1cf96daae6f1e2435b92a7a54e5cdab9ec7350d5d5cee3898f98ae731b548e0573785be0d4c12240ab809602aab9ac3a107a15cce1908336ae631c3411694b6ade35bc4016570b8e561ae4382970b0ebd52262939488ae5f1cd43dd572d8c521efab68c5270a3e4f32880c1cf2da13dbe39a86b0836f08ec0db4ecba2023b2c7b75101a202094c1289106a203440412a9122837b06e40d881bd206d3dee5be82f118b5093e1278f7aaddb17d42fe818c8087010cb76572b809a50ba96ec5eb0ae2195420b867109464b72a7ac57329e9176e2ed839aabd3198caf457298e161a22b93c72327995c962568406a8bf08041ab945eae4706d407487faaca7594c39f572185ba0a12b8fc799047624b2b8ec51708c91f668fa83a50fb15c6e8869173049e44ba8f2d6ff0f7d296e52d8646a287450c8e6869123c93f661298fd8ae330cd41f55717821204f2b8ac6b314321abab89c20f04f95c46400812882eb147c0ba570f841e49ea812c1b520495c361f98509088500be017806eae0702f40688564823304640a656fb86260e1ab7cc1cf03154d6e28385111fe54c0e0d99303027500e601c809085b303a49ad420984120b6412256dd81ee0b4c1864eed9dda3a842dc8efcadb314741fe8268ad734ca4b48c31d06c6014419c490b8dfe242a9acc70905693e061a48f8100ba4d62ad5c4b127a9559e2fa860f0bbd5546170824aa9cf481432654d183ea1854b8a864ca677052c0b5531d8e561aba98dc5010a794636b36802d025a0ce2892c365224929961b2831d2dba2992892c31d150a0edca68835aa22f156424e4f81868a0d240df813c9eb71eec30f8f218a3e12e267ac7870b45335e098960e98c746bc8bf8ff524f60a348b14727aace1c9c3794a8586c64a7a537c363273108e632a88af118a08e43394a6da9261b72535c0552d8529961b296b894bb187c7c04a4f8f1a539a521c2150575287e5e28bc70e2a2f22503c27904d6008a0e1c1c3031527b6075931a939f166410749c7a54e09224d2d6c724f526060e085932d81259628789ce929303e403181d52639239e04382d901a91ffe28483f308810a06140827d04221bca3f2c0310ffd00f601e87e511cd242e32e86f48f8f1c943b044cb8e4a1bd21afc66327e50c56438880d02790bbe37784ba836f0c4c1a240e188de470202cc84d070900d603480650af2187c2d44033929229745378a6b0f2200cc065801b13da038436381b70e120d7c4e3879f11e223a44148843006a0b9441f875300b2260452191ed125a08544d287b718c60e8caed91171ec101663c8879f11e6218c5424035806a33d401981b706be271c2658709134a1eb41ce8763006603845378a6b0f221e7c476878b2676238a01ac4cb1fba29bc535879106be271c3cf88e91086260452188f11176006c4f6803301c21b1c53286530d2e23ac41488ab121601641a28317062a00d410a8c62806b19d412c825707de00d417787c6925b0c4c1d283448997006c4f6803301c21b1c53281b714de29ac3c8879f11d61c4c384868d0e4a29b21afc03301c2132c38981b706021c245378a6b003627b43638a650ca61e443928a6d0d1a22dc34a835f14851a3645588c1288608e611c969a899706dc019801b13da4fb42a7801b13da00cc07086c714ca281c5378a6b024a105c50f4239842a097415a41b794de29ac00d89ed006603843638a650ca61e44ad5896481c329bc535879129ba006c4f68a6f14d600cc05d8011118203840db8709060229cc8d487130e4a281c53686570dbe1b7412e84a3056a0adc52793530bf2029a0dbc0e1006622ac00d89ed14de))))) (q (q (q (ReplayFast.packedGroup 6 0x28de332845b0d5d2816028804702d1279e016812d1359271618e8365254925f622a8a828aab0c740a58365254a506435692590b4d0a6eb45874683db07b43958edb0aaa0a6c4be497f863a29bc1b183e507ce52a41ac497d8f2a33e48948b5486d308aca11429b8e761cf43ca8369138a25fc4be829b197a18549c984550b4e07445029394938b1c4c39e873b06d227143b6878b146e18549c9955f078e28e44f389eb1a6603541ce81f314b619342f394ec94731154a9f4a378e7a1cec1b48793146e28e470a8a430f720f1c5294a438f7e186c3c98a430bfa2d1a521c793146e28e49028a42938b1e4c3ca89c519d628dc51c8dc3076e26ac30d80d514aa07dc1f349c58f2a18549c9946d138a25fc65e8ca907765c14a7349c5a72618544d583c7138a364c529c0d5140b48144d0c1f30c990da63ca83690bfa268452b8615140a294a52bc4691cf928164d58b0693870edc9c949a186d217ec2fe85e708d21c4c3ca8adb1342185473e49a18eda1e2caaf89a129d614c42dd8e4e93430e7457843698e761cf43c9879506d2296452b8eb919fe18549c983c714090da639d873d0f2a26841b489c314a716ec66e49c3a72618544d583c7138a270c502ca5b01a90da64d087930f2a33ac6e1831d0f261cec3ca8ceb146e28e44d5861b0e7a03540fb8a051aba0edc529836906b20f8c35182f92a26317a52ac7930f2a0d8c6754a53a4f20da41ac4a0586d2582a4d0c73b0e7a1c4c3c987950ede294c4d087bf2726186c6758a371472357419280d503e6193c295874511a22304a2486de93431e4c3ca89a119d60efc6ae49a18f72268432349a385da0f54502874693430e8c38987950ede14ac3a288d111b2230443186df04ba2684176973493431c4c295874511a222ac4d083bf078625fc4be8c0f19ba03549768a7901e60adc3868cfa934332544d089a3078e5c24a614a538e761cf438987930f2a0ddc1ce8a530a561d1446c886316ae29549fa94c294ab33ac51b8a39078e29525abc7bf2726186c51b8a3914ab3aac5a34a538e761cf43c986470c2a186c51b8a3914875d6c06a41ed8aaa1e4c3c8879519fa3b5c75b8ee327263a3c17181ed0e7e2d5c0a595a683db1e443ca8cfd0f263adc30a89ab1ba6557c6b5839d27260f1c17183a31d1e294c52a87730f161cc4bb7855f03da52fc635830314862d5e2dd8e2694871c243b38a530d8e193476f93d71486553a2aac7130f261e443ca876d0f161cd439287390e6e29547728cfd1dae294c75b8615272626acaaf8e8f07460f1c6e98d6b01aa0e742aa81ed10ca21741e8879105e22faa0f6c5e70c9607b45ab45558f221db43c5852b0aaa39842f994ea9db70e2c76d5803991231ec2998c4ca90f022428f9486ab2f073cacb56e7864a5b9ac00c78706b55ffe18083e4a9eb198c32e86caa7e317b425193f129e95daebd4976b01a95fb603397eca48f03fc923412f864604bca1457fd8e1a1a1abfdc7030de55fe60bf839b054e0692b28c015025e5942bfbc70304e61be2b18c4b1272115ae05280bf01e615ac13f562fac6258bc74f57f58f56484e3c79212aa2f1c3ca8b48358e2a195c41a548b85c6522abf3c0f1009a02a491392e2a85f039cbf344db89b650bc00c9562afe70b4c9578a85060d51ae1f8946aafe313d4387926d0bee13f2a26c391291a513495485f92f6d5fbe05f8244afdb0804a2b57eb8b6616e46d945d38ba60632bf4c32f28ad5f262b297df24950b4616897c89ac70b446b157ab84124abc15c545380ee514cbd557e7858a1fd2bf2c503036611c42ca97e500125e9abf2c4710366165427b533d8a0611ac99e57e388da0fbc27b57e18cba1a1a47ec3f511f95f7e2b285fb0ad14bb607f92ec8d571aac3c44141828249a43ff57dd8dda1e22ae4c4c3246d0c9e19395c92ba94bb616b92ecafb7002cb9b44f789ee1102becc5952f4d5f5e2359364afab1d542b447d9873a1f62be9c20f05095f4633186ef0d615f3e4088875088d5f36934813eaf97165c22357c985460c2abe3c52504d15f160e8814caf7706fcbdd57ad81d25ebcbd6888b10214cae07d932aaf870fcc22157c1a74e118298bc743262d4ae628292b8af7f1224352945308c15ef603180f701a95eee03f82c90fe948c69d39230a8af0feca2b57418a3e5d02450c14906b522264508888af731af438694a291fb120447e57b7813206b2bdac0d528024e7428c876284cf1ea41334dd99bb216e46dc57b38b72302abd8d5832b3a5ec281bd0350c5e40dabd8c6530d2d5a86bd281909adb30ac61785b9186924362fc96a084cf1eac3d68d6c80f301e416586db0a1a24341334f179e2e3bf2bd7c1b30b2a04fabd6c5030c7611c429f57ab80321182bd4c61927394c6e02a8438894b131498d86db110621dc252531b898a4c6a0a1c143023d061e0c38f60af4f02dc27b800d08814436886912f04a23e42bd2c39b039a0e527f4c1e30c993f660f186489e7b3fa47ec8f3caf4703cc275964caf4300ec47d50078f120e3437c4f4da01e3d3412990068237046c0c5579f873a2ba2bcec3711b195e6e1d08ab8af2b0dc46c7545d88e611ac7cf447f88fe4c76382865b0e565e54357447f8cb61cac23f86ae948317f40f4941e94470e7418983a5297d286e041808528b9285e50b85af0b72290250bca170b66) (q (ReplayFast.packedGroup 6 0x25962c8896489971bf426548e780ce239a727c709239528362fd8a0c8343068472753898dfe4e220e5c6fd2e4d064e0e581929cdb0c74736523da47a1b521ccc3c1073133ce0318cf2acd717b4b3556a38e125b7a144c7a90511367600a96a294cf1ea4533428b9b3a0a2a394c6fd0e5158d62fc9634a7c717c49f1569d8c5a5a72808c6f30df21494808437581de0dd2acbc5d92b2d4a6e028929aaeeb036c0ed571783725c5abb7c6b70d9d3e8615597e69f3717ec32745d3839e043c0ce85d29f2f3e5c23a847108da3e6a7cbcf9708f611dc7d04f97a36a11f47cb510fa21e466ab84c5fb0e16153421484f2ae0f2a249768848addb4bfc33b42e785ce1c743a356b18f1a50cab48d22900454dee3df958b0b420ee49bd568b83d60faa0dbc799036d4e76311939caccb115424a560b80ea02640805347893a4d1c24d54bba9764fb2a88d5e5064a0efca8855df8bfa5dd2ad5c51b2915564e1ce94feaadb17ecac955518d861e9aaa7c60f0f75495652d85650c8d013e2188437009e4952aa0c51b2fa954fe1b2918d02664a7aa89c6250f7553b606a94e78c464e2a310c621121952fe39a93cd0df61c0c86454bba46a1edcbd182baa9531e343c78e0aa94b198c3338284a77710a4a1352eb80fe4baa109c27b042535b61b3939898af14ac64d4a5585e245ca4bfc3b712fd25be55b87be8d3329949cc43a7a07a25bc2dc83a7185644944b785b918160e9c615869914aa14cc624836f157a079c2ff94bb02620fac0d680f1277531461d196fa94ab1e544c5495f826205b21d3c96f075a16e43c5869914aa302c3ca879f11e223cc41487d510c61d1c3a583a70e2618ec30f83d712b70e8c3e143a798a21eac316969d12b6257c89887470e960e74296863b0a722af460d83d70262008c1d483a728461b5c3fd821516fa21648f6872094ab25bc2dc9129157925be62e85ab18ca2954a54896e94ab1eac3d68c71184a45ac566496f98ba16ac632862d18ae35b42f7878f2cb21a643a0896f18fe44c41ce8acd184a04c4011916b2846085436694a508aa198c52a496f8b5631942f7878f226225bc4b6862d073a2b34612813100460c7ca118a8b0cba08a4b43941c94ab295499486b6a95344a45665413b0061d2aa07c61f281d44c6a1988650c76577a62bcc5d0b563194316965918ae0dbc4b7896d0f7a1eec31396ff03e201d4a09816c98af18b4b2c8c5d0b56319462b836f12de25b43a086cd245e44c42d085a30f7e11442268481028e0b8c39f922b29131bfcbf051318f722ada62bc62d0d323174b2c85ab18ca315c22a91310d7a31fc1b79489042a1ef4a52c7130e8e234445594cb0e6a321a898c36f22625226b0d8acca263596435e836f12de1d04958913126ba504e0988acca2630dbc028807300aa281419c816d092a1e140f893372479315e5218a6f138a0ed4b5c86bd293d1a6681e862d18ae35b41b78699207a18b462b8d6d207a16e417283eb03ce2b327bdc7ad0626215a62bc6990b7240f41788b8698ab187c2bc941292c3234c45696608d330b943a08f7b185624a43a08c550d9a317462b87910f3e23a442188f111760eb45be895d12c20dbc917944b181608ec89887130d321a5421e877d069204dc2d2544b94ca29ba898cc5716fa0cfc11d91311efe09241909112a26325844ae836f245e44c438a8c590cba242c3de878905b60e34b894c55a89630e462e83ad12ba25843a086bd18aa52241b789c51816542447588ab294a5d5c3288785052a19caa52c73b07d60f940f896fea913512c61c86bd18ba0eb422a948906de444c19e8a6f0f0e5d0c2d2814f07c55226b5c836f28d74ac41f2544b8c5a16f4234903d2cb15126b1887832b55266eb588e11082639523c0c6530f2e1e022b5c65d2c621c2cbf0899b04060134153856aa8335bfcb969400a7eb1a8caa853d78c324e0639d87baa6df10a4b944ab787ce0f94a4487bc956b4c2455b839d15694c261d0839f15cd3da60348f68a54b062c0c881cf0bb941be286946a9e773ec48374bd19e764a945e85307a74e117a976c2df26e94a96a528f3b08222f0a926c05326c13cee79d94a489fb13f42fb84c109e944563928f98a2270dbc19b50f18d8e1a0a863c0f72906358c1b796c69f574cfc3df4f6583a20b7c1e44ee38b1604a228ac515097106a60d4804b034d3b7e028804d035509960ff938104c93b6e05c80c303f13b5e12f96229d73238c3ba86709d6f105c448411382265502309c6130c9a145c2d348bd836e22f4b304eab8dbe52cc1c248f7863a515447b4e8fa81208b4bfe4e7d821e0632732c04b2ad9398687884c91f99393e077804b014d370e2c0857f245535769b795f11cc91846308890c99ff1c049264283805609f414182dd102933f6258938699f71afcb834cf9804e00541194ceb83aa2122635c70304e60ae262fc5330e89303eb7687b697d71c1c9074a8b8462508a319ca8b218e4454319911295172a2c5f58251219618cc8a34beb9eca18cc7d54a8b951645121b4c13506d12d5e39287bc96ab1e7c178930882930524192944a968f1c24180876684b31e7c983825894f359b419d4a598eea486a52bc65b0d7a599252ac6630032005c35b82450412034c7b34a53ad2229ba521c31d06ca50620f6c79303da241c3ca8ceb22522d1a51cc3652731) (ReplayFast.packedGroup 6 0xe0401b9159054e3faa049c1070062038c989806e80b700bc809906100b6024c19e405b867a404c7f5803720c2041407a828700b645c406e926a80b7016c01796c701ea0ce419181c3215a4a7c1439061055a0a8cbd59159225a065c132918e81eb404c7f5803700b6418408296c701ea45c407d97f3225a065c8c7934b2769065e0e383df05aa2a341e440f5a0263fac01b90612d8e03d410190c9290249ec89680cf231e0d040cb90ad020a4d2c9654197805e4edc19c40f59fd6456414680dd202600dc830810524d50396017804d015e029202dd01320c2435c01796c7253e0cf419c878700b6024c7f5405b836604147978f31006e036c09192bf01ea20041e587e9103a023c04881db050e4c242f89833245900be02d802f02cd016e02d833906461e1c01790d7067a4a7cb6389d319e6119c2e7819708d2463c958936b2f8a0744072912d22e2163c22683c900be0b04073919b0b420b6c17191f122b2469c856807f236e14440d887d088cf283c0d24197805e435c1d1833906460cf402d8787253e5b1c4e98cf30b9e065c85681a70bfa17fc1f387a500860a9c155915922e20e041e78d2b083f604c6924197832651442268f5681eb06d40828123257e1ff41e7880722e24ed4957912c81db06940d685f92d89016e0b6802f80b600ba072c0af01ca079c1f540e5809a0aac9ae80a90e165f9a057d6c7202602fc05e80f101de03b48b890d71f1e00c494f83390f0e000c8968a3b2682463a049c105009a020c049806325b6173c54a822508d2130c8c683ed0846465c01f80e50b16107c4024093826e024a02dd6c701ea404c94f833d06720554830810500b63facc1a8037050e048c3fe8801100e1fa404780af2d8216548cd89052349016e0aa9061020a017407a932508d20c8c102804700c6020c0cb802d215a0fb403e805b054e4564205919714d63da48d0919b0b2a1ffc9349716881701f401f80e50ffa204c3e2840b03fe44b202dc063008e020c01683ed0466010c4a895290506465c1249159007e039489681ff269100be7c7805b202600c419c8323067a081494f96c700ca274cc1d9451032e163c7f59711005e1f6c3ee886b257a3b8c8cb8a6b00aa3da4c1b91a080b7404c7c78031067a4a7cb639061020a016c0f38123215a1ff4401880710261f84205912d08ce4b948c7946922e1102e9588209231e4dc48ac405ba02600c4082812310061f8440087e90ffa016c19c8787067a4a7cb6381971fd601ec06c802f011e02441439833307245c48cb9483255e102c8ac94c7225960ee94f96c713a6019480990ad020e01f4018805b06720c8c19e820502461ff4c1d80d701b2038c7f59171009a0aacbf99483005a44b48ac83ed298d60ee8098031215a041c09188030fc24a7cb6389d306720cf4b88806eb073081402a82330cfe4692b88c47b2e2201548cb58378ffe466ac1ac33906460cf4b639835307260dc8098feb006e08143c28787020a60ec86b81ad01b606cc2fc9833257e51648b883cb258560ee042804700c608cc4a881e7284e60cc1849170b07360d47f58339067a08143c396c7202606940d581550f6a4184023823303ce60cc8b8928706121b1c98a58359fd60ce43c3833d2d8e404cc1c9835034a055483058399fd65b1c809833d06721e1cc1a9837a0c20554507ca0f032560d692091713067041406e803702461ff440088070fd2023c146915921925c3c89693b5231d01b694f833d06720c8c23496c7044a08ac036801b045a0a1c80998351f1e173cc0e8feb21ae00dc2c585b7232e20b4b6184310362545cc19583586720cf4115929f2d8e274cb88c47508f6466c7b4919680db404c14384692e223e3c018806d025160ce9e090ac80db0a1c23497111f1e00c440088030fd21f840368feb01b2023a036c28708d25c447c782ab22e260cc03657118b9e60747f590d7235600dcb8887e8b067094c8d2912d04921a9423a919ab0630c749b0582f80fe0afc3fa456981fe15a262dcc53074e316a990cb93173616e45c64ab78f6a4c821b1c9ab076e0d8c55b422f8e1a1b1c117822712a113e63c286b089ab13e426a84f2aa93028c3879548b05b5b44315582b8c1e1efac14c60324494fde30193f7099d609e7b6982588521b4aa5ed6fb297a5c7ac11c78d2d31212e1d2884b2df56086299874a85171b04145581f8e6a4f32c0ec0f5264952de35e94b6b03718543df94c33033071c7d55817874a4ffac0acab105e22dda117c22f0d01600620b8d7e8d135ad4a5a422fa81208bc3444f63b0020b7c7b140798362036c03c58138b723482c08c11f12015ec63c897b0b01f17c45b256fb874a5beac06c11b2502062ac05cb030bde2c22c04cd410b723512c03c60d2b1d60162bc861f1eaa4f042d157e5839a3eaabf0c7252ef95f5e3c397d28697189c1a557d5822e5f12be5c7351ecd4a9695285e2af47181429993f0aeeb06c4bba54bf8cc652faad5c0fd2b555a469c69690adf3143cbe546b981d25f9223fc6b908fd4c7635c931c84ab12b4b7c424f84aa093a4f6c50713d91c9e37e87269b3b009c6ce428b85162122000c1bb0001550607f9540ae4f156c4d056df8a065f5a0f6c62d03d93d96387929086af0d5c7b250f18e0a43c294cc2a725314d6602393289edf198c7b7402f81b200ba8e5c30126b1))) (q (ReplayFast.packedGroup 6 0x207e93c82b68c9f0d9418e835b225201d4234864d03aa1e24888864f076e3d12327c287103e021c041950b0c9d207e31691290d16018ca9f80d507da222c27f8f9b152a1fbc06f90352112415c83c9071204e3edc030803b2875037e40f80df01d23eb240fc7e90a762214443886f103e110c241906d1f664f2c83b4f2f84023b8e12292b1131d318e3c48b838b022e0a62dd3270af654c2627c1e90bfa069a5f1d08520b20f3c8454b838afe00b2546c20128be05444d6898f048928ee2e885d9034d283e68d8df1074a362a4acc5b915ad241606e80370125222e201945490d71e0cc0847ef9f623cec7da84cd20fd1fa63f487ef10de222c221853b0c7640ca017c48f005d204e09b81b3037a070484b453f836604ea280cb29166a16bc59540b7816e04ea241d0d1214e3f9c31d977484b316bc2dc8be283bb080435786652a7d05560b0815b0671040e28185070a02473a04ac6b9230101ae6008b8705da2eda017c48d012a00bc843848d02b24692017c02f03ba00bc4d6815500d611a4241802f012a040c7bf825909063dcc19c43cf8e8616fa12ccf7f0d16080412282bd2562140c030816102b240e4840906901025c8cbe1406b805e080402383f703ba01ac10482451efe034c12c93292e0212ec27084df056d09661fb8429121612ea0eec2e1135a40120aac06b255d040e83d8159233902c628387430a7d02560178483091a11a4100809500d60824957824525623dfc17080b121da05848ce40b18d1601740aa850301621654223886f03ba4024807810320290776bb890dd02c246420aad021236247a42ca977102831444be7410381d65eea058c81110ea02c205bc5952f9d02c628182c8812b1234241809500d6080410492af048a4ac415e82e1120a03a40d9805d0c761ae48b191af23b601fc1e78507256a077204ac1b3005e120c24682012042474c082859500d60824957824522d2461c15e82e100fe039c05b851123d101ae4d6802f891a00bc0af91a4805f00bc081886b02aa06cc035833f0276202c40e82d8805f018c1008a6b02aa01ac19f886b09061234234825910260314a4f868b005e02548e991df0a12256204ac09502be055443584830d72467204ac0c5293e1a2c0618083010e02140aa806b067e21ac241848d08d202c405a895923a60254143814092b30b24438880d2f5d0b262ca8446812b02c48b18ff5239a42ec16484c7235e49dc04a4141818a02140aa806b067e21ac241830706160f2c3a097ad0c7642ec0849302805f018c100806b10260314a4f8087010a057c535886b02aa06cc09b833f09061234234831d02624d141ad83a3141e4d64a94802f12b21ae48ad82bf230a42ac2ca8109028125660418c631fea47342638958805f020c043802f1221283e0418025010e08b415b870f00912416507917e84b3080403180b9102505560a8833520c501ae435815b090612342348201042a08d4035806304124abc12292b11efe05448ff82bd05c2057c1f19551264e0964846908720f641a40aa905b2092141c074874300c206d403f923a84b346744828a0f0b2a0962507c6b9230d241635c91b084b30f3c5d88dcd194e0962435c15b02be4362409c33328ad201e18e8f470cb64e9c06c480582a20d6a400c5ed0cae1c54a4b47fd8f7e4fe432447e5a72e12523eec7ab0bda52523edc4ef27a51f463c893e48f9748043c447c581a212e2352c5f115511a262af87628b7f3b1477d8ed30b563aca0ddc1bb037206cc0df9090837716fc0d881bb205d16fe812902288cf119c81d81b12055119e0dc81b32131102e139933087bf603c599438f8d7a3d1a177c52105dd0a360c482658b02047a102c4892f7e1a940159453017e091a0edd6df279e4cd20e2c0872031046e0e6838f0235070e1f283eb03e2522a0cbcb8316fa10545bd4177a38e457c36d91bc82ab18ec84341078d12494a07ad65918b603962dd85b9187d038ebf7807681b3018c022973e811f2f448cc406d8b6a16ec6274049809210e202dcb450be62cd201fc507262d00be8b48ffb051a461a000d013005e5b1c02d93c1215a041c032929f067a0ce44e98205064600048b892e329064abc7f59159225a00dc0ff805f007e01b47c7808f07da00b402a87e5232d02be0e881c507ce4b0a047c10700fa03d2036d01300b600bcb6393c1215a01f4083929f067a0ce44e9800122e24b8c7f592af225a520c8ac81ff00be01b419182050f0e0194023924119e64d741f689510816465a01fc0db007d01b601b8065050e08acb3683ed0f921fa404791ab007f0364057400186720cf402d96c7253e274c01793c1215a01948098001231e01b411592b12cda44b41f6803f02aa038c07380af81ca3e3a01fc02f202600dc018803f1fd63e3c8cb80af2ae6108c03b415580be0a1c083807d01263fac153915903fe03d63e58803024503960aa90d68127041c935406d8672016c000918f0f0e0cf4809802f2d8e4f04856810701ca5c3c7f59159006e0374146926a80030cf4809802f2d8e016c9e090ad020e01f416181bb00da03947f5803701ba00048ac90c9290244b416e805f234e048c3fe880110261fc49ec87e902ee14448d080910b7e57248cd406d867a00bcb63805b202601b49e090ad03760e8c172810701263e3c0aa90d707c6039c1e78ae7257e) (q (ReplayFast.packedGroup 6 0x43e48c491c31e6216540d980e707de478428484f6837305249fa81b8837704ec1648149040a05540af815b00f204dc01780470402018c08194ab048e5adcb2480c5019e3d8c04ac095067e057c1de81bb021e0fc42ec90fb0d7247621f8d6e7072a4aa20ddc0eb026e06ec1f884670a06467a233c05d10821fd4084880b217a5ebc84c43f180fe01f485243bd82be04dcb21840701b1040e19f813708d20804345869f0d4604c419987891e6212940818467012a03ac1de91cf0d7243ca1dec08100ba1fec420887502125c3485e42e18de6207a164c149294e4abc16986c1224a3d1209dc149040a05540af815b00f200bc023806305c21b0434f833302761cbc16492af2dba0edc40242c986661c4c2348201007e06e695887bc807f141c098868b067e1e2479884a5077a0b2401f90b7215e0fc40dc44a5810a48346318e7c8373141c0bb90a1216e42bc3a180eb094900fe283805d00fa06e4084803f10821d5607490d08e5f080402381490d7a4ca434f871300f204dc03182090552203c79886f31f610ef6438886f101a221496589ed02ed04ee0aa8201008e052417086bd066604c40969329050e1a7c360868b0e260814248807502b601e409b802f08d2018c09d808705a20824154929901b20cfc4078f310de60fb4a469279077a239c27f8445088621c440692cb2f5e4252222cfa123690c5685890a91f824f2485f413b8d161c4c10097010276021463196a1031904ee18a8445037204ea222d0a3217242c42ca85110f12111cba0886d088a42fa09dc05d00fa04243979161236a43ac3c4974123921434837887910f6202c3fd813b01ce0cfc957917a8e5f14442ca838e888b21dc837438faf9e04f218ad1d1237e43044098595088a042418a42e184025adca87424580ba14442ca9365285e438a0bbd0a70d72423a0a4c079026e0804445815502be00bc100804700c604b4098838f2652091438481770186033c0169005089e07740a484930eaa1cbc2a782e082ef011c1c79329048a1c240aa8201005e04c4096807500c605dc016844f092615242a788e726320b8654a82b682ef0554023838f2652057c1228709005e1e9c03c813712961cacbcc875f090e156435794b502ee285c54841778112021c0bb8a1714fe284c20b8a34848b01e409b8245101e0edc12296dd05c11f8e43a896485c301e409b8201005e203c1218047071e4ca40aa8131025a057c03a8063078e3cc417080870106221c8d191991fda4efc264891c85c3240401680d5089e482a122c04702aa08040968063048a031417089012d2a00b21c7c2011dc600bcae38201045a46540aa815b132e04c4a9486ff00ea01e409b880f071e580c4039345122224d449b890f122e3f6c48e438f932e1ed4ae3952909260e3c28d87e28e3f02c4444871e9f630efc93c4fa180ba45ec7f991c921d60b1428681b327911c7e28382c50e861c7a7a3d1d5088a470a79dc8b50d2d076e2d294b50f0e0d6a0aac1db02a93cbe17482f119112d263c6878f1d4d2a3603f807b01023f8251bc2f105da2a5a501c7092671221e01787b52a16265c9ac46c387de01821add6872de1025604a90d483b708044d68ee2837b16542df859322fa47443a191d8822f16540ed40798402011c031835b00f205440ac86c306725b1c08b831d048a274c8c680cf05c228dc0a64079840201e44454155935a3dfa030c0610a224b6203cc07902aa1ef203cc155040200bc1ad804700c64b3c9588353067244a40ad8079090e113c8c68083011213d43f7891c80f30e3c0ee9329010a021c0418089102e0a1c8468fb920724204824807920510556017835b02aa01d402380630d5a0b8424990050a360c741b2880f0672056c0de89972a521ed43f1c5670f7219220dec80f0d5a124c1709329037a0edca2d41bd8926146c0de83c701a906f61438085010e020c044902920e6416c7dc907b210241243dc81bd00c2142415f93c882ab00bc03a835b0fc6121c10081552d6e1fe6b2487bc82ab1d0402380630d16571c4248a030e564ca416f92b106a60efc1e397370e124b5489489ad02aa5294a1e87611f424124814908d1f7240e483d9081059606c406d80610ff11f8e1ad802f0402011c03184932c061d94a5392af2b8e113c99489e727da1f8a1adc88704020d6c445d6b71efe203e18e880e910f0d6c361cf7f0c9f05444d643cf8ae636d21adc20509222a3479789ad02b60d6c30185a70c9a0f3c1b291291692164482f43cf8c0618c481b435b9e5e2a3410080470d7a0d944d6815b2252090c99486a30d3e1b0c03a88df040a124401780630c9e0d6c04182ab054e54fc62d970111163e644438be3079e2c142d98b12879f0f3ca208b7297c7415c31d902c910f2d8c44383cfa08e419436d83cf20fd221e822905d0db641521adc201008e00bc248820500ea237c36186bd0d3e1a8c9948a8d1e5e090c4d6815b0c9e44a41438063110e0ab4154870f1e621fbc48e87ef06ca0c741ad812d22521a2c234953f18b6318c1f695572d8a2f8c0ea80d509fe3ec479d90571e8e40b279dc7ef1e7616fa7d8c7ef211240ec7a3c63b01bd3cee1628743206a41e483890271f6e0184bd0488784023cbc03188871e630224445953e910f3cbc54680470d7a0d9418e835b04864ca4351807511be4f347cc83bf1e8a) (ReplayFast.packedGroup 6 0x1f42e7924100fe003419f80f901ae607401d8fb31f923fdc7f38fef00ba06cc31d935b08ee02c4442888110161fc4003853e807700ec02380090402038c4d6815102be417a01dc04700120804071924100ee02fca4f80630172077403f80d7303a00f487790d121be141c3a18477099a00ec29e88830fce024201ec0470012173c10080e300ee02fca4f80630172077403f800d067e035c01e8081203e057c8cf40818012011c03b80d7001a06cc02e807b0a0e1fc440c82d8807b06cc03d8105007a210428381ba80ff19fcc18402fa67a00bc436866f0fce4ca41439334805f133401d846b07de4cf44338420801b0024920800d005e011c03b80bf293e018c05c820101c6077434f80810b9e02b41008137005e0aa40ee869f1e6201fc40740ad801a011c004820101c649044d6815120fa0b1482940958402011c00480e3303a517c967835308ce059a03cc3bf0f790036023800900ee02fca4f80630172080407181dd0d3e01e49ac800d0103018c02382010012038c03b80b9063a318c89480bd219202043c49201072d0036485800c8103011c004820101c60d9418e9359134a2084233913e80f3018c023800900ee02fca4f80b90402038c3458079016a02cc19f8595027e204443a844907da54fa03fc3bf05c101e603f82c5059e018c023800900ee02fca4f80b90402038c0ee807905520a1c05a869f0d1603e4920981d0b9e0204827905717c64b3c1a9973708e2059c06c846707da0fe417087ef0722037a040c2c5059e02cc004804700ee03e4920981d0b9e517c0a88fe522ee4334805863b006e20b203fc009248201fc82e815922e901fe14380b5058601fca2f8159232501fe023800900ee02fca4f80630172080407181dd0d3e1a2c07c80d7303a173c8448fbb20d611c496783532e6e059c06c846707da0fe484187ef0fd24f2c83a4079808e002403b80bf293e5c04006c047001201dc05f949f0d3e0804071868b01f2030405c924100c6003403c807d20960afc82e407d808e0024100864f01c501e60049241059e0b2c162904528be452a006c0b501660cfc2ca813f102221d4224844707da0fcc238965518c613048f082cb22cd0026023806308d201e40aa8149040a002415e80b3016a527c802868b0d7a1a8c19f9329001a020c15582a711ea0fb401785952f9a110a017c02f23020b2c8a7402f857e0b148b2400d80c6011c100815502be05241028009057a527c802869f0d461af4098833300f204dc407807f08d201d424886c1001a4ca4143833f0d1602d4059815b005e01f40408109259602dc40491bb1fee1f9c99a4081a17a42d408b8fc280fb02d405982cb058a020404a859500f9025685382d12141020608492cb016e202440587e7103a120c1688fdf266a457203fc4a52e6d01f60a0813e801b0cfc34580b501660804b9b84a500fe0b2c162807d05a245ec00690a880ff431400691d480fb428c8b0800d821202da004c00925620804b5b81490d82003489296dc807f07042cb97cd2df1003603f81550402011c0a480092d6e1af4098812d26521a8c34f86c102be554434592b1067e0d4c248815b001a180c326820500f204dc2d381c1005e11a4031973708ce129404088f507da00fc54a84c3037a04fc404881110ee21d4b7c807d2392039c8da906f22c100fe10086a30d3e1b04aa8868b067e180c32681370b4e07042348a8d012a040c03e803f00c214d42df40958a161af499482870d16070402e846901ce0c5422281090b2e0e3a040c0250106160ca8585e080ff0554100804702920024b5b86bd26521a8c34f86c125620d4c16f800d0c060814248807500c64a6416882a908ce0b842949310801301e409b8009101e0822004c149001a180c00486a30f8500260a4820500f200340e0849102aa057c0ad802f08d208042738f7f048e592419f80cf01020254282807d0b2e002409f80eb01d220443f190ce80fb01f4075875480fb14140e0805d00fa42f40bb909321421d0c03f92b8812b469c8b8919b0a2607042cb8009027e02b4408880b10ea0912006c079040200347bf96b701290206098808080135e9c00484f6827706cc0df90da812b04dc4074081a7de50f2006c14902aa057c023820100c61a7c096813106661e240068085094a318c10492b1072a0642006c13b09860254234802f00f205540ad814909220814345869f040204c41998a95077a141c1f881b3098a03a4006833f1dc5003602e807d01021fec4208875001a110c85b84c71f79020603d80811f7d01f603e92d6898b0554100814906661a7c23343f187e23f2c233c0890f12100c06c43f1898e13147e343bd89860ef487190f50f120b2473043bd83660ef47f9935b1ff216541c78789021244447e043bd836601ec06d83bd236a1444bec43bd80f6130c26486c323a247243c482c98baa147cb5e40958276130c0a48205092205540ad8079005e11a404a869f0d4604c41998a950592479c8ea90f923863ff43c4859503660fbc06d84c909ee478427f85d52d790b260dc86b9037746ec2668ff6837343a42668fd0812b0524102849102aa057c0ad8079026e00bc10084e71efe52ac12396b72c9203140678f63012a469a09dc149040a12440aa815f02b601e4017820100c604ec16481b90376039cb2491a681cf11a410086a323aa)))) (q (q (ReplayFast.packedGroup 6 0x34ba0dec7ad0c5a40f4b418d3e837724347d541b18c3e168a0d1c26f0bfe028c0d183f908064efa0d1c0052c3e00b41c896e882ef1efc3dd83a30e260e143be86de82ab06d4a39898b059e141c07483aa82931c1c927413f8d9e1e8209dc7ab244504a600281352ce9048e07d92f8822f090435840cd8d762f42065c6630e065bcc37d403388de44da002c00500660dc43d280328193183c32440bb845a1c34a9640a986de2452046c4f1086900ce002836f02aa24e4046800506de055401985b912410236002836f034501be18f940c80d31c4c8a140678c021eda032c8632c59018e0b781b880631c54b33401f8a06110200ec6cd1d95006e3c8801c800b06c41b281b10036001400f837313f5007e002801f28da0af4966401f800a052200ec71528e500463d58cb0800b06c40dd8005003e085400e80c90f161e5419a822d002204ec0348067128228bc0188b5528e63c0c38986bd0d69004605d80cb060e006c09d806900ce0194031801126c61c1436389ff01524ce44a0895d1e7a00cc7a683a105d200dc04685f10252200c3f0806f1ea63c347b883412459032600280c90361007600281b106e628cc008801d003e08cc1438215000a06ec3ca80cd144a1e7c47588ab299628ac0bb806900ce07aa066c1bb0f2a04ec008801d003e08cc1438215000a01a40338a25128228bc178817728e6486c38986510d6d007e00f80051241007e00281b1003e03261b98a32803f007c00281bb027604c4a11899d2a120e741d287d2806353f44ae401f803e001409d894105d2257200fc2e50196032400f8709056a04c4a1193b907922d5a00fc005027625041788a2e800b06f4002801f006100d6051870f057500c60d8813b06e60914549401f847a045c0df800505ca08f40dd81b1027605744a982e912da1c2400f86c1150e08ec018922703b900c63638a7d12da1c24033854f26aa122c50893a30332105c7eb909d120a400a00fc06900ce018c00f80111d96126c24c822d0a9e10e2002c1bf047a01940318131006200140df81bb047a04fc4a9813100d201940318a490b4e29040b280cd00d2019451e8035150e49443c3833b042a048c42f882723d9048e0eb813b07ae4c141d183a512da26c438487b703323d8208bc1311e810016002823d026206c41b9806500c600c60b281e92c11001611e813b00d2019c03281bd044252d40df8a93000a2a1c99389630d6e1e1c35e871312a629f4098833b042a3b3c08b8a8e800b06f411e81bf0376032c05d8953026208ec186806900ce019403190012082447c7b89123020a00c42c58123223a200c24580052241088611081b0837b08f409fc06500c606f409f423d80d2019411e8247124a169c15ec615027d091e2d7823c848b0bc44a9423d837e24e2102c215284507ae391956a83bb01a4031849b0d8e576a0ddc1bb122506fe1b981b0837706ec0318065037b07a495141bb806625d481e85b9132906e61ce96fa836306e40d1c06300ca05ac0f489210f4a06c40d18131127106e603280631f0d06c62dc80330b5e068c098806900ca08f44924177842a28a44ae9599045a28920aac131034505260a485bb0b6a28520a4c9e30b5e27720a0d67127dd04fe2dc8032827740f44e8813b138216bc4dd413ba07a2744a368615006616e44dd411780d2019c3318f38820707acafb40eb8f1a5252073c3b32c3a57e2071c7b5016503861cf8acc81bf5bfc4b740ad815a3ea407091d281b31e143c386b314323dca05bc6d50d6502d602a935c81671bcc37c82dd2e2502c616d97d6815b3cfca2e8fa4812b497489f4091919e1d1a040c66104021a0a03fceb50f7a1d7c3b087bb07864c7a03ed4192dfe1ef203dc3ad18c216bc6294079a4b2521c379406194c20176a1a9410807f1b6c8b7403d907a5b6a01dc0e52cb1002677d952b1d39001e0238201001201dc07180070172018c18e93a72a7d00369c49670800f00240238077000e02fca4f86a90d460804071981d001900beab48dcd0b5a3702006c0f90172018c18e836506b61e9c2d8864d0f72203c0a8929e800f0804023800901c601dc05f949f0d1603e406b80c1017a02e4920981d0b9e018c0ee869f001a01fc03e81db000e00ec238803d007e00bc82890310c761c7a017c471267a00bc4378faf1f5a221431d80b0807f3eec0179074807b140c238833f0d72165401f844710de221401e853b00ba06e201ec2010c5a00f47e7802f21c90176058853b219e13347e2403b8d160cfc06b803b206a438c7e690f90b2a0fbc236807b0a2200fc030912721ea04ec84a973700f2002a01dc0b903b61a2c19f80d7018202f402e803b00f202042ca97af102221d4048851124fe4b4a048d1c308da3d1a040c68b21123edc838807b08da1b0c0da81b120ce5f6c813403b8c9a00ec2c8850f1c2e28fc23692d320e1017619f862d0c6200f401dd08523ce3fe42ca851100f64b4a003c063008e080400480e300ee02e405f949f03ba01f40ed869f01f2030405e981d000e43ac01d862d0c62474401ec62b18c616c41a787a48077011c004807701f2001c8ea8063017e527c05c820101c6077434f803b0a1a472404a87bc8077011c004807700fa03e40039079303a43ac0d985cf1fe601ec02e800d01ae4b12003c063008e002403b80bf293e02e410080e303ba) (q (ReplayFast.packedGroup 6 0xb6616c9515027e0c921a2c39f073a309a192c2d92a2a00e4a6d83251bee380c6968df3186e37f42f58344864b536ca8a843100720d4c2f694a900721b2c1af83470dae00e42b8841722be0b4485991bd09420d841c08383235a1ee437d91c70ca219a416592bb2d6a46e434783252e190d8669f85b90b5e34d430a8d3086bf00144fa8e0b1c7e16bc2dc8e191c5e18543fe890686b70e74075433f807203aa16cc2d9067d0d4e6998e251c0e389c61e8e810be60e7c075434f8e6a1ef21a3cd2f1c26383461c83458f220d061cf94fe867f1edc37387bc864b21cc3904315807234f47258e4306fe1e4432992ba85df16e46fc42e18b7238ba16cc2db0f6e1c0cb8942d1a38a46f42e190b2859b38642d78e3e851b105ca4a4095865a051c1464039a07a00e43d480951c925bdc162c5f504410b0ebf085b0857f1b4c341424f8da6240a0dece131d8638fa04ac095007206f4122c61f0b6106f612287b5012a00e40de972f0b6215e47ab977d0f7e50dc4198401200d091604a80390b6215e430f8f570bba0ff428e972f08c1025601c85f50c1e06f4a1c87b7012a4fbc37387c0847b00143354221800a183ca8387fd2a9d04e62bf82ef2a9d0256110823d012a367c1b9823d044202543d28d9e812b1e74110823d037a0efc6508139063e0e8c01c87790eda2eb43cf88e910860d1411a823b012a366211ec139037a0c7c01c82450f3a08f439a86632a9e1e242bc85b0847b0014122879d027206f49a2831f07820efc1d1803904961b4c11e865d1eda08a41188c62847b1e7436981bd063e1db43d782bf0f3e3ccc10a88f30676218c0af83d105ca093c321823d17910afe3ce86d30eda296478f8bc3198208ec71c429b83e6326a122c139037a0c7c1df83a300721de43b687af207a33247258bcb05e20f4442f8847068a08d411d8e45012b1cd43318f6f0f121adc36a8579012908f61768b7a82ab1cd41af4139874600e411087a90f5e366c723813902aa3924aa78e33178e0bc41e888610faa60846ff83731eca0c2479341558f5208846cd83a3178e1db43d782f12b7104e63d48e470442366c1d187130f521ebc5e382f1053500e63d5823d16361ef43d58e070272388c63c80050f5606f41df8cbd07821ea471480391c561bf4703815513d61b1467d93691c4a2efc1258e2708623a0411d8f1c82ab00143d587a91c5200e471586fd047a27ac03f81bc807300e43d087ab0442364c11e87bb02aa1eac3d48e29037a0b941768c3d0e0609cc9f987b708161bdc33484e31e4105563d581bd047a1ef41df8cbd07461eec3a081391c4608846c987a91c521de43b687af07a2217c43088470faa0d1c3a581371aba20540aa8c3d06be4fcc70396b50b5652d470a41558f5604e471182211b261ebc11e87bd07460f440de874110c21f543a58d5d0eda0efc65e877910be211c1a2823510ba20dc3d48e2902aa197433186ce82ab1eac09c82211b2608f43dd81bd0f5238a438087bd07861d0437986f52c4a09741c6862b11921edc3c4821509ba1664a44976e80731d0411e87ab0272388c1108d930f5238a44f489e5037a1db43d78e2d048a1e7c47588f111e620dc3ea886302aa53d49f98c3d05da47dc27483d12be235742968539036a0b3c38087f30dea1f9c12e88c900720a7a0aac76d0f3e23cc43187ab0442364c4f489e50f5a1ebc15f8e27177e0bc41e883d91e5a055419f823b1f0a3c7a15fc741047a1eac1108d930f5238a40de835f187a0bb41848f2c847b1eac1108d930f5238a40de87130e6a1c947138e2b057e0efc11e42bf8f561ea471487251c561cd471387130442364c0de82c505860afc76c8b1a858b1eac3d48e29037a1bb49f742c382725a9c3df87ab0f5238a43928e2b0e6a389c38982211b2606f43b68775058609cc61e966711a622b434a8235057e1e242cd836104790afe3d582bf03790b0e3d587a91c521c9471587351c4e1c4c1108d93037a0e5415fc325047904e63d587a91c5206f415f81390c324e2a15fc3c1057b1ce43de41398f560afc71582bd1c5a04e43d587a91c521cd4713871324061eac1108d93047b32f45df80918eea0bc40489660827300143d582bf1c5627ac48387bb0f7a186c06a80d70f5606f41df8cbd074638541108d93047a1eac1108d9313d227943d487790eda1ebc1e8885f10c2211c3ea8347068a1d1c3a58139059a141c3fd8bbf10b208ec39042bf800a1eac15e8e2d0442364c3d48e2913d606f43bc876d0f5e1c9437e8b5719f62efc1d183bf0786389c65e80d504761a241a282e5271d0af600287ab0442364c3d48e2913d606f43b687af057a38ac39286fd16ae0e8c1e180d50d120b94adc42bd800a1eac1108d930f5238a44f581bd0eda1ebc3cf88f310c6091438987bb0f7a07541d180d507a20b941768c3d0e0609cc20593f30dee0274123c6691e4109163b687ab0442364ca39823d85e22efa110c1bd03d70dbc073c00501cd077637e87c6819317d406441bf8e024a420dec7ad037a34fc0df89291a3906f63d687ab1a6606f43d587ad1a6606fc68e96830c1e577a0dfc7ad0f5234ec3d58d330eda40f469f81bf0bf207743db94390e0634f460c93c709d107760eb87ab0f5a34cc0df85f9207a34fc0649682837f1eb481e8d3f0f5634cc0dec1bd1a6a17d4c028d310b5e) (ReplayFast.packedGroup 6 0x26e4295966f0c06403470441d993c2363c58b839f1872128c2f6816f0b8205c41be810327be3824463853310fe229426881d90c7906ce32a84a311b62384462889d27be0df490441a9894617b41ce88f92d3249f4aa5889525ce103420d826304c21c4c38b81a9036625dc2e5877f0c06256c1c341b382e205cc96341a98a6a0bcca19419da9f23842065c00b086252a4065819d035206cc7158e4703df128c20b81ee827f105c2f9813e836752a40058431019606740d48417055e27ac7168e2914c222ac58d88d10b5e38542dc8e230c2a06ca157d4a9001610c4065819d035217cc01c82d9055e0b441cf8417049a00144fb8e49188a2c8c2dc8e3327ae0bbe08196fd2bea02f40e791e485b317cca548039073a0b4647288e3115e23b420b8a612a3a39243b7879e855f105c6cd824d894607be030889b25b906a62f980391c4a38ec71f8571049a365c0d488e3244a23b430189ab2a1233020d4ce3f000a27d41b18cc10f2a06a4945964e835327d458f839f188205bc1708103800a4f5c2fe87b703de040c0d494ef2dfe0abc1f4424d9c4a15c41ce92250c062c7c17081c1800a27d43dd93d70f7e0b8c7e981e12e0615940798e5a836700143dd93d70f7e1c4c17195371fa5067669d8d371a6634fc082c4a3082e018406dc713068d032e36580db020a105c0658e2b1c8e392c25185af00c2387ca9581998e26241a065c417019638b40928e26819717cc20b80cb0332390472292dd0b72180c71895df164106662b884170be650ac1de90b30382064c83940cb807206641ad80cb1b2506667208d99027f0e74b4c40cb80720d6c6cd84a3019504167128e3b1c7a38e42b884a30e2a195c4008a6d265a180c2958e2f2c262c7a06dcd3b1a6e34cc69e8d390946105c065c71500c1002e06580db027e5cbc331800b039e51643c440db85b2032c0b780db1bee380c6968df305de00e41d592130b720e0206dc6cb0196064c218824d05a2381c7088e0b1c2638342f6835f073a0cfc58b85fd033a067c0cc85611c1214cc8e0908720423fec87b841b020a036c0d992be86bf1e4418a42d181960934365819308620d7c20b907305a20e3c1f642d18326105c83985f302de0eb4168800b023a5b143df43ad800a02141c78e450b7238c42d797731c350e3e20b816f285622bc47881c12b0638b20e0c8b1112622a444a85f30ae24f6c2e4858d0942164c0e089811022228c30592070c5a15848e042d180720b447138e451b320e7490985af0c06168c70d42d1807250ac1ad88a91b3e364c44a85af0ae217241688d9086bf0e3c1af42d18c06168a126cd371a5e34fcab08d38819709343c1878705a20d841d6972f0e6a607ca5f834f2a2a032c381927b274e273c2919378875b04fc168c2d105b31b5416c43479a5e5a0c2d789071a610b66b9e8f6f246e52fa168c2d11c0637cc177800513b216e41bf8df90b5e1ff430a8df485a31b2c12694a905b20b447038e0b1c2638341a3833f06c20eb21a3c7910bda0c5601c94fe85a3093436587830ada10c4a5483470f6a0e3c20b90b306c20fbc3798e2b062a4f141684361ad7a0b249c543478be6093436582d90ada10c4a54835f082e0d1c20183611c8a16bc2dc8e1b299a38c2201c039080603ac6cc440380720d6c72285af0b72386c718928516410d1e2f986cb29520e7c1a387b70e060d7c621841706c30ef48594347873a365c6cf95611b310b662188d371a5e34cc69f84170b5e0d842dc8d3105a234d4b5e8737120d093616c87b5068e0932200c40100720bc491683a506ce32da200c39d2f390fce1ce979487e300e4a4a424d827e0b643da824d068f198c39a981f0f7a0c9691b9736849b0b641268e031be60bbe58a85fd05dd093636582d90bce52a401c83471a5e382c7098e0d0f220c946c783f1246e53fc7068e11162e17f42b08e090a66430c8e9837d06f245a48d886ef076e47a4126869122890fc670987911c0e179c01c94ff075b194c3c88e1100722c5c2fe85611c1214cc8ef90c30b8a0dec3e788e92b050c963c885e706490d1e36584312952100c91b838f082e42cc1f984010ae2105c1a383f10bce0ef41d644038d9610c4a54838f07de10067258b250b7217f471a43ef87de0fce71685b91c4617f458d43ef882e42cc2f3857105a20d841f783bd07e32c842fe85611c6214cc8e043bd8072194ca1580eb077a22a21f7c417075a0fb67228b210bfa16e471843ad8bce00e41ad83ac877b00e41bd83790f9e46b43c88799076e33221d6d6150bfa2bfa1c7ce3f05c217f458f43258072564a16cc2d9246e0c94b1284b9080a04fc3c487350d6e4a9c3de432585b2127ca5483251bee380c6968df3071e0eae1cf94db186d0e3e2b885eb0b7204ec1c0c37f1bf2180c39b925486ff16e46fc85af120e37d2192c2d9246e0c941b9c6d52e790d4e69f85b91a690c9616c9237086200e436583251a6638947038e2d1c4e3a042f985af216603ac70a85b906fa388c8af86ef120d0c9601c85ed064a34bc7098e0d0f2253fc19fc39f0f6e1c0c61c4325864a1b2c21894a9007215c419f8d3d1c96390c71e899b0f22194c859915f07064aea19fc571064a17b4365849f086252a401c835f082e42cc8af834706fa233419f8e3111fe04ec43f93f6868f34fc1b085af0b4234c2192c6e90f6d))) (q (ReplayFast.packedGroup 6 0x5de4ec8313036632da0b9c03911721f3c46188a92d36532c12e825f042a472c61b40dd8da2098a007cdf71a5a380c007872b06fd0106424872b0cc60abc0e5400f9c060e742b885eb1bf6275c4ea80391bfa194c3c880dd1bfe297cb4c88ff11f254941bf82d90082103c44e88b506360c6438985af001e173434988750ffd03764ec87250dfa1b440ee81770ebd032e00594a90196070406e81730e562a244248f99077207ec1308e291c0e38b47408cbd0caa0c4c3ca80390b724aec711856f25d23852130c00510920ee41dd83a31512180c3958f99007217b419f8e0f13c2384c65c84a30caa0c4c3ca939f0ae63814bb6807d05fa535c61c870927da03cc72792c9056d09361898795117107ee37e866303965b4491b8261097105ce002817313d6381c71685af0b723854711976d00fa18542af819d83ee19320b9c0dd295217b40ce82ef1c1e384c7068791003e3e6465c83130f7a0e8ca6b824d1871007e0028e0f0caa128c4ed89e113be17b41e587130e620184a0884bd081a106c46188c7114e22b443f94430d261a540fd81730ae615dc702800f00fa21d405e83050882007c28784d1162e0bd4af687b9230505ce2f6803902e6525a177c2ef03de3922177c57103de105c01c8e410ca61e442d792bb0b7238741898e33138633120cec00529524e140ce82ef0ae63814bb6807d060a1b440ee42efa22a32e41898e131c1a194cb1d8725295200e446d88af28861b445dd8a73043630e20ced1150072105c2b8819d1c8a332411fc65306261e6495d419da22a1c942b8823f082e00e432987910b5e4aec2dc8313197e241c65d40dda9523894705819d1c760bbc71c872b01b90bbe2b88e3f0cae1e44177835f8e260372177c4a30bda00e4a4b86dd0c06230c4d588b906263302130c02b2b6506760ce8e0a849b1b4453941c18196002ca5481c11c4a381c7168e811b2617cc1ce85af1c2a0934b4c8e28849b1c9448395a88383032c00594a9007217b40e08261049a383c7098d8f09460e7447f889d05de383454486030b8e1dc4a7f424d849a0cfe544860325ba39242dc8e3325d25612126c417295209346cf8d9b2c2a55a40cc806085e7128c29596852e3a4fc42c891b2849b0e7420b85ed049a00e4a4a8e4080c3128c03042618bda032c00594a9007209847098d8f073a1ecc42a82ef1c1a2a240e588492bd2180c24f83a304ba04ec3bf838485df00e41ce82d1aba2238a130c00b0e4a098433181cb10920abe91b83612e6d09860e0800b0e4a09846cf85af1b2216e44838d9484c3002c06594a904c1098e00286fd0e4a1d7c0ee93850f764db45ab4261873a1c9420b85ed0072238c453942b1c8a08fe2dc85af1c62241c70d41c18bda032c00594a90072382c71f8d970ae20e740ce8e3b094625dc9128603151238e43c88657268651ba0cec72501bb38fc99680dc82ef00143de936d0f7504162dc80dd8b5e38bc4838e188197002c69b8d2f1a6634fc06581051a75033669c872b068d032e39283468017002c06580dd1bee34b46ff80cd12523632081c00512de0eec06f82f92d1503366f98dfb1c0252a4081839d1be617acb4c87a50f421004066410380720e742f58e0111ca1f546fe8715067d037600580cb29520abc06e81031c0e3a0471485f32d320e744948d928207037400582af2c4e52a40bb819d020505ce45c8603062626ac65c410383de38440b98d8f13c2277c25185ed0072239447c88ff2a9649f446287d5112a229438987170e2a097cb3587bd0f763e647068c3902de05c41dc8603162e171c081856d0ac238240018a5f0a66608431e823f228105ce0f789db13be128c2f6803911f22394aa5927d112a22fc3ea87130e2e098cb3587bb02e205cc30185c72bb215d470289071c122334c10841b05e61f24c17419d819603740bb81ef1c222784251800b055e589c1ce83f31b1e2c5c3d186cf04c215841688e0882ef17b400580cb055e52a4723819d038205da130c00527ae3ffc1778710838300e43d28bc705e248b41b383a5198906761ce81779252366a06ec00b01960abcb1394a91c1638ec0ce8e25094615c42f68e3d13e627c401c88f911ca25dc91292e7117e21f43ea817102e6180c4b88b1f0f7638e4389817703821b7413182611c5e1964466860727c6608420c80dd258d06760028e25094638f44fa8039073e0e746208d97163e0dc40d9896f19820eec1dc819d1c720d7c9eb95f486bf38f42b08e2f05a314cc8d0419d8cae1e640ce42af9a7634dc69781ef1a65032e002800b295200e40658df71c0627646968e011bfe37cc6fd85710bd60abc47c92e705a236341af82d90f2a0d8c65b435f8072484c30189ab0f7e314465b42d185a215c415780390bd623943ea833f8e8e0bc45dc42d98caa00e41bf92210e260e0c52742d18e260dfa157c65513b20e746c681b3196e1e540eccf7b29b906ce002836283530c4ca9a419d8e2a15c44b8957b11860dec45c40cb801652a401c80cb1c0e34bc7078e0b0bda128c0ce88f92a96225438987bb0c0657641688e04833b001401c94a91c0e277c7078e1113b6382c70984a3033a38340d48d8f0caa278458b836319720c4c3ca81b30ae63814168871300c20abc20d81d885a338447038e0f09461eec48396890ac2382429986d523bd0abe2518e1114da) (q (ReplayFast.packedGroup 6 0x2c00f800f0396013c0b989eb036632f409d8c3d00761c047148757177d05ce0b9897f000a05cc01c85eb11c615c40bc81d9049a16e432a81a90f6a1c0471997732b0907660b985eb180e091c3808cc514be086c5c441cb8016007c007804f073e072c61e92291635072e00581cb036625fc914891a839715c41cf94a9039608e43ca8173188a19540ec41738e1e48a40b94239980e48a456941cb8e0206a69138173a41e04162dc8b1c809f34fc00289990b7234d42d785fb2ee634c2020c757173d003e00594a91c4a34dc71f8e3d008217ac0078713020901061cf8c4124522c7a00fc00b003e34bc7088e0b1b1e01042f38b17271a383c9258c3904be05cc46540419a5e0e7470594a9009e383c52f804102e630e2020cd2f073a1c3c020404fa952013a0b9c21b1775013e380839d008300e49078bbb1c120bc4898401f8016010400f8e2b1c5a364c0278cbd22522c6a09dc70f0077483cad4401fa952002c00f804102e617ac2618039027600ec4fc8e4b1b3e3924b4c88e510ca1ecc20e883b10ba215415782d10e1e1ef462383a32cf60bb412f83d507121c5c38c88fb053d05de38780a3057100ee0058041027652a400f81730bd615c401c803b1b36195443288e311d6560c6cc824d02ee32820cbc7d504721d1a0bbc005136a55a4b0a85fb120e155430a8a5a82770d1438781a8807701042f58039073a00eca7f838b2a5500ee020839d2952002c00f81730bd615c401c817700761c3c0cb87130f7a1eec1d1860302761c4c2f587b310aa072c36d83850ee653fa0e5d52f120e56120cbc039295223943ea967b0e8e311417881972d3100ee1ce803b0bd60c742dc85af039638cc52f8365052900ee01c85eb11ca1f54389967b0e8e0bc42f5803911ca1f54389874705ca2f1c52f8a4f042a09743fb920f007505de1ce85eb007254040bb4247a41e50b20b9c5eb1c7a05cc6cb41c184be23220b9c35f00720e7447287d501b71d1c1788bc28083007c00594a9007234dc6998d3d1a7e347469d85eb00821c3c60c83a101b659ea020cd1d0082036c01c88e50faa297c10a8a4f2cf61d1c12e95711831007e0058701003e489c58d404f873a0e943ca879f163623ac479884d10c647d41e8825d05ca0bb44ab8c3c803f52a4005801f02e61c040e081a9048e0b442f5857129520bbc6cc8735009e5852177c5eb0ae252a4177804f0b7244a458e404f800a205438085fb12621ef43dd83c5078e180c528813b093e013c27942ef8bd600e447287d50e261cd4721874705e22f12123c70102e606a412382d1a44e2c9a157c0390bd623943ea87130e8e0bc45e542478bd600e416841cb920e489c58c41c18bd615c43808039038206a43d988550396091c6cf8d990e6a55a44839614848f00e48fa825d2a025d5472241cb9986607c39a849f0dc204ea0e0c5eb0ae200e4329817706261e6491081a9873a489c57f4177999216e465f85af0bf6606c65d41739a7e00144cc96830b5e17ec69883470c2a1ff2020cd1d244e5e7a00fc701244e2c7a007c0390b7253ac71785af0a5617ec9d48e1880170014a54800b001e01040e0801f1bfe37dc4ec8d2d1be637ec0b9836b196d05ce2f5857102e60cfc6fe417382ee195401c82470f3205cc38987bd0f760e8c0d4401f801e002c02081c12c4e52a40e58e071a5e382c70785ed0caa0abc86989ab1f321afc30187131c1a525c3b8801e855f00142518bbb13c232e4157856d0ae63814bb6807d017e000c177823b06e244aa157c005094617b44f08039048e0aba0e5c005001e002c02081c12c4e10c4a54831903960d9c4f5837b06d70dac1db896e86f700140e583671c5219545df89eb082e00e465e833f1c4e08fc11d942b0ada15bc45489c71c2a22d489a976d00fa598405f86db2fa644621b3c41703de0d9c94e8cc486cf15c401c823f1c820cfe35f909a863317cc01c8e251a6e38ec2b884a30632180c19f8657048e525cb9d8cc0867f0dc4364431980722a244d58e391982091e32b824683831c9437e938516ae1eec1dd83b901960b64a6d93ed05ea180428c837102050106007800b295201046fb8d2d1be637ec6c685710bd607046ff833f063256446fe43198bd60c621b1cf8b04360ba401ec03d11650cfe6c68d2d196e0cfc9448dfc867f0e7418dc313295d0c661ce803911c6229ca2182151ad90bd600297a927c254e216cc2db05020d84b874041801e002ca5480411c0e0b64177d2891c190b662f692031a5e363c1ce80391972238c423971f17750abe7068cfb15121c243018c3904c3171c7ea94f2848f0c4c3cc88b9273e230cb2d4041801e002ca5480410382072c1238d93073a38a420b85f32d31091e20b85f303de366c12392891c81091e1ce83f0839734cc0f78d3a8083389469b8d970ae20e740e58a890082180c9128e3a839734dc6cb839d1c4a15c42f98e39038238ec32b81cb30521eea0e5c4a3073a00e442941c18e4a2d5c3dd81d50196037616d92030791032e9c382470995003e00594a90072032c6fb8e031a5a37cc6fd85eb0ae2003c6c6817701ba1cac544884900823e6430183a31bfe32dc32a8795273e06a632a80390f9e22a445c884f02e6532c36d8215070a0e7c61b8709060252ea06ec1770ae237ec7018dfd0ca61e4406e8dff02e61c4c7cc81a9196d) (ReplayFast.packedGroup 6 0xdc218cc1cd03161604c06423f8c1e559cae785e083b300140dd8041007a026c005805929521bf49c28367058633ec0ec8245070652a401c8f5f06fd076601c8e172d5e38c42b7823f240632fa0ddc03d163d03763928b570f7618942e880dd270d00f604d800b00b20104a54803d1c1624a42fc8f5f18720dec01c8d8f03b24da4b0c87b3107a50e47078bbb04360ba4b6d403d80b224a404d8059001617e402094a903b20c641a2936903b20d1c2fc8f5f007a15e430f977d14ba1efc54481bb148e4d7c4d4403d86d616ac6c88df51c3a00f45de4345800a52a40058041013601640ec85f906320d1c2f78f5f068a00e437e93852fc20a0467d837f86d6238c453837f1f162f44a15436b8b5630ea1a3c5f91ebe365461f83471c662f0400289ef06c600f47188df90e0e33ea01ec21b05d200f47a443199ebe0d1401c8d971c5e31042f794391c76097c47c92e723ea44a466041d9800a17e49ce860f2a0e0d9c3df8e7f17320dac0e686111fa607642f0857f2ac50166005809b019a0162161c0050e0e1c949c28cfd07020a04a89826d25a24a3ca7642818e0e1c942588cfd05020a3e16d8b5680b3026c020800b0586382c58b80590bf20c641a396191c1e0dec1478e131c1216cc702437b873e1edc3848c3880b32c5c7098d8f073a0d1c70780592c3216c4147d77d051e297202cc39d13c2183c544836b0f9a383465c8c3906260e94ac1825f00b10b0e04d800b05860dec1c2838f0af2187c3df8a89077660341bec37d0bc90e3e2d880050586026c005860f2a0e17d41af855f0a965bfc3a787c0870b0b0c04d800b270a5f841c083850b610e26c0f8663070f497435b405980b223aa1c2c005270a183c2fa883106be157cb7f437b8136002c1a3837b14ba0df6aad8f5686f7002c04d82c3063216c21a3c5f928710c6600285f90c1e541c80687b70eb6157c2a596ff25e90b0e020800b06f60df418c829f05860e0c1a394a9037a5a64724434780720d1a1c1c39d15fd0b0e005809b06320b0a1c0c00501a6030406894ec86ff38c42d58e1a86fb17cc58a437b80160dec2bc861f2efa29744868a472d5a3eaa1bdc3190b610dae00287bf078e39fa1b3c7252a9d0cfe35385a8848b17bc58e41a984be58da04dd03d013505ce32987971de104ee189865504be3aaa072d1dd0bc1036eb5796991c65026e020800b2952036c072809b027605cc307824482e7392c709833f1c6e17bc4d58cc9062605cc70985f70072492c623837b1c4215bc3cd95251c8a06a4b978e48867f00144fe85f706cd04ee6cf813b048a384c71b85ef06d60cfa1bdc5f70af231542ee8e49093e097c93e436b873a00e447c92e70bee0c4cb7d91f502de09747aa85df289238842b691fb1c910d4e12e82e512ad026e072800b06a60dac12280050bee16c4c0294ad12d2479404d92a0851f1c4c14743719eca30fa1b5c353001603942fb80412c2a16c419f839d1eaa0c4c3ca83a502de53ea1b3ca0d06be150c8f2435f8c1e191a1a9c00b02760392147c49f2a95039600580e51c2237cc70983191c1216c419f977d0e26317c14788d281cb10c418c856101ca040e7018e4b037a38dc299973881cb0c641a980db0082002ca549619007216e42d88f572d5e187cbbe852501ca5a64075952f2e5e38c2072c5b913de0e7c0728b1d06de040a1a9c041001600e41af8e131b1e0e74162835286bf0c64b0a835f2a56392a1afc041073a586400594a9007223e4973835f1c0606f471b88cd0b56127c71085790c3e17940b796fb067d0d7e01c8353ac320d1ea80833f8b62503ca164319858a002a18ac00527ae479206dce0b01b60a7a168c1312889036e00580db027717dc11040db9c160a7ca54800b0082382c06d8d971c1638fc00585f5000a27d42d7813a81b737ec2f98039073a23943ea829f1c7a553c38980da808340f402040cd8e0e4a42020c00b1a6e010469f96831a7e0334696860f2b1d03366978417024a0332020cd3f1a6e002c18a82d1008232344d5860f2d0501067b281bf1832010469d43159a3a34f469f800b05a20c546469683000a2664307954f0f7e3d9438982e307460f1c60c89a314a2075c64d43158f2a1e7c47888f30faa218cb41860f1eca30648fb84e915d214ac5f442d19a6e34bc00584311a5a105c16886d506ca4662168cd37082e34fc1a98c8d0c1e1e5409292191a725cbc69d400ba07a002a126c0052f2e33ea0ecc7bf303255b2007c78506422d5c93d84ca8017002c007870703b2093400782d100150bbe142972105b61ef2170c0a32b7606ac24f95ea85a31c1c91382af820a2c9a14fc2e11c7d0a261b28698849b003c5f5800a848f1354052801924b508e633196f483971c04ba9413baee6386201dc7351641003e81e800e803f00f4a65400f8016007c0078e071a5e00ec7098e0b13c252a40d98cb9027630e40e583a3047217a40548e088473384c4f081b319721e5418a41cb93c206cc65c803b0396383c38081d9a44e2c5a0e5c3130072195412f94d71d560e142f48713109e3824483824d0ae6381209dc795007600e438787b7009f179ca7f403b873e30e49148b16801f007c005800f009e00ec7168e4b0bd627f4a5481b319920c4c09d8c470352392438082d083530a24a6b87131fb905ce1cf8c47027748a4593403ba952)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2e2f785f3179d19be2f68b38809315ec024455d878e0f142a4c5490aba0352335c3bd01aa0d1cb054661889e160c355419b83363a5a32ccbd70b662f6200bc01704560cec02596a28c9f0e8460f464b91ae002a324c7b50c7e1d7a321c133046518f635a86b10a46304a312c5eb0bde359a308c6ad0b4d182e383958c8c0f1ed43b045e18e5a114c35a45d5a7ae077c28e442183e6108229ec6150079147629e824d0a390ca619496ee84cb0604132444989ee11222e5d3a70d6517163d48d7c8b835e2c5af45a9863a26b41b2859785e60cda2cac57b08dd164e20b92188b03154c7cd4577896e1bca04dc09b162d15d62fe81e922f215560d385cf032605921c3c38727990b6639286fd05b22d5a289ca890a2621222a1c62b1f55032e16d80ca8a830c14947453f84be4dfa29ec61b1fb114ee5448ceb30590b6616c80ca8a6b594c3de452d915222fcb4d451daeb60352289c1d52bf60f221c1d79f07063472288c0bf2485143e39a87c28a1b189c06a43b7876e5e4c1f9450b8c36142639f87c08a0b5b1495485038c361efa273c6272701077e1e2898e83b305b40b481df02990416051962a8207097c3ec40b5865e02d203ec1cd2c4100f627387ba8077063473e8cf9284500e6bb6807c8017002c0f5903d020a382c01d800b03b216c401c9691162d00e6709803d19721e546c789e1007258643cf950111d60e844558b17187204c47af942302060854a658e0e83b32fac0ec8b16820b40f40824079a74e3d5a002c00500f1071600281c483b700140ed40df800a037a27fc00518c513de0028b8280ff001403f44f3800a21aa273c0050ff9138e0028f3089ab001462d41c3800a070a268c005253508be002822e899b001480844c9800a56aa263c0052a7d1316002896e8987001453c44a5800a370a250c0051d1d122e00289e6822700140894483800a2402237c00512e5119e00290fc8893001447b4447800a5daa03ec00500f91116002945688870014bf44441800a29aa210c0052915107600297b488330014a04440f800a5072201c00523c91006002970a85f3001417c43f3800a5bfa1f8c0052e090fbe00294d087db00148c643e9800a50021eac0052c3d0f2e0029610877b0014a9e43af800a59e21d6c0052d850eae0028e6c871f00141d74385800a59b21c0c00514a10dfe002943086fb00142a0437b800a28221b9c00528150dc6002894486d700144a84367800a51821a8c00528ed0d1e00292d0868b00149b642fd800a0bf2179c00511e90abe002922a853f001491740d5800a0352126c005240900b6002802c848b00148ff41e18e4a09cc122410583c2093400581052d222c9a082c00b2d220412126c2f303c200ec157829f0862002c75a916b225204c4a169423068a38dc70181bd1c5a09343958a8903f6180c96e930e868b16e43ca96af024a38c490c872b151207eca9743198e4a4fcc1398785270e0e6cacb87ba85e707842d842cd916e59820f0d03d03c108d646088b6837700140dd41e183c200ec0058235164d09365e58cc91c8a1b447bf823b2271091606587ba846b04e42d78b1883c300ec0058beb03b307a42fe81311ebe3ffca1191792e562ada0ddc6152726241c1e194010abe268209cc005063e5db430a93931d6a0f0ca1889a128ed00ee01d8d8f162e002c9498e111c16384c0059129026232e4a1186d517761e5410a959924362d547068655046a3dbc707403ba07a00ea02cc6692d0d01061788f9480770104593803b0082041201ec3bf148500ee002803d0c2a241c01d85fb00b226d43fe4059807617ec005803d27260f0c1e083a30c2a010409c8b270016557c00285fb123601645694139a496036a01dc041007a2c9c0058b1f120e1854aaf8ad3162a1e5420b9219024a00ec5914041808217fc2fe81bb008217fc2fe8139053d040e0028369063e505c0cf817f18d608f411296872c210106020800b2d2201042188561053e04e408141bb886215840814139801616e4b57912902625a5ca118795042a51f202cca510c96075c9ff40418016010401e89070c2a4ea428d9254807b00f458c8059007b00f42fe85b0807b00f42d840dd89d247dc0eb8c5681b75e6c57f403d807a026e58c80598b5e2c9a01ec00b007a0106925938d2a8d00f6005803d0c1e060c941901d0272406a01ec2cd008238546c88df5082e016470e803d0f6d016696e86032eb900f600594a900b21c0c70d803d18750106002800b059a0c7c9a287b71db20104388809b27ae298c0f080d502625eda04dc431013616bc701409b882e16bc55b8e2d05e63922020c00b0e06010402cc31f27ae4c1c1b94041a95216bc7168d9f1c0606f46238e45007b0e843ee400b801624a402c400b801600f458b400b807a026c00581d90bee01042bc861f2fc21efc544831906f9010600581d90bee179c0dd8041007a0e0c02c809b295203741a294a90016010404d8059007a0e0c0dd81d90bce17d406e85ab01b5076601e800b300a06ec020803d0706026c0058059273a52a40ec8221048a036c1a3870704aa117c12685ab1b2238745de8e1b06c63d9461d424d8e561afc424824d0d6a0d443d14347a952002c020809b00b200f41c181bb03b2088412280db0b560d166fa8e1d082e5a6206dc0051b2a27bc71980db0e0e33ec7188bc106c6) (q (ReplayFast.packedGroup 6 0x532c10a8a61081219546d988f1117652e42fe81e90f521e2ca0f8dbf0262069ca28816500e60cec5d7878706221e141c2967d10ae36ec2b9844f1b6a101c06c85d9092219323f8c7f1185d275ea70822d025e50a43c2832106d65ff24eacda1134e363a4e8c7950f5253fa4e1c5e7137127060118d5089a71e546158db909a62eba4ddc6c726dd018620b8060937314f49a2981a936b085474949b18bea3d7a4d2c9a518b126aeb16967f07a126a65c28bfd174e0bb4b7049a5ac5a0e946ab43a987524b120bbc2291ccd048e5da85b9175d00d601a812302ed089e35e8226934735042998d5093431ea456183a12a02179ca8c499d873a0e845bc499b8bfe54624ccd2b104124fba4cbc7a91aa626561ce9500930345b41d6951692fb5d3c00d4977995616e46524975805216524b9ce530be23a6a4b7cda1094636d24b6cd2104be30aa4b4c5fd0a79259629e80c710811436314850c92c7394c0088e90875f538438686830f0a0eba3f1c7a90fc621924aec2150812244a4adc5f12a01254e1d08abc875f59cc1d74951873a2b3a35dc3a115650d4e3e8835300350cb65f58b2a82870cb40a145418cb61aea1dbc7070a810ece1d983b692970e74a5e476d8eda29621b9c75b06e51d2635e87488ccf1af44be41178cce045a0a4c5530291185e30b8fe8928b0fe492b447f88fe10024a0d31d080109562fb8254927300a46ce475b8cbe1d6a1c6c78b169102c61c680b086ab0d54bea49358f1a3ae245ec799117924c60e6944c924b571cbdc4921840626921ccc0cf07310eae3c183aa923b0cb4bfc49178f52293a3c0c78d0f01245638197828ed717cc3b544a1a9c21282489c17729aa56ea361c6c30b7216cc59b490f95920e7c57c490d9e9e2bba482c90518560e7c690490587420e7460d4903968216bc5a7490191fe30c41cf8d2691ff0e841ce8c2091f72c0447bc3a1157523d658783a11591239e3c98795194e0e7464948db9aae0e746de48cb91962c02467c39d15f1232e1ce8aea918f4e4c30a91ef03a233d2451c78511460e120c2c787030a559a461c3fb1173014c21c48b18e76037a004c79d0011209e9c993d70c2a5e4c8f7981b017a3fa441397de8b0b1e2c32a92190b0a1f3a452cd0b0bde339a451c45b0d6d22867b4846e91372b5c2f58ada912733842f78d04911756fc2f78a1c91134fbc1c9cf610f7e0e4c3de435187860f041a84887878644043df48858b5e36f21e7c3cf1b65220ec0c87be91031e2c47194ff114e1dbc3c987950ce233ba3bfc77f153521fe3de862707e521f60bd887b8562303a43ccaf5073e2b12439c87315e921de7bd88ea90eb2bec1cf8aca90e70e74585457f8cca113c211857f2e491b3e2f986ce8d171a2c5ec85f117990c3e4be953b0e910aae155830e848b00ac1ff824490e305ac40f97c490df2b8c5b98acb1622208c57d486d8462295a435c0d9089e0e121eec61527260f74326481990d6206466f486b8b7216cc66d48679a1616e4673485f8a8e209c4204859967e17bc5b0466f968217cc5984501965a19bc28048538a322b82427cb430bde2d92420d39327f6241a41dcce10b5e33ba413c55b08aa4e4c30a8907266e169a113c455044e196cb23897c903f05b4086816a90230c7c408481d83a21efa40cc5af19d9204e24d849d089e10e2408c34705465e92117c22f045a2014096833a901b08ac09994228b2f0c7c2cb96c6901339f493848078f5a1ea45d346938e0a153c9b78429277646a4971865f09f91886310861f1f55099634982651d31066e75f819a87e30f0cb96437b898a5ea41dd83f106f51f763c887dc900b1e14190832310070daca1348018d522c2a3ffcac7073e2bda3fecbf10b722f723fdcac707422c323fbcd070b72338a3fac579287e17749e0955b0b4d1fce08d81cd287a0ce23f8c39f1a491fbe3f78cd10be6337a3f7c5f10bde332a09ac337067a04d41c2412982520e1419c47e983aa07442d347e78fce0e841ce8c028fcf322c1cf8c048d4b2c0c2f98b008bc3567c56b43db8d4a2a8217ec3b90a921d941ed82fd041617823f1cad70be62b5229fc3130a7d1f863d687a91b011f763c9879519e11afe35f82b4830b183c08d87be81e703ccab94143830a050a3e9c1e302c905f6282817d0c1e3eaa3e4c70b25211f1e2be82ae8f4f1eb43d48d868f4733742f68cca8f4317bc554477f873e2a5a1d8cdb90b76365a1c7c36f07620e3c3bec1f106f51de63d687a918411dce02181ac8ee35a74ade85eb18cd1d8630c80d48eb7109cbc743c7878e22823aac90b25c21d3e39b84b88d2b1a545414743809a01440d6403d8a3a186401e47418e621d7a397c7ad0f52349a391c07502c91c861e28eae8e3f187c9e142658b5e3b02095c12b04c91bbe3778e9d0be23952377c5ef2cc51bb61d1962c8dd32f7c2d78be4821f043c93846e78e1a58a232cc0bf01a6159a12cc2590cb100262de80088dc3527494685668d9f16e42d78e588d9712740e481648d9335342d98d508d8b5fac6e285af1b6d1b0eaac8b3a8d7f55cc15b416782d260740b344c994e62d1c26497fe8d77197c08346ad8aae151406a41f9818203440fc4503878e140a354c3a115891a5600384988d2716cc2dc8e828d2300ac00c82328d1f07d4a0f45c58f5a1712310c5790c41178e952810f0bc5) (ReplayFast.packedGroup 6 0x22ec0fe85b91b4e5de45da8dd9045e089c5b2967d1bb507f63ca879f11e222ec3ce96151ea207f46ec822f044e27ba0fecbaf101a0c7c4df87950f3e23c445d88eb11564864a6581fd0812085419d926702be054c24a89e50cb2516c73289ef056609bc26a431784de19b4207420580da1e5409886cf0f3e23ac479884d10c6081418b870d045a275c74997512d050c5e3ca879f11e6218c474884311d622ac3d483172a02397c345916b079a052431b8e68879b3a5c6a894cb06870e94ab7892c862f1ea43ca85b90b6a0c5c5e695010dde18d44c642058d9e04c41ce8205045a275c7499682840b1b3c1ce87950f3e23ac4608897115604c4036879d06860f342268e69040a3512226c1312ef229a46b9831f101a45aca118ed514220894251816f07960e6c014859504ba410c77643cd8f3e23ac4558e971ca2269c4ad8e0886871b3c1ce87950f3e23ac45581310b7a0d0c3ce97672d06081610294ca868716e4367839d0f621e543cf88e9108623c4414813100da1e744ad8997144e2f6c18f880d2846085411283cb005215ec2ca844d0f123bb4a5a823b23da04dc1e6834292b71e7c47588ab2432532c204821500ae3a4c4cf46cf82621e74b0a89d71bb21e5436785b90b26369a367c65500da1e544df92192436102436745b58f52256a10ec7a90f3e08742da88ea8d9f085402b43178f520c5ca80466b8a9219aa31bc7a90be654022ecc2af08325a1a2dac78b10ca16e42f98da6843b1ea46db8da10be253fa0fec43d08aa279c6dd40578262586c73380570f0e1e140fe84c280af027c039805683fb11342d285a1080e055c51d968880db17640fe821d05ee01b2168c1e913b501b62ec81fd043a1e5490882d1123e01b42d78b4b02931ea490c858929fd01b61688b3d0bb21e543d481fd043a4844168891f29fe1e7c475884d0caa486c10a8149284618dc00585b5104601b231bc54d0bf624cc32381d70c1e4ffc1d2978882931e542ec9219081207f410e92110f3e23c43ea8637029227e4005806d08ee47da0a4c5812566052231bc7952432102410e854d0bf624cc32392b302b6183c4f484f485a317640fe821d0bf607a40989179034e51440b289330b9d09960f482d0843b1e543cf88f310c623c445d88eb109a1ea4132821d00f60e8441182592a024c1431b86c3004627042d78d5e84cb066c13287950336195490d8215243210243cf88eb1182244c36141fd8bb207f4367832d13f6247e1d089530b5e2afa367c1fd0f2a17643cf88eb109a1ea403d83a110465404367957500461b22196c1e90bfa04c48bc8a09034d099603d875704b107f648f85bb0b5e07f43ca879f11e222ec10e832d04ca1c34116879d16a2026c55294b72cfa2d3248fc1fd0f2a1e7c47888bb043a0cb4132870d045a2d0c4fe8aa3296e21f6b3e8b3e865b07a40988c4f22f2275c4ef42658f2a1e7c47888bb043a1e7411787cd13fa16ec04d421d8e1a08b43ce85b1045e52dc76282592cfa09920fec2870f2a17643cf88eb11560cb443e89fb03fa16bc10e8b2a83fb0e7416281fc90fb0cb40f48131189e45e451f8131065a21ee62781e910f905ee749817b02fe21ea196ca432aea290c36787b1065a1e542ec879f11e6218c0cd86552436085474982591d8a27fc364432d850e17643ce8709148e26c43e685010f5226543ca879f11d622ac0fe85af065a0876bbc8b4a83fb1e543cf88eb118223a43d4878b1652247c59b8b3d15462ce432a9219243608742b984a3081a07f43e74a47948655d452186cf0f2a17643cf88f310c623ac426819b0caa486c10a8e932ea21b22521c6c30f2a17643cf88eb11561ea40cd8655243653fc10a839d1d261b24a8e9808895b12b41574a4192a653fa18bc5e71ebd07f618b81fc947f17f49a98e67064605f243ed1791d26247443e49a18bde268251ec22d29c22034a11812d0942109c0168f65065528ce5518757157928be10a975094570c8c197814d02cd2896018967d144a17bc5c04a298cb613fa512c0312cfa2df250ec70b1cce1e1419183210d0e109c217802c9433306c3ab8ba0942b4fac3e042cb8b76269c59441fda7ce50449ef82cb03f924e6b9080b10f7913ce27984530e761ada202c93909ee550c27f84050059284674b8e692c9e3b52504c0432ab927fe1d2885a8ddb1bb49f745b59a5e16d46a649fd8f3a2cdc2da809a93f71ea43ce9501058a14024fcce870b6a38424fbc1e90b010ea607483a88db73e347c986db1ef927c621580568bb317644f849f58bd62c1a4f9c22d29c2331c19b8425085a0e124f8cb050b5e2c0a4f7cdbf1b7659f45d749418e0a1564363822f26724c5496196cd2d925ef44a09346852b19543d488ab10ae532c188829493db16bc58249ebadb212524f4d26d09290f3e97d83ce845f538411749e784765ec24f2c709092a12643ae8e650575278e54e8b112cfa2c32195c32b04de27861cd97a51cf91d6e213838486e71d6c157837293b304c42fe81e9034e51444ec975f035927660f481310bfa27640d649d593aa36e22ecc6c50bfa07a42ec89db93b604c40d681a713bf5144baf49dd8e16528cb9449db8bfa07a409881ad034e51444ecc16513ae0bdc02145d9aad21b140f487950f3e23ac2ec8933115616bc6e397791b4517663628db92ad21e543cf88eb1156))) (q (ReplayFast.packedGroup 6 0xdb40978ab529fe1e543cf88eb109a23a43d485c115da0c4c411858515790c5e18b812f0f52107422686a90b825402226c7950f3e23ac4559219299616ec204821524ce508c0af814907425e6c54b854f092a10f422a89e70ff510763d489532a0228cc2e0412f8e0e04ba18bc9f7004506a600b8beb0352005c06d9229062d0f362e08aed145e532a18bcf5f0bce091e12387a92a020b2e1ce85b915e5091e3ca87a91ea253fa0d4c06d002e203418f93450e0e5db47af83f1079a4d841a3842309de0a2c18b82b681b7005c03687a901b606a416582470bf6246429e4247956a1e5412343838ae221da165c1a9002e0e0c036841d0b6a17ec18f93450e161e543cf88eb11e2223c45d89e30cb650543c485790af60abc165889f160d10760d4801717d616d20d4c38301b6005c03685ff026210740d481e922f2069c10e81930aea184cb84854d0982185c01492a88353036c00b83830bfe04c49d68a1d1336107410a879502461e7c4758837089a134c2dc8c2f1a4a06a46ef44d3802e036c1c1841d040911366158dbf120a25b4b1b441d85ee008a1c1c0db0706107455a87a90f2a1e7ca7f88e916162c0c2c2831315cd10761c18b0b0f2a01b400b841d17d61e7c47888bb11d622ac1c18b032432532c2dd8409042a002c93394230a9a057c24a845513c510762da8383802e01b42ff8131275a14f41c143b18aea153430b9459255233e473343838706036c01187951bb208140a4438381b6134a1b6d369002d036e00b870f01b60a54099812d094210a490794c0852b08b4387833b052a1e1446e4295845a538419d84c30f0a4d9a06dc017242201b400b836d3016036c1c18dd906da16ec00587950f3e23ac45594cb042a195447888bb0f521e2c1d8829510ae3dec2dc83111a4a27246ef8bb506762034b3e81531bb613549de832a876323c445d856d0ae20ec458385f730090ec69a2831f101a508c9338789025a054c929846f0c3e374c6ea967d17650e0e6dc8655137e1ea43ca879f29fe486c4788f51042a22ec18f880d284627bc09681950705036e036801706da602c3ca878b0f3e23ac1d880da879b3d94bb6831f07e23ad4a4c80d50d5a027427a43b18b722c2206dc8c10f5226fc6dc865510ca036c7a8438388de00b42bc832a81b75db41f88eb501b50db62ff8131275a0db41168a1c86db1e541328dd903fb1e7c47588c1115607f2165c9bf0a79091ec0594fe83fb195490c895d299504be2fd85810aa6601cac781f3048e561a06dc707068e10743568763013a1c4cb2e82b6802f01b43d4879503fa005c1c191d713860b2c06d950114821e7c55a88f7074247e4475831f158222ac44b88c10946593c097897102de16ec3fd839b2f362084333430f8d7a0c3a06dc06d03fa005c1c191d71386274448c8615120e4e4c1718795156a2c0c47d83c30b2620042dd80db2e4e03549eb845106da0a7c2d042cb858a07f210ed3b30c1a136cb09412f91ee254cbbc86a8802f01b40fe879d002e0b2c09783830f2a1e7c475884d0e1a23cc431822d2ea223c43ea879d045a029c10e81990b8e2bea165c795002e1e7c47588f100da07f43d48383089a270ca8082cb0faa22ac483871307625de459989b90f6a065a1d8cb6b0e8e0bc4555438380da04e40fe42cb8f2a1e7c47588ab167a0f341658b1683335384113836d13e504e630a813901863fa42ac81988273185409c8faa83335ea497493930c2a06ec99f88c72f821fa2097c22d29c21c340f4812f02621f341d78e931cce45e44eb86d30aea1e1c04f94a3114218342d04017802e274422686a4802f01b40fe879d089a066411683b1002e029c2e38f510b760e0a2e3c22d29c21c3418f880d28465bac096832b022611bc369421d845a1c34483861527261c4c3a3874505ca14ac37382b50c9a02c40d09428814f17d4306821d24ce1fd200bc199045a5384226806d03fa55dc0dd9393118e47bcb518017017a029a1d8c19929c201b40fe822713e608bc1b6c61510be210432681572b4d08762fa93b30c1a556c3fa85a702a6508a0ccc1990f2a537445589d5076216ecbbc8d8c833311340fe806d0f2a18dc3cf88eb115606646d489b71196532c10a92672846185442f836c833323ac455821d1182225c3d8865903325de443989cb1ba20c7c40685710946593c2e3897102de180c6f18f6107361154ac5826f0d175aec2d3419991d623046dc896f0332504232cd3b30c1a15e4aad85a08c6f113403681fd0f2a537445586370cb226dc0dd88ca8cb35de443989cb037518de4df81bb1ea1113603691d703f908766df8de72ef236ba0fec7a903fa087422686358b6a0e8456185b912a516d658485b9160508760fe87950046081410e879f11d621342da864f0c6e18d4625464f98a6208c4e045b58f2a1e7c475884d0b7216d462486359046602210ec1fd004608143ca821c840b24142dc87f1073a193a0fec7a9040a07f4226d5752a0107f6102806d0f2a07f43cf88eb11e222ac45d844d16762cbc2dd9779163a2d7c554822f044e2d94b3e8b60889b1e543cf88f1117616f42dc8b1715460f3459e822f044e21f45a143cd9ea22a8c18f87950f3e23ac45592192996102410a833b24ce057c1e6849513ca14ac4c68b42879b10f422a89e7167d07f63ce87952c2a1e7c47588f11156) (q (ReplayFast.packedGroup 6 0x1e543cf88f10faa540401187ad04ce1de46bb8d470bf254640368d86814f013c00b802312021e54053406d8a6647da00dc01703622da40278017036223d4036879500361e7c479886311d621341d4821d159219bc1a985eb16b22be430783a507a60f440eb82ed2ada21ba10ec017009e006c0d883a911ea08721d4c8f50f2a1e7c479886311d620dc5648aad2c5a0ba410d8dce836301b43ca801b0f3e23cc43188eb109a013c00b81e90bfa04c48bc81a702de06e40d88c7d1afa508c5fb92990dd906c600d87950f3e23ac426813100da07a42fe81a702de06e48bc808b106e013c00b81b106db551c123d1d7065901b6027801700da2da447a87950f3e23ac1238317968217bc5b1424799aa0c5c10d87fc80db1e5400d879f11e6218c475884d009e005c098802311fe01b46be85c518fa0e940dc947b02de075ca7f85e7034d01b602780170036008c09887950f3e23cc43188eb109a01b42ff8247062e0d4c2f78d77074a06e4af3947a86a71e543cf88f310c626945ee431798ee16e462c4247802e013c00d802311fe08763ca879f11d63354a7f87ad0ef2086c5d341b1984225345d3406d804623fc3ca879f11d622ac03694ff025f25cc2f985ef1cd501b63ba87ad0362351a00dc0171bca006c0368dbd0bf627342d7853d1b91006e00b8dad009e1e5400d8dbd0be6105c2d78dc923ae23d43cf88eb11da22ac49a40a78e5e53fa027c0a70e1e483c027801701b72d042dc8b62814f013c00b8795025e1e7c47588f3109a223c43180db0e1a08b4ba8822d29c21c345a08af90b72203418f942316c604b44818419014e227c5ac40db825e005c02787950f3e23ac47680da8363355ca8e8d7c8347054c0a4417b8eda066a0a4c5790361036e33788ab16622da45a084170cee036c49a82150242508c467412f809e005c58740db9156223c338877b0b19013e91480db03d217f4a61804f0f2a1e7c475884d01b6005c0988c4f02de06e40f49179025e21ec2d78d60825f05ec6ab40db802e068c06d870d0f2a013c3cf88f310c623ac4268017025e08b474997511aed04be06d812f002e1e5409885f10b720524a7f942511b5036e00b80db034739ac2dc8e5281b7005c02787950f3e23ac09888ab11da068c7778e9b082e17cc06d41a38be204bc00b87950f3e23ac09888ab0b723a8c0a494ff0346236a0a4c7ad029258f20d1ca2d28460c7c4068215044a510c1e589751d5105268b58d56825f04bc00b85b92aa904be00b8e9b0b663a1206dceef126a5bb41ce831f1aed013e00b804f00da17f44e6853c80db005c00d404f802e22146e4401b9b7a16e46ee40178f2a01b400b80db0f3e23c43ea812f043a006c2fd804f029247dc29593a8809f01b40278017043a006c2fd89370a790526488853c803708740368017029204bc02780db00362ad42698abd0b722b0a00dc7950f3e23cc431831f048e068c51b94730036262c38b8719062e16e41ec83d1125624bc1d4431787421fec56195290a6e5e6a0d1c7950f52068a123c7950f3e23c43ea88bb0f52254c0d19501144a56c442c85792c89087603680170bfe4a1400b85ff00da0524097804f0f2a036c3cf88eb109a1ea401184fb143a091c1029501043a1302123c5ff09f6008c3ca879f11d621343d4864f120a5404226821d8e3e3d540c084ac829304bc027801700da05242fd821d104e259210ec06d0292005c2fd93450a79052606d812f02921ea420e821d2a0216e42e08ac30eae1e8210ec0db025e013c0368149083a2ad418b88008347213c8fc94fe829304bc00b806d0bfe04c40d1814903d2069c0d6821d07610526036801701b61e543cf88eb025e068c2ff884d0f52091c10295010b7213047aa816f037205246b942478f2a1e7c475884d0f5224143279501089a3d540b781b91432354a0d1c5ff250a008a097c79501b61e7c479886311d6213400b870f025e068c14a8a3d045a04cc0969751094210a417b9682834704bc00b8131052904be00b870f01b604bc0d1920f0f2a1e7c479886311d6213445583cd048d068e09780170e1e01b402780db0346483c18b85b916bd0c5e3ca879f11e222ec47588ab2432532c2dd8409042a002c933942302be16e45548b6505e259f44c58b610a5659920d1c12f002e1c3c036804f01b6483c3ca879f11e222ec47588ab16862cf459d8aa32432532c178967d081208544c58b3f24ce508c295853702be5994005412f802e01b4027879501b61e7c475884d0bfe07f4051812f0346099409881ab02de06e40d4c5b91ae5068e05185ff02624d14b67831f101a508c112802d088a264cadd412f8f2a1e7c479886311d6028c0fe85ff109a3a94513835302623a84a2281ab17b6075c0b782f103720f5c4c58d53074614acb67831f101a4fbc8b681a306e1013e06d801700da06a4027831706da2ad409784d3157a1e543cf88e9108611fc2dc8c1f18ea5c7c5c044d38f2a1e7c475884d0f52208c576950089831dc44118624889b1dc42f488231a9d0c5e027801703521c1c3ca80db0f3e23cc43188eb109a08bc14a94e1045a04cc09697510942109c1c2833702ba1604b41404f80da005c06d81a9062e013c4cd812f13421e543d4863529fd013e4cd89530f2a1ea40279518862f005c0d4899b147906a606d801700da1ea43ca81a9062e) (ReplayFast.packedGroup 6 0x242a2d9d3611f2e002a264c4b30bc911e6a8684c8808b11e4022459380a2497c3c484d10cbe08ca23ac67f0b1100fe01f82530db500fe8a4803f22e911ae2358f7908e23dda235c47508fa44f2019c03308d5163643883e68b131b6421b4585a55e51aa2bac3f511ad140e38a874689830dbc19e8133066e0c849339399098102be43880af07c5136e056800a89a7145c2b4407788be3e5a022c33d008a056c03b80f707d513064ee806d084e05e41f644ada74e499498340af82d602bc7ae444188820fdc114843688f36074a64446b88d63de202ec05d299511ae7ba846b1eed11ce218924b09de542a019c03308f211cc8994033806644f2029c05300aa0cf2226ca311f4d111e5f3843f17f510768d28f9108f2466214dd10f05364b7c7c743d79f224694239919c87a72f542518bec86db0db41b78967224a077c92080f7067a04cc03b43cd84be31721d8c5eb16b90db649485b086a7214c16fc5692a060faa158c6b72e6e4abc3c383368537440c2358f8884cb195c38a88bc848f148c22f82550c55088616b873e83fb13143dc973683db24a45ba41b381520dbc4b382d503664f5c1dd97bd03bf0dbc0fa8871015107064b08c5e801354ac0048e10836317ec28192970e42111a031c5030bea018c307954f01ca148425d823f0052062a0cccaa70bd62a8a031c3bf3055015e28193d703be0e0414d80d48083369c20b8db6802f010400b8989002e010468485b919c9013e8b586208083005c02780410bce0994110889a8083013c0d880630082005c13281c08083005c1238265009e06c43d4878b008204bc3f188e529fe2344462838b0ede241c162871303da1b74251805703f90106123804f0362066402042658362475c0274247809e04e40d841c183822b5a0fecca3094632a20d8c1b1002e2b5c2d78ad8838316ec56941b1808227640274057acce3022020c017009e010402b82c51135015e02085e70262013c0f481ad034e015c13295471ffe06c427696130c36516497892a88363326c2768ffe80af013c0f480170082032466787a28083013c00b80570082018e2fd89b8808301044c2896915bd01068eb8ad715a22b5454c97790272241c4558ae30e26010202bc01700ae018c41d804f0bf61ea400b8a5f29fe1e4c9258b8f04363032031c057009e005c0319211025d018e13295470fcd015e3d4801700ae53fc440883b0f26333420b8cda80af005c41d801700ae018c3cf921911d622ac16f841715a9015e027801703d217f409881ad00ae239c7ff836d05623a4a02bc6550f3e486490d88eb042a22ac7498057073a0b7c20b8c8e80af328cbbc8ca4809f06c402b85e7009e005c3ce85e102620a549d68a1d0046266c10a88a5038220e447682470f3d07060fe85ef195630440e08c9683fb302c65281c1192106c602b804f002e1e740fe889311162064a1683530b1204940d8435380ae005c2f0802312ee1e746058c912642086c174801e83fb1e742f0889311162064a1681fd0f2206c69de87f680db0a54a70822d198e0cdc099875a80af013c00b87a90f3a015c03681b1285a54a43fb813f8f2253fa036c79d052a04b409984a1085250b202bc0170f3a0d4c09f8353009e005c3d4878b00da195452f982311ca085420488c51226015a1d4c5b915b90d4e02780170f3a06c40368819285a0d4c2dc8cab13060e7456e8c97026251140fe880d1d265b1c0ab8791044a13543fb4353994a25e41ce8ad7192204c4a2281fd101a3a4cb6381572c76089426a42df994a33841ce94cb15ae26d464841b1836204ba123d42d0f2254a43fb404f802e1fbc02787a9002e0b7c12380170f1623943ea879d285a2064a7f87910fee11fc3a4932110ce1c4c3a38c5f05e232aa16fc04f002e1e7440c942d05be04bc386822d045e089c43387f712fa1f4216fc1b10262275a027c0170fde013a123cccb0b72334210ec95115a104fe0368a5f2642086cbd98c10809f013c00b8056825f1aec568405792b22b72027c12f002e25dc09887a90f3a53fc3c88819285a01b43fb8a5f3046115402782150812219ca1180dd027e399c02b932101b2086c1d38c10827f1e2c4bc813f141504be00b812f0363008c3f3412f802e25dc1ce80dd268a203418f8e93042a089440c83cb0052165403695990fed037664885b9192d01b6ad18ce080c71e4c56c404f88aa5db4424872b0d821fa47b986b52e0e0b7c01196d50cd5006e1d289aa802f006c00b82f700d9005e027806d002e1e543c580dd0f3e23ac476884d0cde179c0f48131025e018c0d3412f83d204bc75d8d470be6355a097c7b11cc6258a06ecdad0be636f2027c01b00da0bdc02740db84763c6a027c12f00da013c00b80dd03621e543cf88f10faa23cc43188f50f1623b4471821d0f56036a10ec79f11e6218c6428c6d0c1e2e144d582f10746546ca3941b1802e006c036813912825612097c017161e01b400d82f701bb01b4027824681b72d6406e8b72814f085412b406d802e036c00b801b009e1e54011890100da029c3cf88f111e61f54431812f133626a44d583a5184235dc6c393050c7247da053cddd0bde36f2036c04f002e008c480801b0f2a029c3cf88f111e620a4431806d133617fc4d484fb061226ac50e83a5042a08c41148c21149a0ba4a7f87e11e4e099c1978a2880db)))) (q (q (ReplayFast.packedGroup 6 0x8a41f6416986de13d4367822d0c2d03ee369816306de0db419b878506420e3cbc7813307da002c22b82df08f50366000806d02c600141b7836d08b6036419e833906460e3c15780fa82c7021c041934502f2542c0b140d986da0014000836f01b201441998595248a03ee1a980b681b30dbc1a980d880db0014000836f09a6070c036833d06724b8c191838f09ea0ff415780b680db000400284d3038601b4a1b80fb25c601440b484f48387004c0418089268a05e427a94e1248905a61fa924508c208b4b0640fba86e0dbc1b6833706420e3c09983ed08ae15a427a80f101bd01b6002800106de0db422e856901b24b8c028833300da0894116865926c25fc2036c33300a24b8c22e856900da33e42c4848308de13d42bc859d24da05ac38080fa81b30dbc19b838f13ba02de36a86ce800b00041b7836d016e001406c83eb07ca149c086c7b9076e21fa06cc0b7000a1b641b6406d86660a7c2c98789021a1502002c0b700da0dbc1b686d301b2001402a82310456002c05681c303f9001605b806d0da600041b7836d02d20ce41918373038e00140fec3eb2492149a002c0b700da1b4c06c836f02d20004b63833906460dcc19082330e1e071c005836d0f0a02b4262847307d60ee449c81f1000a149a0e3c6d3038e491caa087ba838f0dbc3094169816e01b4369800102d204b41b941c3ac1a15a20b4c0d9066602dc03686d3249a1aea06cc0b700da1b4c000836f06da0cf419b8787064618741b985a107d6491c369864a816f004c01280b9018e4d140bc977729c25f2436a843709b501b61b6836f00da02dc19c833700a216140b48027040e0ed435987530e5a070a05bc36d016e07c401c40b781b21e141f583e70ea60ac2036c36d00020dbc0e3806d067201440b48229040e080405b406d86de00040e3836d0f0e1e14191831f01b21b5403682310cfe0abcb7184a703fa15a411041fd83fa070c3dd422184aa1e1406c86d50cfe5b8c25795b106224abc1da938303e20f9c1d1829b15722ba45919505164d071e19b80d909821b520b4c333022604b42374163a68a05e4387921c800344941b787a50002071c1b7836d02d21b4c7c28163067a5b1c19c823729061e1419182d3286e0e3c16b822d25c2583411083050da618d216bc36f2d8e08dc19c838f0da6158436742d3a9063e1436982d7046208b4157960d05a61104970822106020c1654f8f4b1c82214466242d3ac1a1b4c9c496e30d0212f43da980482c700040b481c706da0b4c0288333060a04b41eb94b10bb2058a1ebc225274e26ba182c33300a204b416b822d2962176216bc43108f90b4e369856106de499c19b8475046e1e14297868507c6014c7b483d682d300040e3836f05a60cf4b638339255e1e1418286b101b20b5c292816902da274c995430586de0cf419c836d255e1b54118822d2962228c9c181f102d90b4e00081c706da183432d82d300a20ccc114822d296214c2169c36d06de0cdc933860d02660b4c22d8433070a331c0bc42d380020db41b7860d066e1e1c169865b0d6e187419b8787060a0f9a306c1c70daa002c21881c70ac20dbc20e4475866e443419092fc82c7583434884608003071c2b0836f0cde0cf40b186d31efe58cc00083e397762f2c2dc8bc086031b4c36d416386de19bc19c8787067a071c306822d0c42058cba184c482c70db41b7866f06721e1419e81c70c1a08c41168621070a116c18084752dc656042b088a30a42058c0f880de82c70f8c080816305c64e52306c5610daa10c4306466f838e0dbc33786d302661aac7bf96330a5e02ec31081c70cde0dbc09986ab0da63dfcb19852f066604b42ec836c8db715841eb46ab8da60dbc1b69267066e08dc3c38785070a271cb19852f0d0a0fd4355452f8ac210c40058bd10a5e4702337c1c70ac20dbc1b6812d02661b6c19986dd268a05e4116866e8dbb11bc14f866f8daa19bc00546db8266499c19b83210db60fb40438083056605e236dc3370f0e0db422d86ab87d618760a785a4860b1ee42d040018a5e0002180c45b01b1071e1b787a5038e0c044bf83048a4f149c19c87870b41149e0a785a6876b120c35b438f80a63da2182c1c703b70c141b683010c4200e20e3c36f06da0f940e38a6f150a294c18e89c502960ed49d281db22a2512cae396b8838f0dbc1f581f106da071cbbb8038838f0fac0f883e5038e0db49a2831f071e5b1c933812d029e1aac293845d0a4a115c3b282af0da1149e2d394b50a4e187439393ed10111aae9ab964d0b4d076e1ae820103b6044c3f693a70d565aa22bac575086d0b4e16980028db30c1401c46cf88f6002a35dc44d00151aa61e98bfe8d4b1e24b4387c68cdf235c9a8847a899b197437f84cc8cb3198c29845958452196c298d4150b2a00b223ec6d10ac2136a23dc47d08f611dc7d4447d9f3e11f48e044e58e0e1edc272876711fa1d8a297c5310a5e14dc5e9453197e614c45e7464f86de079c4af46399c96380c2998e368c6f4974ad280ac8c6b158420e447988f24422312c20927ea242a185c30b07720f9a310d34502f1185e97192f281630f941f581a101620aca309c3d70015183620e800a8be747ac75985b71df517c6af4890b0da117864bd85c48b8f4974350913e81f703ecb6542dd85ba09f22e2c6f50dee022411e45b58e6a) (q (ReplayFast.packedGroup 6 0x16ac6bd48019d1a37a23fecb7128862db23fbc78f16891fd66238c5d0b5a31923f9c70b0f0a0e1421786868fe31c542724727a80a1c7a147c727051e1b6a2f1c5fb3035177eadb93468977178c25d965f01a250f42ef43e5849a12520dec3e503791fbe2db8d9e8fd3105c66c45158eea145236dc7250db62d5a3f3cd651af616ac6ad47e39d923a9c2d58ef281b3036473d4173862605ca3f0cd7f074a34423e8ceff1e023bf425796228f8f37a477f8d7f1a22288c63f44af895e3bfa3e2cd111dfe35fc4118c7e8f4b1e9400547b18f561eb469147a99d9a3ab42d58ef48f4b2d4c2d68b448f471be4379873929011dde38c915311f114563d587ad0eee071c6a185151a9d0d6e20b835a8f430e6412a80d48f3b15f4940479388f648e40e78a0e8ef7327c6888c171a0653cc68c47178c1e53dc3c387168ef319d4a3c86531e091dc620b951e8edf2b345ba8b7114ce2db23add4e108311d3e30d83c88e8b1eb43d48d888e5f3c24c118f008e5b321cc118c7e8e4f487c95b87bc8e3f21049c9861501a24cfa38cc39d15f91c5e0be95668df753ac2729802857b09f493d82bc8ddf43843de46ed8f6620f442a93fd184a47d460b41cf8f6648e443184e9184a0e9460b418f831e07340e787be8dd749ec16d83c900561f12373c8190d8a1f6430e44b5896a1cdc379404b922a012c63540198e0610cc37c86f500321d3a36ec7bd0db74dd43dd46d987f6088a1fbc78701660fdc0c284b902ea03447d5457789321aea043c5c5010e08f42bb802c8d9317443dd436787860d9a2a2c7250aa615145ab974d0f751abe315883082d349840b445bb93f216bc2dd8e1e88e318aca9143538f3a0d4c23889ec8d5708f433b87890056495a342c8b511f119de11e802d13221bcc37c873904f919c63d685748bd72d0c2f58b5a8cdf1e2ca8088e329fe229c3b787912c7619c420b8cd28c9f55d4432464b8e6a5cbc97687bc8acb2ad400b856518aa18e630b86130b1356c4a7f4565956a1f7436288191d8a01ec2c4861c837306e42b291f48c6b1eb430ec6c90b5e16e46af46178f5a1eac57846138f221e543fb460d8f561eb46a785b91acd052630f8149103a3eaa2ecd4ff2a021e4464c42d98e4a0b643dd4589874a22322c2cabd0bd62b022bacd790b7235622b4c7fb11f62004ab083528acb09740b794488a5f37041d08c5c8a4f57342928e7c860b0c145664525819e09fcbd2451b9ab65d446744517873a21943d9885d10aa5d4228ac417269a5472086c79f29fe23ac400810d0ff513961d0967a89b737bc1ce8d88811b10e4046922689a73ac462e8d5b19d2208c6e044c9ae922bf2260cf0128ea37a223ec2ed0fb111ee23e847a897b5214b8e875e895f35fc12f8c7e88f311e46a5448ba74e4994745447d873e0e84695447b984a0e7461a44799b62336462688231cf10f3675883cd1ab511de33286ae850737c41ce8d8a826b19a4141813488eb19943594473aece5d94bb441c58f7207141ca4471923e0e84566446da2023fa2230c461238211c48dc446188ee11b48e9445d9d3e3acc2998e5688af3d442d7890c888353fc4c591fc88675e0415a43e587c60f9475343b187622d1220ec9f516050f5e6bf8d111dfe0c4c1eb42dd8e024e4416e86f28827540440c43e58822105473843e38826105472b40e381c64a921ebcd7f29ae31fa1dbd1eb0c710e3ea4486ff075a02ca1b6c5f52ac90d4e4a98b02860b0e8458943018ca60b7a0edc31f070a0a0c0ed42df8f1a553216bd4cb28863c12169c6772886105c73a42b181be214c25384f48253131406f87f302510a7e38880668253188c26440e78cd200ac06f80e70e6e12d4bfd40e781ce131406f927b0e6e12d4094429b84d2125212ac73710d1088630f977d09ee5e4425b86eb08cd07f63d587ad1ae1076e3c281350709071e3d587ad1ad1070e3d587ad1add06867848a5f1e0105a652f92631ce6510c20b8ea882c7285c51a8a770b56292a09ac4af272104a633486fa821b22aca2140fb8a2a48dc24940d9882e3aca058c4530cc63d9a047c533286501163c287370f76147c37d400186de01140004089a74e1692000c64f0001020e09a8225045604a2002c57508f5000600081f5000a0dbc99d836c800b00041b7836d000a020c08683eb03ee00e2041c1db000b00041b787a501060014908822d0b0a1b5404496330862023a044c36f06da00043d28083000a08b436a921105fe10c4005841d0aca146c483408380020dbc19e8337000a484404183eb03420aec38180b081070004002921106de0db43d2808329c20fba041c36f0daa10c423a808e800b18841b7800107de0db2000c36f0f4a0dbc1b6800514de294c06c8225045a0004a86847901f61b42000c00514de0364116822500021c3c1b6831d14a64d8404180fb14c9020e0418089243903ee18e81950915022604480b9018e5f7c27a40d992fe0012036c0e124c50016000806d01b204341b6800509ca0dbc1f580fb286e00e42ab80ef09e903860708afc81f70db4000806d06de03641f280fb021b4d148a8817881f70434544403f807e242206cc1db00db0014000836f06da01b40b180d9286e05a407d833d06721e141c784f5009a0e1422b86d32f1e4d7404e80de82d3145c16f40fb8da60dbc07d8051286e058c0b483f5248a) (ReplayFast.packedGroup 6 0xcd43eb8903137616c2481c27d066a13a43eb812d026655dc0b189028faf1f5c494c01710391f5ea448f6d0da610a43618ab116ee244c58944e984fa0cd4889827d05ee05740648501125213a400b87d7159924a613e82f702ba032409683351232005c42b8acd123f1e3c28549198192197436c948884fb09f419c4893802e040a3fec291186906e61c682150d9a0b4c2b2978d0ffa3ccc0dc42d38d9a0e3410a9575112639343f387ad11ca22bc48489131d660b4c7804893aaea1f74799810c910b22146c58d1b1d660c4c3c78800910b224c61a8ded1a5622146f74893af1a224a48ac5ab1a19244eaba889292233b342d58eac91b70bc47934835906a3002148ccb51bda373469583130f32194c1488f8a8aa7236c63d427d84fa0b141b7890d0aa6005c48048db91b63be22a9c36f04fa154c48287250d9250e2106c24904120834265490d84b224265fa8be70b562f82482c28f270d240e2d888038832200a480cb130207040c56648ff85d21f622f0c017100e2edc5c3978d0bc1154e13e82c50aa6193e32786cd06de0c2455a86c315625e3447f8de91b8232d46f68dcd1a5615bc18987990f5a549247fc38d2f1a23fc4388617037123fe3d68f2d05e223d61748c228c9f0dbc55a86c32b8a2ac41c68e4d0fce1eb432788e310e2211445387a92e3e3e2c60b455386de09f41628ab50aa6005c3a288572f1a23d247ec0170e8a2ad4ae2885711eb2ac43c78865116e23d447dc017196a37b46f8967d1bdd154e13e865d0dfe154c2b5c4b10ad61e8cc1348f78da63db22a9c27d058a0dbcaba8553162623d6c0a888e91cf16ac72e455384fa0b14361435f8bea0d7a1b1c01710ae0d8c2d68dcc86c7005c3e28ab116e22bf45ba836315990f3e42181b684fb0dbc1e7827d0aa6237639488d7002e2c4c00b95d3159a1ddc55848db9dea0d8c77948d78e0e1c9435786d10a9e1d8cb6492c3119f18ac3dd46af8e4a07743af96c9258603fca3386ae8e530b6400b8b130c172b34558810385d2040a2a9c3cf17d60dbc1e7827d0aa6005c2c4cacd071a142a2a9c6fd0e4a0b642a9860b0ec61b44499939b16ad09f61e7858904fa1ca4463c5b10d271c14363964b0d25040e57e8ae502062dd2394c589079e1804a8c427d8e0a0dbc39285450cba3db4a44890b227e48cc3948763293609f4961923f004e05340b2458985ee0f3c2c4836f09d22b341d887d68a1707f45ae8b3516a62bf45b88ae516ea2fbc25187970a1522ee66485ad19ed1d9e38285590d8e1d9c98a964b25865ef49a347d7962607f42f0877785d2223a2f0cbff17c22e6c5d5825f0f1e1dda2c4c36f002e0bdc274c725227e242c32e87050dd620c40ba8687290248d439443cf86de178427483cf0b11185e10d8acc82e707f46eb8de9176e30d465a8ded1b9a34ac2b9878d02e5162658995d303fa2ad45b6878d0f661f5c5b88ab115fa5c7c57243cf89d207f42f0836f156a0e345bb8589076221c41e783b1071a07f40e781d712661e921e7cbb7186a32d46f68dcd1a560f3c0b9c21b02e516261b784e90bc20e342808ab525fe1ff2274c36f156a1f7427486170b1113a63ee836f156a22ec27488bd838617aca7f44e98f162ad43cf88eb09d21ec420e886489d31e7c479886311e21f5455a84e90b0a53fc3d587ad183913a627491f703ae14ac7cd48bb86de1784452cab50eeb1f7428081c78f3e53fc47587ab0eea1eb40e388ab1a9e54746a145e186de178437288a396ee2c4c450d5b1113f2ac4449c2f1111f2d1457e8ae50f1e5d2a42fcd0118de293477246e58fba56c4372483597fe2fec5c38bab00d620d242ac7dd2aea1b9655a861729fd178619d821506de2ad417b85e1002e099c5898b7710be215c1d8878f11ca1ecc462885508f22dc4b348b748bc30cec17b865d0dfe1e8c1b08788895336fc2d78dca880705843228494831733e42f040e585d651ca067c60f280e03940678711031612a4506840281cb0394372954e81cb17d430780e507761efa445c88b18f5223638a86570381142e32b853e81a30bac00f40cf819e03441dd850a91172fd477a8d7b110b0bac41a488183fa3b1c76e85731a1a3bd46bd8ef30f320c4ca92487f8f561eb45d145458cba0b642a284cb0e52520243ece9f082e39ba0c3c3c3030d21ee9d38474839b4e4ca9081cd23dd11f67808c7f095e37a46bf847d1a2121de061896880c71cd40434057aa0e553c02b873500c50ffe331873526be1adc1ff85828e9f1cd4b80972f0f7a09b43a7423fa7ae08fa438cc7f10761302437c7bd25da1ac242cc64b1edd08fe30785f5047e5f943df4509863e3d8473e80d1220214220d0c8e30342229c16b885890d302cc19d48599afe3bf463f88591dfd217e7738d7118e23ba442cc2ed1069215e6ad8ce91b82317475983cd08f920066c58c89141e3becb598f088f8b37a43e294b30fa11e066ad88011b811c063eb878081671c042ff87870f0a0c8c0ed80b3014212c4b15483d871a1d14bc68d5b19d237041e6877690771f846f447198e322c4a41ccd5b104f35ec2db8d3e8ffb07f447288af0ff9208636c8686900331747538eb32e8a3ac20dcc38d156a23944578801071a2ad447288af10421ecc42a81b928862dc20dccd1103721f1a410cd85288635fa40ecb4516a616ac5b348099aca))) (q (ReplayFast.packedGroup 6 0x29402f801716da2c4c5588acd0a2a0ba410d801f15f9017e0678185014a003c18486cd00be030c0b98acd0e522dda061c0a5019e0614452405f814a033c00786cd06120c840c282bd0dae0c8c0c88ab50f0e271c197838d0eea14040b981fd16ee2db456682ed0992073c27291072866448c8aa90ab01d2141c10c805f024d029606783230642030c0008179100a0dac094832f04620abc26283b9077605d417b87c903b611c406080a5056105d606180cf02f200044028175031613a4268818b818605e40678129065e13141aa833322ad05d609480cf065e0ccc0618179098a24841dd83b906460abc00087850dfe1e8c073890b0f6e12dc3dc860102f209340ce4129819e0c8c0618001064205e41b588050f0e1e140c586870f6a1c2c0ba86c328420cc42ef84bb025207c403a858c82eb030c1b780cf0646030c000817906420dac3c286870f6a13141dc803c8187033c0ba8085042a08c417b80c3002e231c1c740c3af0a076a042c70b06460c843c287870d061a1c217842708520eb41c292650da60214061929727aa150a0bac0cf02ea083400b88fd0b6224ec402438f910a20d2106c20d02ea033c1918785001e5e1437f87a3055e12dc180c855114508360ba80cf0316083213ed0f10b6108362f080170373040c2c0418b86460c843c28787001e3db4a44838f085a1b4a0bac0cf030a1b9c0ba80cf065e08540c2800f0dfe1edc2f385d10bce1f740c581b90b5e08345bf41b9841a2df20c5c7dd06122ad41804175819e05d40c286e682eb1e1437f83f72911033e13e81750316000419b80510372033c066820719f21a44185c2330b06497a131c2670615081e2a28692819f06e40c5817504fa0cdc028821502f2033caba826312f608cc10384cb09a203843a2838d11ca22bc3f1854da8861ea2268d5750fba01eca6f861c84c70144000812d0a9906e613e817503160cdc0288215019e06e4131838d12f608cc10384d101c25e3433796310e8a0a0447c8a5f117e1f42337c38d03fa22044718911114e510c3f144d180a208cc10386cd12f61f742689631121a066c40c807b0c3a1d5c3d6839f062e53fa268c207000213449979391074f1374b6c84d70925098e0dc827d02ea062c19b821502f2033c3e4826309a224342df8281025a222c1b989110fae0e9a268c2672b621f74185c07b06821872131c7c9066e014432e811109a106e60ba818b066e000413e81b90d221b3445c8a8102b601d418583ea8373033c0c5817504fa0cdc028821504c6177c0dc890d0b7e0a0444589110fae240a2efc6010f6e1bfc274cab111a60a067688ef90b563ac2131c0cf0d8506e619b822902f2197427f418b89d209f40ba80cf04c606e41408565121a062c4494565871a37a45db8d2b1b821eb43fe418b8dfa1c94099818b066d0a0600b82812aea2ad40cd861d0f5a19ba0dcc4e9156a033c0ba81b9066d13a613180cf02ea09f42b284e88b03005c7264565826604b40b184190b6243c42a6c229100513a6274854d0aca17840818ded186a37c42b5c7d71bdd1596385865d0ad515362748e4d09d22ac448985be81031bfc1248625010113a600b865d0dfe15ac3ee8ab52aea1b14184890d29fe1eb479388db11e9098e06784e904c6237228ac01716e913a6067827d0242098c2748565103913a6ad88ab50a2a104c40e4263819e09f4099812d04c624a4268c70b2f0a1aaa131c0cf103a2154067c17509d2098c0008179066e33e426885f50d1e033a268c4e902ea098c19b869119f205e413e925709a1098e16284e904fa04cc1c6877712f608cc103854d17d6132c131454d84fa13a436685df0b0217ec2a645df920a1e94a0280168a9b24cc2a6815b0bbe191a482cab50eea1e923bbc175066d1ca6176917289d305d413e84e902f20cdc0288229000204b40fa80a912ce200c2c683b907761baeb0697bc89d30bdc27482c50dcf005c566891f168913a637f940709d117465668ab10eee2c4a274c27d0dfe04b4bc281330d550c06180879f11d2210c27494ff11b61ec2274cc3318463204b8f8c1486032ad4180890b0e2653fc07281c286031e7c475883704ba58dc0e194fe85232df42d78b7e841b179c55a879f11e21f54148890b0e261ba4b33820c85231e7c47588370bce2ad412e86e9119208363d894fe82eb09f419a84e902ea444c19a815f026604b4106881d002e06fc372420d8dd624343738acd0b621bac48685812aea2ad41488905041a50e4b6c84b70ba222e4418849515020c0416a883e860355d45b6821b15fa1eb439483011e2d1ca688290ff04a63daa148c38d107a1d143e3889305211b9e00b93850dfa1c9411e86f504ba1b1403d82e90dcd1baeaba838d156a0c2436686eb1c9a1f9c4848b770f5a0bc456688710436441a375c7dd0c6a53fa2c0c729125505d6274827d066a444c0ba450b882e39721b1cc17190630947bd88b72cf905d60ae815f026604b4064838d06c616040ba8263802e142c5664175a70a1bf43928905047a098c37a96d90dd61b44418855902ea12521b1c92b280a24cc1b1800a92572ad4280877516ee05cc56682ed111d13a613e8335222613a2481cc17190631ec4468c4c91a72ddc456cb710cae1c543eb8c1718f6070462647d785d61c543a388d111a623044568ed72cfa327a274c4e904fa) (q (ReplayFast.packedGroup 6 0x6ca058c60f193607dc18a40af8332226c2c285eb0f2a0392017c01f0002003c39a972f0f7a00bc1d9800106de01d40f880ae814b242c89f86bd04125f42017c7350cc602c200fc00f014a2a24424872b051e5e4c0ea92ed2bd210041e482d5003e144c2f085b10d82562430387650d621ad427c955b24621e0c7658cf92549007e4248a8903aa0f2416a828f2bd2005cbc984010e562db45588b75003e1b04ad0401f801600bc3fa821b05d2007c6b285ad1ab5029600780a503ea09dc0dc85e084ef029400781f50cc61cd432588590d6e08bc35e844f0902114c11a8cff121a2ddc1848acd05d609dc3d68f291ab660046a54277871a2b34175978d156a23944389433115e1174a938249882e2cd211ac6632f960af413b9713004e160a0facab5002e198c39a81f519fe55d431a8412845f171c36a41f59d8a2434ad8878b103201ec30e86c505d65d2a052c00f058a029400b8ab116ee0ec442b81f50f1e1c4c3de83a3045e30d417884c8845f1d14a3a8b1283eb005c42b878f15620ec40fa8c35182e309417883a5099107d600b88570f1e0ec43a2818b89ca2c4a052c6630e6a192c42c80a50d6e1af42e341858caa086c16f40b188a6147ca5f86b6814b5cbc30d87352a9e1ef4331886f0c960f2436a86b705b6113c058406197aa2fb45fc8bff00c22f82007c0a5001e2072066c971046a59f2052c00f0d85017ea84959d2cf9003e00780cd014a003c00b81f50492062c00780a503ea092400b8745030a3d945a28b67045e1f8c02f85ab1ac908be00780a503ea09244638185802e08bc3f38185074a3932117c22f0b61092600b921113622d14ada82b10a2a09245b68ae501c62cd416682d316e10b3620b86551b0a35946b8823b28564b7445485911e75092600b80e32b6a2d1415885150e1208b4abb84bf045e092445d8b35059a0b4c76685ad1c890b4e3c786571ef62114b8f8b12859b36146b28d711a7e08ec2518411087e44d4a3f913a8563005c55841f5814a005c07187450e32003c0fa978d04c60ac41c681cf10ca22dc46888fb059a345468c8d1b05e2140a166c0172f1a1d1438c820d15f90ac600b87192f1a098c386822d031609c600b978d0e8a1c6457e87f704db219447c885d116e4b9cba888fa84cb538414a8133025a1284c12837284c7038c3a28bff17f62e6c5d58be717c2195c189856f0f1e48820fac0a5001e4844162801700b6038c3a28719168a56d43c782630a2a2dc4572871903ea0c4c11d865710361c545bb41f583ea3612131c01717fe2fec5cd831b1755086677f8f011de63bf4688888d1ce108363c6886511c6211442e88b7114e23ec1a182d683eb362c342967c839f073c6bf41df84923dfcb9941db84762dc20e7ceff1e023bf4688883b04c9067632a868d059906466748d15051a33620c2cb6d121a2d140b484170f5250ac1e788a882d3239c73740a5801e02940b48184831705cc67441858e06501c40e404597f2011477e4169801e029438194070d8502960528169103905ce48a8cf682d3029436140f78e06019c067c22d304e522200cd4e1045a1974a448f6d00321b4c138836b085a109409684c2814b003c05280cd846e02a2052c0cd014a003c38187b70bce50140678b4516da038cada81fd071a03dc68a8cb506b6336207bc1fd06262cd420b92bb0ca62dc2067c0cd0e3207f4052838d001e1c0c3db85e7280a36146bf8d5b051a352a066c00f019e0332054c00103ea02a41b7896707720eec17c824d0c321932073c5712d01033e11b80cf0002077c1b7807500e6039c1c240cf846e000438181df01520dbc4b3911300ea01cc1f9833905461cdc09685c4819b0294a0284570ee9030e3c286db04da132a052c00f280a08b432e801904da09c4052800106de27ca052c22d1eda5224a7080a506461b6c05ac36b0da502961169429066e04b40ae891880bf0c4c5ae8ab116262d4c5b885730e025c7a022c94b1bd1003e067878706220c8c052805f0002011400780c3071a02d45588b6d01c6033456640e381c633dc3cb8d1481c71e643cd8ecc819b56d41338b750caa1f3c4548f8b16e1030e00085f7019a4a4495286cd09be5b6426c8492816b1f74067805f01860114052800101ee003e1908785001e0b7499786cd074d0116061805f02f202940678787138e061402280e306de13140b983b90d9a242405a971b2556443205ac38d0e8a5714070821502d22db2022c185014a16240c280c300be05e400080a5019e1e1c4e38321001e0af4366804512120dbc05a418581861b0a0bad633121905ce26283bb273a1df406f40e38186017c0bc8001014a033c19183210f0a1e1c00794e701c61b34b6c84b7005a0dbc03986e100a6125a07bd5b104c502d637080df016a0ccc88680f72e3504a660b8c830f320d8a061c05f02f204a426283b907760dec061412986de017a061c9670dd6077a05ac3230f0e0cf405a869119e64eaa02fc0c3024e017c5f580cf030a030c052801716ee0ec43b740c380be029406783210f0a003c09a82dd096212ac15e8f67071a1c4c06195b10dca07f40b98b7709ca2b32061d40500bf017c0618127802e24042f040c380be2ad405280cf0f0e271c00783090d9a030c327812705a65c6c48441278c9e1b3455a87dd2aea3ccca7f40c380be033c007830080bf) (ReplayFast.packedGroup 6 0x201caba8601209a1dfc058409180021bfc32e87b70c0215e430f87890f7e0c84191811b04420dac1189488811f4e4c00c94e12f2500669c983bb120e0b8c000824d07ba0fba004c00f0032024404b809116ee003c00c808f2a52024400b8735120e0022047c0910032003c04780978206025a047c0910032003c0478097802e2dda047c65b0e6a192c89f808f0d6d02460488b13012e0244084978d113d025e0488b13012e02440078019019e07b2081c6630e6a192cbab40cf8e32241c0e687130e6a016c1c6826716da219447c88d1117e2dd4a08933307a5025e0488097162502be1758c34812f024405780cf05e2025c081978d111d040e38c800f272607341d183b1242204f204bc0cf05e20244057874500321c6400780972b8a040c113870d045a0edc3a5943311a223643c7884d10c6146a04bc0190e32003c9c983a300b6025c09ec745245a1e3c42b41098bc6003a067c091156102be00c8091001e1cd44838749121609745589615285a20e417887d88123006400780170cc61cd4483864b0d6e5d5c333890b227e09740478c55012202bc1d19615285a0bc43ca95090fb223ccbc3886307a21ebcbcf84410a6e2bca057c45b0e6a205c331850f0b321e2423382310fe5024600b87350c96199c4838091175a16f45da40918e6a241c3a4890b04ba02445c985bd171102463ca879f11d621348fa8ba50b7a2e7a047c45b0e6a3d6a00cc0af16ee02bc38c8091001e006439382652f1a023c6f48d2b1bda32d45db878d0f5a194c3cc83132442083462a8dd70ae23702047c00f015e024400c87272f1a09943878719011e1d1457e8ab1039e1e345ba88e5032e297c38a821504da3452047c00f00321c9c0578c55114100660578b13015e1c64048800f019e0bc4084870d045a006438f87452b8a09c46748cd91a1a1e3c047410985e204240a495c50e322d9c0fe8b6d166a14ccb584109a7260e8c02d838d0991033e55880af8122003c3c58017015e042409e872718aa033c09f8deb196634a46f38dd51b7e1e44ac18653070504fe43387950f3e23a442185752e3e2dba09ec0af001e47f409e83df0ce2540409f8d12827b47f40e6838b1179042655780af802e003c08480af027a31543d895cb12ee1e54a7f8b090b723d4209ec0af0212005c00c813d0f5a107a09ed5c3027a08743c588e311da5424ac18cae815f02bc08480170122003c17881d118aa033c36695b1031606cc072418b8f561eb47968c951f0a062a0e8c109001e55d40d980e5029218320d9c2cb1ea10066048800f029200620c5c7ab0f5a3c7c11d8d6a815f2a740848017001e062c0d98c552b6202ba0d9c00f029204241ed8017012200640d941098122005c381878b001e163c3168907272618540e692110f6e1ce499f818f0032179c05e81af03a21b3418686bf1eb206cc08487b1027a08746568ca3194a0a34657413d8f2a53fc58688cb10e655847a8410985e2416c8c590ab230a04242e18609127a04f20d9ca9d0f16062c0d98b97171a2e445ca8b8b0f560a320c5c39d15350246048801716ee024400b8ab1031637b42b58c348317024400b860a8123062c5bb818b162602440c58ab1001e07d462a8acd05d6574c44741f5831602445588309156a57140fa8d2b1bda378461a8cb51b621eb411d82eb0a6650cc3c68f19010237a20fac091031607b64898ab08317003c0a48091156a18e2072c78b11c623b4309879e815f02bc3d680b1aa024c82057d78717461eac2ec409181222ddc00781cd168a1e3c0fe83b1120e1c4c0c58acc8123003c0e68ab501221eb4072852b016202443d6878b120e1c4c0e68ab5015e53aa072c61511061932058c5eb071653fa048d393074602446c18c23175234a4ac193012c5902460e69789120e1c4c55a80b10f561ec46b58ba301223252058c78b11c623b405895091806322c17488d481631e2c5bc84e5173900be38480bf05f60b6c35f82b709d61d8a007c02f001e2072054c50b1d11007e75e8edd0b563a52007c01f001e484407280a92a0e183c11f83150002156c05840a9803e00bc0fb87190152003c07281ed03ea2d740f78b4483ef00bc007801f2422039404b838d03ee07d2054d211142602a20fbc05b0e8a238c4538b4516ea5de459a41f5801e007c0729211012e00bc5b64097ae621c34116813b209a2494a2382ef057210cc04b87da838f2d742f68b34805f00bc36141798e6a08bc3129532805f003c00f802f02f202a20d9c795038d05e6493892282771af4b9840e5a422198c38187352e5e607ca0387bd05920c92017c74f002d007e007801f000205e40178a8910921cac36081d505f900be00f8179001e00bc07281b301c25e340fb81f5071a05e41b78277098a1c4c1d183d705a6322468d8d8b02763c22169c7450563219446882b0859b0e343a28bff17362eac5f38be117f219541898c7283ef03940d9978d005e1d1407081f70fc62ac4140818518ba0af663285ab18f50ac638988b10e8e07c47ce41f7803e003c0bc80010cb61af40dc8789048a495c1b783388367007c0bc8001001e06cc1b784c5077609dc0fb88b084ef0dbc26283bb00021eec31183b303ef01d40f88f5c83eb000432d81b90f12129488941b990da1af443541b381ca00bcad88267103201ec30e879506810396007801f02f2))))) (q (q (q (ReplayFast.packedGroup 6 0x3e2c3a382e70b0e06d40748217011625ac094850725d61bb2017c6cd001204c47ff81e9005e24cc21a800b09e213b42e789b3289e02b2040c009026201242ff93ad008207f413282f708f658bc0408df11bda32d45db8c351b8208ec17587d70f1e37bc47288691052029a040c26502620c2409a812302160bc4040878f1e5633a442b86252be50206178847b0f2623e447281d710861f5421a874701161c4c38a86ed04ba242c07b4049808207f404080491bda375c6958cb51b6237a4329879906261e346e0857101210126040804103fa0374aeb8049026e39ec7598f01082e04fa09bc38d05e2025c0a4839d1a9636146bd8d7f082e04da0a4c38d012e48b43f08191074a352c1468d8480930e340248bf8827f0a0c78380eb1e0104de299893f2855037600481310bfa07a4a5c802f035a069c196809f26a6130c0148504810301040048131027e11ec18481fd01ba575c09b8df11bda378465a8bb71b6230d411d853305d61f5ca198def01023c6209bc0dd001204c409f8041026d04fe3869429045a275c3c282be826f575c0fe847b026a048c0858127024a1e3c47c86fb10861c5407bc0f71b11042e6c28d151d5a042c64141359b16346c6008a0f1e0e3224b169295036d049e37f865d08f6575c0fe81250f1e1e4c47c86fb03ae22549738713227e1bd424f825d0dda446c04585712cae1732092cd5b19d2317422e83a52d25048e5cd8bab17c22e1c085c3a501cf1e3ca3a40dd8012036e2fe802f05a102ce352817880fb04c42ff93ad0646041405940418012005c9c68017001204c402086630e6a192c35b92372a2a0d3cc0f82db07921ed403e4041824e036c06e963f0c1a1e2c3cf88eb11d2210c6ec81230082039c2dc8dbb1a4232946da81252b32194c11d8313081a106c10b8f7b0692042c4de85731f01039e6518dab1b4a368468f831301cd01066ed8041024903763068e5f01ca0e742ba80dd0f2a1e7c47588ab026e04fc178898b134616e4c048417026904fe5d085b9174904de1ce81a91aa504d66ba942b1ae5036e0048131002e04d40938e5f01b61ec410280e481b700240988017026a0c240938e5f010204dc10280e50f561eb40e18c1d2d1a35ac06d8c94826f267443f80e4826b08b44eb88f6824f005c0048fff280a00bc381832c81bf1cac06f40f79a325c7c78240e19a225c7c77e40cb9bde2edc0c28c3481775a949ae40979ab65d2c674408f8db6032c3dd404997f62eac5ea8be100730e74146402fa72621dc8f7400f93e61b4c05d4009801e002401c8149005d00e6bb6977700720dbc05e877c805f002400781390092005c04b8a8910921cac23f86290792023cac4800b16ce00bc2db883c805f00bc92540df8516158a04bc009001e04e402480172ba61c645a2878f0a2a2d7457e8b7115ca15c418d408f8012003c09c80490c023d7c093406dadca340a024c0090db62d5c02482db2bd1012600486fd0db62d5c392804905aa0b6c48581dd0ec6153c368405fae3e211c0084053841e0bba024c2d90db62d5c392802f1ebd002600780090002014c22a80e10092531449d4049801e0024000805308aa03840248f572b620dbca94838d09ce131406f83a30776154403a81f1041612541f5816b103e1024215842305ca0be409b83b5070a1cd48898267042a017c03683d680bf1cd413395b100be15d443a94d31a1e297c68b405f8e260ac478a887880a7003c0048001009208dc00c808f06de077c26283a307760ee41be80530d9a017c5bb886716de2144557405f8d9a0e340c7858f012e017c5a28ae50f5a1b341898b5d15622d9c5b88b6d0ae208ec3cc86531ef6206c84f91452576211445b871b0e3a05c429c834d2fc61a5a02fc6cd00be0ea407b88512afd03de2dc8aa880bf1b3402f4097812e08dc6c28bab193e35ec11d91450c5e18ec8a390cb03e2143204bc09701ba16e4afe4097974235544288c9080a70124004800f046e0dbc26283b900020eec1be808f0e1610a404b8053193a08c41f6865f2d1e0ff425392c1016301d424a408f98aa02c202fd5b12c761e7cb1d87ad11d22b5c4218aa3167e023ca7f40538012000402484290f92003c11b80190cba03dca44813504620e1435240498012003c02f80530091046e45c931b0675014e000845501c2139c1b786e11eae18043db8053002600944e9862108724c9c24a878722260ce4156815b2e31014e00084551eae139c1b786e1098a037c03a81f1041612541f5881f00a60bfc1da8735053d038630a801913a6169a048c417257501260078009046e017c366801900020dbc04882550c4e0d2c42987bb26f6124c024849a81231b8406f807503e21274aa288b902d9023e11d81b706f2427a02fc0090002003c0478097061e08dc04880b10c02413402f8b77019e038468a8d190fae305a070c0cf023603843a295c5115a3ac473c8c870f1e14ccb1c411b9df23bd47378edd0213128c06640cf8e8a2fec5cd8bab17fe2f845f686a9170e1e6432b878f0ae214fa02fc009001e000404b830f046e023c04880b10c02413402f83df10ea219c3d39500812f0c84114911280bf003c004808f046e02440588601012e413406787ff121e017c567839f1565033e133957501c902c62bc861f2efa1efc171873f06961484ba34097801e002404782370122) (q (ReplayFast.packedGroup 6 0x1b3448685b101ba1a4498d8a8100e6010c9ae8161035903760988e672c363e0c76581610ee5033e0048131007207a438b8c9b22f25cac7334091801200e406d80910166033a06dc5f903025942067c65d0dfe002401c85f9287204c450d9635029a583c06196ab227e021c157824f085a5222061c7390e6e0352059c32102ed029e112822b065e13fa04bc0390e063522048c6ff0e6a607c052925d047100e600480392cee04c40f3942100820c84b529445264608ca047cbe118ba3ac41cf818480932eac0248c24810333a47598ead02123ac2036c8c110ca1e3c3b48eb1079a1b7a02fcc891206321a024cd8b1b0a1f5c6c440458d4a0cea020d6770262079c1b7942106460fac1f380ed009a0aaa01cc00900824da402280491ebe1c243e685e70102005c01c8a891092144c0ea976d0792031405f82d501bd00e6133838d007237b46eb8d2b196a36c46f48dc10ca615c43cc8313012100e6133838d00da023c1ce8097007239dc66c8865108a5c7a01cc39d00be00e468a8f050a2e08543b5405f873a33a474a805f1d59025e1ce94cf01c1023e6a58d5b1ae235fc0f78d888103010400493690e4a023c5ab406d83fa0e345fd8b9b17562f845f68bf90ca61e64189839d25dd0126022800900824da4036801700922a24424807d0c060e8caeb838d0f8e02046eb8d2b1b62370461a8def0ae2128c1304081abae0e3423d826710ca23e442e92e709a611e406e962d18e251946434049801201049b4806d002e0204aeb847b008a01246f68dd71a5636c46f48c351bde128c04b4049abae11ec05380490f1a35fc68884af11fe31fa024c47b04ce1f1c43288e311ca23e442288a7118a4b9c07b84790ef602cc4118048816736147c58c24814f575c5fd8bab17f22e1c3548bff012f1e34a6c4081801201049b48139065901b6004804126d20b62022c041001204c43828045285208b419080c312720ebc15a82fb0ea61b72022c009008211fc9b482d9002e099c0228ded1bae34ac65a8db11b8230d46f786570ae2128c3cc878f0a7d0116020870500124da47ff82d92af211fc00b9519019e179c147808108f6099c43288f9108a4b9c07b84d308f20114024882304be01b468a40818f1e3a5472b8eb1079a128c791404999065c7c60b404584ce30940409594808300240988041008a012403e80b30bfe4eb406d80a3288a04140d581d72c5e00540148323023a05bc0c984c30f12198caa495af264e03ac0538e4d2c5e0e340fe82f1012e57841ce8808814f029c5db40db8012012403e804103fa11ec1c680db2c5e1f1c43288f910ba4b9c26980dd0246040c61a81851bdd048e6c58d1b06262002081c47b05e203a400d8185182e0e9409e401b80363462074cc25030a362206ecb9b17562edc5c3882317fd02ce0048045009201f402095d70166040c06e80e91be2375c6d88de91bc237046f785330946105c26789872ef103a6aeb80e905063c0406c872e81d30bc4074839d09b6352c6bd8d5b1afe14cc49f977881d30bc41c695d703fa03a4aeb838d03fa219442e809707b2048c0408d4a82470e3404b97490fc20e943f440dd8cc61c0c06e4103871a07f46008bab176e2f545f08bf517f20e7420b890d119a040c35440eb83fa362c68d8eeb05063c047848ed306261e3432a921681d30bc4074883b245903a6c1194331cf214cc77c40cb98022f545fa8bed17ce5e8c5ff40b380820024024807d2bae07f423d838d01b61f1c0658041009207f4004804500fa575c23d838d11ca231406d88f925ce11e43bd84d310ca2174059879301020c4c1d2885b1001036e02480450cc61cd43258f6f02061adc36a844f08a608d2059cb9b175624345c3882302062ffa03ec1310bfa07a48bc81a702fa0c8c19d935319f10126022804103fa002409880492a520bdc14a962f08f601f46f88bb71bc237046cf8c350f1e14dcb1c407d8012010402280492a520bdc09882950bfe01f4b1781fd10ae1e3c3c981d70aaa10d203ec009026201242ff93ad052a0114a94865b00fa21a432580b31edd012600480450082036caeb80491be22edc6f08dc10f1e03a409d87ee81d336c429981fd08f658e461a404980820024022865b01b6575c0fe804902761c3411680dd097e03a40758efb1d6616dc72540eb8ac20edc178874b0faa03ac3c78f371d2a395c2518eb081d7575c0fe88e5012e0e7441340e997362eac5f0878f0a2d037639a864b303e48dc35b4049808211ec00480db2bae07f40248c01141e3acc644878f2b810126020800901b6575c0fe813102460bc402440818f1e35ec6b88d890ae218c4912404988f6575c0fe8125024e1e3c09e86fb11f250cc3c981b5059e4b9c074850708f214cc53a8a712589011602081fd001204c402485ff010200bc0228ded1bae34ac65a8de91bc2194c18987990f1a17a46e0857111c24aeca92889d08120b8423d4045ac5e01141c68d8b1a3630047758f071d663c04b8f87990ae2194c7bd8844808b0e3409885ff275a07f404580a3288a04140d581d7002a00a40b784c3042a029c178804501ba3614ba58d1481bb0bc4329944305be22cc1ce882b23da327a022cd7f008a3442053cb9b17560e74425408b871a1b34184847b10e2048c085879311ca0bc432980eb03ae22bc3ea900f012e48b4a1982df086a) (ReplayFast.packedGroup 6 0x358c863855f0ebe29140488767227e4974019cb2715ca00cc5b8402fa8460c7c017927100be0e54bd2807d07820dfc900808a80bf508c18f9271268a080c937827f0a4a00ec05f87330e0a1d9c99287630c8a017a017c02f287100ce11d8032812f58b4566408f80920004a1182152d8e00349a280170fba50e437e8725010209e4300802f05ca5b246b190c72936157c02f875f0746291404780910ece55a2048c69105361b42047c79f11e223cc414886307a2095c097823b0ff501260248ab0811710ec033c6790f110126000800d002e1f74a1c87250c0200bc040806700910206485807c80cf0b94b63942304f2431ca4d879f11e6218c02f83a32e6a2a5a02fcf61022a0592017c7250dfa07743b186890a96156431f85f106ce20c2006c001063e0c2401789e104ba00345588b1300be085419a8305038e3cbc7928f270f6648544158c8323da305a02fc001005e0c7c4f0800d15620c140e3820906120044293803904ea3cbc01a878f2c0a48b41d18508806b3a540408e56802304cc096934504f60104016400d863e2784104825d015604cc0968309268a005c13d802d006a010419a8011225e45cc006963305820fd40ad848d02a2467486c91a50d72418a008c501042a1f7418486d308d200443ee878b0f3e23ac47888371052017c8fc885f0f56219202fc2f111923f8c3ef825a80834d140968133047a499c0af8ecb0d9a1b4c37f84250d0d00d69a2801704f600b43ee825d0092066401a805f042a010202fc3091eda15a4374829100be53fa01ac7dd002e1b34369842529120854a6e883705222324557402f8612000418f9423042a3dfc0178067006a005c0e39605156200e4042cf2f060a013c12e8083872a0e8c795922c8073005c6f680391be1019e017800128463dfc10a830900ce071c558807d04ba013a03ec31f07365e9401d4067842a1f74184850100ce04343d58f2d0eda31a41748dd080e73c7c79682531e1d019e184850100921ba4086829100bf0bb47964035806a1bfc0334035805e1bfc32e868100020c7c9a2805f28360d8436c83990de6047439b839708420f0c3dc803480bf000432e831f0f11013e589804f1912346c78382e90476448a027c30505e23cb48918f2b242a076c60b401189521e2c3cf88eb11da20dc1a99637185a00446144041808201265d885af175d01063cf86e911d620dc4648290805f0004a11831f0d9a19e41148789005e14949009270805f00049a2831f0d9a2a2ca1182290cf21e2402096c70cfe19f4369802f00cd010e17883d110ba218441b87d51192504a018c6052fe900be017803102c90106a2896bb072d00e66f78cb5019a36c46f784a31bad00d6126864c806301d4248846d0c9a030c30c890b04f20352017c1e303e6100c91b84cc80370e5c004c5d30f7d0006004803900624da400d861f18aa00bcb3b8001008500be0048039009e006e004803126d200e401781312c6a286c000801b010651140a68035044a08ac241802d014e15fc0b340018262286c000967703ce15fcb52838480370104004803126d2012410a805f00fa24341c6801708f61d1442b847d024601cc2f7886514be03a442e801b1bdd01ce63d8ef901a235ea02fc009007204c450d9635005e00c4a94865b094a28ac3c44049801200c401c802f1cce1c5c2d88131143615fc1c280a100e627c2017c03100723d940188039001204c401781e706de50843e480ba805f0024020803126d2017c10a8085005e005c3e2878d009220d423d87450f0215940d085ef0aa5021600493230061017e02080170e8a002401c813100624da47338717010a159442b8049026a022c2f7855317e9014e92f93ae80871e1c3dd95ff27ba1efa020c031037e00e2018c03100720024020804e8063002402080390262286c2fc80311ebe010c041805f011e16c4048809700a6089411584f7005a120c2279714812f002402080390bf200c47af804300be023c04885b1026258d4041814d1436583c0298225045613dc0168483089e029c0ec848f000e101c35b84b30e7a0352029c009007217e40989635008200c4041814d2c1e3d7c021805f011e02442d88a1b1cce1e1c3c2832100a60c3416a898e80a73eac02986230566035404f873d131e00b422797368123005c48696d30fce1d141c680e31c9a073c1ce820d0321023e0048041026200e42fc81e90e2e45e49a98e66810704c450d85f900520c8c0c080832c8204aa02fc0090082025c01840438012010401881310e1a275c7ff85b0806300e400481312c6a036c0a680cf0086005c3a2847b0062017c047884915121cac1d192ed07920b5404887650c7a1ad4243816503ae037e1c696d324723932048c08f00be1b042d8408f802e2434b69838d0f8e11ec3a285650fce23e40c888432e3e1ea202fc0172da60e343e3847b0e8a1f9c1668e4d0f66023c4318103024500c60678043007200240988a1b0bf254640598031012216c2018c0172da611ec13180172da6017c00b847b0e8a215c3c7812311f2239442188b50faa23ec01880f6812306e44368a28806300c40854043819e00e400481312c6a036c0a68a1b0bf250e4048838d2c1e030c021866310b2192c35b86d5091205940eb80df2da61f9c3d687931c99037e102861d0d8a605c40c40dd8bae1eea021c3090262))) (q (ReplayFast.packedGroup 6 0xde000800d00361c3c90782650d9a508c115831f268a09cca0b81412f4a02040b783c10ca219a40248037121a019c38782150812020c41280910e1e027427080c30ded024615b82e504ae076c57240839156225c33a8ef31d924c3477040378e1e01243668215006e1024033c5b106fa124a024d6d9009100de3ee879f11d622ac33a819a80370004a11800d003601f43668691040625ec0198055008e5014018ca810b61006e18480012846003418f82f70e1608a4ad88037002e5734b02830502de006c01880670d022434797808307221bba033d42304520c7c01d806681035e943e540319b9a375c6e080311bc100de006865d006e5e3c36980010cba2a2ca11831f0f120204900911107861efa040d345063e0e6c1cb827907860df401e8029010244fc25596d901620d4201ec22909160abc01e881481035f1c01ec0b1018500de00682f7003710a42d8400d80020c7c9a2800d012200dc4f0826b00363d7c42480811511006e000831f001a024401b89e104124d14049801b10f60bca00dc0370126014410a8001001a024418f808f13c209ac1048155002e4d1436a812d05e6120c9d386b70e261cec02e803d110e006c06a87b92e4d024e000800d0122055400b831f006e023c19588c313c209ac104934524ce057c0968133005a120c9d386b30d6e1b54389873b092a14ac732883f05761ed428e82810fc62ddc32a801f017e29b2047c70d045a196c0888820806f00040068091063e4d1401b8f5f10922a2475a8081910e02843004037800200340488155002e0c7ca149423045608944cc8287268a02b405380370c0216c414087e3010249b42278453005a023c3588783028618ac00f80bf237a478c43e86050151023e9d8811d07360aa43db4081802e085435a871300b900de0539423063e4d149eb88870732035406b8037049a01d44094037ab6a085400581bd260e405c0408ff1006e024c04740ad800200340488155002e0c7ca149423045608540e393450daa56d405380ad05021f8c00f94cb0caa22a444a88bf017e56b4371405d85021f8c00f805d017f128c59a40bb8a5a532a056d3d7110e0e6406a824d03e601d40b2849502321a72053c31f268a253c08d83f906e102460068091013f000418f89e104124d14096813309061e2492b802b274e3ce4293405f80020c7c9a284010cb6017c3c48945144252242934091801a0004a11809108fe2124544872b1d6a01f40fd926e81230004034c31f00be33e4348807d040601a4019c31f00665732034c6630445017e0008999063e196c114878900761cd47b780a502f100eeae6852524010036000831f268a0034406803b13c204b4195820904e600b400b805f1ebe1c2430080691186029c368800b097a06f48dc84470122027c8de95a50e824f42053c9e104d615642368e7d072e0284b93864d01aa056c225849481431c243dc82f480d31c24096880d063e08b43ad882080bf00ec0068001063e278413980172b6a071c195880d268a04b4016826b0242017c030803500d208641408eb702d101a636693450a120f0c03487a5049a124c24e844b00ea035204fca952efe4a647654069863e230a02fc70d045a12843ad8425057d00ee006803b1ebe1804000800d0076078400b8709063e50a4a11805f00d2002c21884bd037a46e404891bd2d3e490431b4091a80610fc77395ef1e0901a638493451406592c408405f80024d1401d800d03c2005ca118225063e50a4b6386d100be01a49d381e10ab256d438482152f8e1d8c7a1816f011f2db45ae8b35168a1dc45ba4069863e15642368709268a100c24a864d00ea18640e288110ec5017e4a7844280770004a118215063e0034a14805f0c02536c00b803b121200d4124821880bf000418f800d28521b34a118f7f2d8e017c00b80690f4a023c04880290896027c03a848706a211b4a74409f893a156c1a88397022a1f4c0c6409195024e5c0b084870c99023e18f8499092601d42a3835127de09ac29a406197fe0184600871517f501a618f9429129e577408d843107ea01a4aa994232d8e0a1c18f934504d60aa415182a7011e12340b0807508da1d84326408f8c5a3d3479e849b006e191412687eb035e20b2034c6a900c201a45fd405f863e50a4a11880d268a09cca0b870302825e940c683c10052253c02f800b08c602042058f4528b602b2040ca9501e602b202fc24d092603ec024d7c70ded00ee00b80cb04321de44548b75116a2ddc572967d16e100be54a837502c90036000831f001a00bc09089e10412012430087b72a3250e401d8527002e499c015815d02be22e4558805f25865b249be87590c5609a42308633268e38da02fd5b5060a1804a1c96052a320e343db95751d9616c43f1828126aa1d3424a93970f820e8c040805f245902066d88eb71b81017e1748acc809300bc000831f13c2003402485270056080c933957702ba057c45c805f0da2002c231844c80bf15643f2864c8093000418f802f13c204cc096800d268a1bf4392827b047a00b44c886f2805f00340009423007600bc300403b863e5464a1c807d24e2080c019c525007500be04780490002508c7bf800d063e4d1401792c32d92017c938803b031a08a43b392752c021194920839507820dfc019405f800200bcb6494231efe4d1437e87250102) (q (ReplayFast.packedGroup 6 0xe5452d83508063000418f934500120034252865d0f11003600093452846499c099812d083200240ae80c904fa003200fc725010d00360009345063e508c933812d02661064006800902ba0324494401b9e5e02ba006cf6d29121894109803d01690026000831f268a002476c8e67006e00c400d8061001200c400d87091ebe00049b4831f1cce0034033822506d200dc4cc82151db24d141cd839502de05fc0cf83c1005a0adc181881107d2007c24184590d6d007e00b95b52bae16c42a4844b010201a414087e302d21dc400f4081ab6a575c24f85290c06020400f85c91132229c2a640819ce23b842518efe80d33ac47538e95299640fc2e64061940e0a8c2d887090a9219ac398876280370024000831f1cce00c41128369006e006c2ff80a32d9e2604030839512ae0f04a2d40618bfe028c11283692d9e260418f8ed9268a281c1be85b080370024098800900020c7c733800d0062019c01b822506d2266410a8ed9268a5b1c2d8806100d20e6c1ca817f28a20f040168483089e1adc39d801a80d33b64503929900d224740bf83bd02ae13ca034c02d0906113c35b873b077a18ac06a81a512621efa030c01700c200d401c821900d23c5c20b80d91cf21c5476740698ef222a445a87a90b7e0a04b3e817280cf08940008369063e4d14a0b817f005a08f44c897f6806300dc0068001001200c4011831f1db24d1437e872516ae1abc29d83c10da215243b196c9119d00c60008037001200c49c68022806300dc000831f001200347338cf900461a444cc85830236017c9a780470061017e33187351ede1a7435b40318d9a00c201bc001063e0024733800d006e1f343488cf90bfa07a43a1830a806f0024006803702620004914831f1cce1a447ff81e922f25a94499808d09da173c05b4037800200242fe831f1cce00dc9a981310bfa07a40d64037865a0022006c001063e0024733822d001a546438285fd006e47ca006c00926460024098800c80672e1c5f08c0101ce2eda006c001063e0024733822d13320034011803d00661d544c892e0807b197437f8735014a0e1a019c00d007a00cc726405587420a7410f962c8067000418f80091cce08b40599673001a00f44868a0704ba008c32e86ff042a16c42df80330746010c29783a1057900f60048001063e399c006803d001a1b1201ec7dd0f3e23ac41b825d045a085403d88c91d8900ce18f8ed9268a3d841ea9451096a006e1de872301a900360008009063e399c116832c8013000418f9345001a006c4f0800917d61c1c01e803304d60154544872b110e0a2c92686ad0c561d8c28f82a509e9015600d8001001a00245f5803d063e278402a8017121a00cc195825d00be08541518beb0e0e16c42a7808280bf005c0718beb04124d14933815f025a04cc016805f054a16c42a784232fe2125202fc7070f6e0aec765829709de16c43d482810fc61d8c24a86530e2610f43468ef680670034000800900360c7c4f0803d00aa005cb02838d17d656c4383825d00660c1401582750406499c04f815f121a017c17292c32d920c1c07f80f11cfa13f41cb840907461cb49169215043637a202fc7070b620a043f1854f0ec61c4cbe396d70541015600093450e4a09ec40a8049825a04cc016403d801a000451e8009001a2fac4638001268a002400687070f6e2fac18f801b13c21c943578279227e205436384d709ba1d8ca44928724820cd440f82ae8013000418f801b13c208240069345001200f4024832b04d6015494c812d05e611149d3899108ea13d436a888706f901560048001007a012400d832b02aa005c18f89e1041209749a2926702be04b40998483005a1e2436c93a7048a1adc36a8713092a14ac5ba8b6d16ee524cb4d4049807a027c00d403d8012000418f801b13c20974006803d0e1e09cc9078017009208543d485bf05021c5402a4049863e2784135832b0d9a08249a2926702be04b4099802d121a3b2c2d8945b0846127201ec0090d9a000418f801b13c208240068309007a005cb0280330406499c0af83b1071a3b2c5ff8bfb170e30043f88bb6807b0c241048001280a5dec19a801180222432004c01b00020c7c004808f00bd0026000801b001a099418f89e10076080c2938279066a01443859345025a0fb41b984270da61edc00483c306fa00f2004c0091ec100ee3859345025a04cc1b9841926ee1b4a00dc00d00020c7c9a294231332006c01d8beb08fe2a243958eb5110e18ac29195890d5a030435b800b264a1994ad78f968077006c000800d0076055400b870f241e207201dc00100d2508a00dc0012846003418f801b17d600ec02483190102019a045c01716890206000942300920a8c135825d001a006c5f58319002e00ec10a8beb06321c1c9a2808107861ab4041c7630e260152040c3192a1e015614080bb0fc501260068001003600ec5f5870728464d1403e8203253225ec0198055008e2d5c357827907861b4435689eb09e900ee000800d00362faca11831f268a28f411480492b9a1494349803b022a02041ca83c10d5a022c943924102c9020693793e901a61cccb0340498e0e00de35786c70b61006e0009423001a0c7c00d82650e1e483c01b804900cf0e6cbd2818d240200a40294049802e0a8c5a280170e1e2dd455887a90b7e1f8c0b987150339) (ReplayFast.packedGroup 6 0x34ae9827f041e15b4018815f02a60484108802b060a09749a280350f72273c01b838d16da022c01c8549092a102444894951e0900e6000831f00161b44926844c806f0c7c9f494231cfa0e5c1d180172c0a574c13f8211060a08249a290f10e0a55dc356876305ca00dca16961528c6384c756823b08d500de5fa8be10b6e2f2a01ac0170f76169c41990f116da1c4c182891716e90076000800900360fc49a28eb52eda03540188209001a0c7c13d8b570e4a016437e807f0f760124a11804b19f208cc2228071003a198c02f85990d6d007639287bb0dfa010436883e1068a05942cf849480370024000831f006e0e4400d85790c3e17943c486f12941006e000803707820e8c0f5800d001200c410480430f72015400b926f04fe574c1829605284608444e78ab102be1adc00e8b770076006c01c94630069015601b80430f7208240048001063e4d1413d80590092012c02a86632ead0156000831f0012016413d9345006e0f04021850d03d60034a11804b19f208cc222807100a21b3424e84990392074c0b240518da600f2025c65d0089010e01b83a3000207ac0068309001200c4104825d0086005c93795d3060a5814a118ab102ba054c0af85a71d962ddc00d804b08aa03d4b0a922d00aa3c641288f0a809700040f583091d96508c004831f003a1b4c01d8451090a02ac0808350808708240048001063e4d1413d80430cc61cd432c975702662a2a021c001063e002402c827b006e4d1402187830afa103c0998a8b28461b342228047007a127424c845129220d4407e8164807b002c01e844c8087000418f97dd0f7500f69d086ce806f0e4c0004031863e4d1493396c700a2080c089897b0f12164c32e810e801b0024000831f268a4e4c30a83c3001a2034162801103760e6c30a9393120e09cc137801906964e9c42086a7081d006634585a0801b0024000934500320b1409c800100124e4c1e18615063e00341cd8011a40204542d1400d800200249c983c3063e298c9a2861507220034b93824d0f420d4432692712b4e055c933400d801200049a2831f0032241c87087890a7a17ec3da968727260e4410483090c2a00349eb873506a2108400b92712b9a1934558944701f2528c765400d801200049a2853d0bf61ed430a9393120e0c7c36988332836169c005811b08c2113407c9336801300040f58001063e4d14004800d1cce060c2fc839b24e63b7c27f84f72506550c378969108090036008892900024d1400680310456002411284f7063e183ca0385f506da1774154802d096600da018c0010022005ca11800924ce0574064881c801b004400b800d00120004018803d042a012c02183a3009f5e345b6804f1561010e000803100120044006803d0096061c67c814d27de4fa44bd851100a2010a025c5f7030e4d14307804b07820e04323404b942a4fba01ec00100120034008801724ce508c0ae80c92f1a243401e83a316da2b3410d804e807b0024000831f001a499ca11815d019200c42fb93730022005c182978d121a04b4099815f268a3d849f7825d0412007424182810fc61e2448b91112a350076184801c8063003400880170012000418f8031042a00f4486804b2d8e01444bd805b0729012e0068011002e00c410a8001001200f4486818719f20534025805b87462db402d804e80970cd402593ee80c3297c140404f860a297c66a8def10ba025a025d3e912f61444021c04702c900f60c3831f0c1e501c388803d072a0f041bf835e8063003400880170002508c933815d00120324486805b060a0a043f1861714bd007e3a8810107d10046006800900020c7c00894170e0606240df80310456007a018c04b2845004600481bf001a0004004831f002208544cc86912b0200c437e83090236013c03383050b62018c33187351ede1adc4448061247a114c24483a304ba25ec1a8810100a2075c021890c80c755d418486cd1c9a018c484406780621bf40278309002256040008999001a0c7c03386630e6a3dbc35b8889247a1b54229848907460d4408081d706a620649ff86c480cf0044006804f0fba55d410a817b0219018e7978f2d0109013e1628008806300040048187001a004467c814d13324d1400f8051008e00c45ab83c1009e01049438164809f1c94145838880831c940ee87630a921b42018c001002200240068cf9003e011ca03957513320c7c0188305121a010412e83950746013c3318060809f0c241c686cd1c9a01cc797922c808300240009407001a004467c801f00a200c448683050612011c348831f0236061c0a68999042a010439a805f01ba0e5c0b283a303ae010e06f85bf0036010c7888f290b163702020c3092aea1b340278908806300340049407002255d410a835303361db4209401f80020c7c9a29671047a00c2008c00d0012000418f934524ce508c0ae815f025a04cc064823d00221bf4184801f072a0f0403086cd04960104765890880c3176ca8a404186121b341258ecb04b1007e0009345284604cc096926702ba032418f820904f613dc016805f00822432008c001268a508c099812d047a002418f803104f6007c18480108063176c37c40118002508c933815d019204cc096820904f6018c008400d80020c7c9a28009001a1294118822d006249c40c484190f1100f69378a14806f)))) (q (q (ReplayFast.packedGroup 6 0xc741b283c70d3e1a8c3c4801d135a04cc99486bd0cfa16c49eb920f0f6e1eec06a80ab0c8218fc0804031805e003c000831d005a04cc0199257274e00c423a4033863a59149a74031801e000418e836506b200bc9d386912a661af433e87130f721edc2f385b1000244941b2831d06b200b4007835d06520ffc0a7864d004314ac1338ab500421e2ca7585ba8053196c0138680804300845bb402380020c7434f86d50f1200742ea400f80020d9434c8001063a003c01186cd005e4ab41008007293e203c06280d3028a111474585768047003c01792ad04521fe2007c00106ca449418e835906520d741e2802d0266054400786cd005e008c112848b0aee0fec98d84450e1e5392011c001063a0d941ae8151026644941848691269e58cc92b82c51219003e000831d06ca0d74016815102660ca4892800f0612008c162802f0452122c0ba822900020c7433c86d30cfe13fc24a80b9018e159c2fb84fa804700048928365001e0c2418e835d005a05440998329005e08a4013848b004658cc9c48499089a06645588807175a2dec5e48a1f0f161392011c02d026600041b28329063a00bc114848b004e003c1ac83c5042a0d740a883c70746449433c86d30cfa1e2424a8023003a09341be8028805f28e4000402d935a0002015c41909fd00a6ad88267156a00a44868b4505022c4c5bb82f10f1e222c37d8715286614cc73b4029ab62099c55a878b0f66243403d80650d89009e33d86d880475e1433b402180da523a004c2d9001250e200fc753003d006600c805e803b008401285828037156424a4019ae5e0b24a8a40178a9e125200ac2c311ad004622b8718801b01dc00540098e4a1b249c340058d2208cc98d866d008e0b643668a8100a1000e05e9616800300049a2831f0012000c0f5813125ee399c002839b072a05fc1e0800d06d250a41128445079606542bd93a7011200640ab81590a1a0264bdb950b0606516c3668f972a8a002a006c001063e00141ca83c10012000c97b91d7026245ac76c934500460164025800d0f06095426597cb01aa0ef4366969106c2046c37c87b519ae06b42ce81592ec200f2006c001268a0c7c004800302624bdc8eb802300960164002839507820e8c1cd817f03d6399c4cc821522d61e2492f805f19e6194411e8445002a01340ab8435035a095472f84b90f6a4e1c37b83090d9a01443898499087a003400880731e7a006c00b8f4c803731ec60b8c83189a07046444017871a130416f852f05260a642c5914c80230c240358f2d00650036309921b0f3e566c77640058012000c000831f25ee475c73381311db24d141018a07001a0da4a14827305460a9c1e581950af64e9c1fd80890b42055c0ac8627000a1cfc00f866b0d750036001800100120c7c97b91d7140e399c1018131268a003401187830af615f4025840f088a4a6402380150b36055c008401582ca07941de850d2eda569cbac8050802306941c887be801b0c7c97b8131268a1e248708907140e008c32e9299000a07942869762800b06941c887bc80070024000831f268a006c00185790c3e00140d185a1274e165a002c80d2846089418f9345012a01e4016400380360024000831f268a00741cd83952f4a278408a83c1031a0054001976d0e120d1c06a82b7013a00ba001c001063e002400d801d2f4a0e6c90089e100de5b1c0c68029002a009c1ca83c1000650a408a8287001a163c9a283770022005c3ce84d50daa002c21b8b6d168a105489c915f20e6405c0ff82c7261620bc405947121ce05840fc80048023000400e806f063e27841cd801b2f4a00249008789072a0f0408a800d268a055400885a302ca143447780ef0815007600d800d0012000418f9345041209cc137826b003a07ac406812d0092005c089846f2d0e264c9d383fb0cbe1684880850d1cfa0e5c0159267054e0a8c15487b70c0213d42ab89490d9a58cc558402b82a6022200ec001003609ac1378273001a002418f9345284650a411582a7003a0fc4bb68f5f293200ac1fd84450afa051c3ce9327086d00ae30086ad09e9007600d800104e607ac00b9423054e08ac18f942904d609bc0068009268a00740ca8531005a1e0c0a39327023e1b54005839126c200ac313850d0b4a00c407c84732fe217cc1f191c080630594002d503000900ae3c1833f0f850076000831f003650a413981eb002e508c115821504de00249a2879d005a2ac4b43865116da19cc459882b16262dc4572981523d9006e0048001063e4d1400d839b005615e40c4801d0346164c933401d80020c7c004802b0af21e2400d839b031207ac00e8017072a0e8c0069423042a013c9a28a8b083100ae00081eb063e006c1ca83c12f4a0e6c004934513c201f408a920128462a2c02285950cf219ec0158011831a00a408a8011020e01d4286402b8a821b2c2d1401d80020c7c00d839507820e6c0f5800d00124d1402c801d0af2062462a80030f12017c11e86510cba04cc08d9423042a33ccbf08c552aea0c24366802b060a2ac45b6807305bd00aeaba85690c26039490d80731e263cd42c58bda803b0c7c9a289e1009601f200dc00900020824018801b1d6a00749f4827f284600d40d1802a806b0844544872b139e1ada015c001063e002400d83f11d6a00749f494231cfa0e5c0f580172c0a) (q (ReplayFast.packedGroup 5 0x520400a8008800b00440078001224a0c740178cf90d2200642c1878924be014c46b800480331a4467c8001063a06c416c858300a50046000800f0e420d9418e802f0462527c1148329002200640b1802a80330044007802f0e0a1edc30082070b610046000831d06ca003c390802f293e0d741948705005a0544a03802700221b1c88b4011801e1c14017802d280e0004892831d04620d94390949f065208a490780ab004e0d740a8814f09160f1c00c80112afa3e5c04d40198cf21064226891a80235ea438287892216007400f868901a9003e0008365224a0c740078011138a052c0ca8019006216a419b8edb000e4cea018c00f002200044e2814b04820d94018802f140a08ca018c001063a003c00889c5224a052c00c83652c8a28e400383ab1db64cea00cc9070c2a1842008c00f000200bc0088057003226b4112822b025a008e0b184488043004c26340198002003c0178011224a015c10a8365063a00840168133265225ec1ac80190746008cbc6884f062e2bb4c0585c12e8a01ea011cab5004600a603087e280470e342df807b0d8a18d4a3a40198cc6072c00c40218002003c017801100ae0c74b22816309490046017800f0002449418e8021135a0894116822b025a138c00880230486001ca5f8285005215dc11683fb26365fb438794e2805319842564023800226b4096822b044a0d94892831d06b20d747b783c52d7e0544011870f29c6120c2e580488047000418e836506b20f144d6812d045608b41129125118615dc9d384ad05e61274019945b2c6500460008021135a00bc116800f044a138c096831d224a1b540148243000e52fc3f6869f0db2008cad88267071a24342df8011092a14aca1982f10d8a3932011c6a300020d9489280230f7a1eec320835702d500a60008021135a00bc1158225001e0c74014803502c600c201ac001004226b401495b1063a0d941ac812d001e0d741ff826702a20f14017822d0daa08541e391250e261a6ca7886a10db2007424a837d00ba24342df80110d8a0bc446a4029805e00841128001063a0d941ac89ad025a003c1ae83ff2d7e099c0a883c5045a1b54271822b042a0f1c8929211118600a401880b9003a280418687890ca200d4019c03312a900d601f801105be29ea019c9470b5e250a018c12d090601249d386b6805353c4350801d07c90086000831d06ca0f1c017800f224a0c2401890c90486001c01a802d025a04cc99480330b6a00a40139257003a1ed438593a708ee02ac389873b01aa00dc01086950b610086184851d03e6008408040378332107452a85ea806b00bc01880070002003c12191250612) (ReplayFast.packedGroup 3 0x1c8418e8365078e00bc3488009273a0044360800b2b5e117c1938233002604cc02380d502da03f47cb40118e5611fc1b2831d022e190c19c4009801e001423f802f0d22000418e8cf90b065754010934e800b00040078721063a0d941e38005135a3d7c384812d02660cdc116949f044a0d641ae848b02a2002400880151eca230c2bb86d1092a15743ae9150802b000418e83650e42527c1ae81510c0200542bb80170da100564a283fb00a50046000831d2422230c2bb801b0da100269c287250082520c2e24005805e00040088009224a00141628215156a1b0cbc6802880130004892800f000a00440178721058a))) (q (ReplayFast.packedGroup 2 0xe000800f0e420c741b283c7000a11fc00489ad025a04cc19b82250016008c000831d06ca0f1c0078721000a11fc00489ad0266002c19b8f5f0e562a2430080030c56562412393250a3216ca005c7091ebe1cac544884927ae484405092350c92230c01280b90d82237c0064009801e0014395847f0002) (q (ReplayFast.packedGroup 1 0x4cc22494aa800700041b29125063a003c00189c5029600149748195001216a419b8edb000e05aa004c9c508fe052c1b28a39140a4ca2002c0010512) (ReplayFast.packedGroup 0 0x40f4000912900020d940019345077e579493396c72a22578c7d181890402)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40245 : (runProg 6 (evenMask 217) (s40245,get4 s40245 0) p40245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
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
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h44 h52 h54 h64 h76 h84 h90 h94 h106 h108 h123 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40245 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,Z7096,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z4516 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),(R Z5190 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2396 u106 106),Z5660,(R Z2396 u106 106),(R Z2396 u106 106)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3689,(R Z7281 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1073,Z4696,Z1073,Z1073⟩,⟨Z1847,Z5304,Z1847,Z1847⟩,⟨(R Z2607 u122 122),(R Z5755 u106 106),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z386,Z3877,(R Z7499 u52 52),Z386⟩,⟨Z1223,(R Z4980 u14 14),Z1223,Z1223⟩,⟨(R u7 Z1981 7),Z5485,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2806 126),Z5860,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z632,Z4342,Z7717,Z632⟩,⟨Z1461,(R Z5066 u84 84),Z1461,Z1461⟩,⟨(R u121 Z2128 121),Z5577,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),(R Z6829 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,(R Z7165 u52 52),(R u65 Z28 65)⟩,⟨Z887,(R Z4563 u106 106),Z887,Z887⟩,⟨Z1735,Z5231,Z1735,Z1735⟩,⟨Z2440,Z5678,Z2440,Z2440⟩⟩,⟨⟨Z291,Z3756,Z7336,Z291⟩,⟨(R Z1102 u54 54),(R (R Z4910 u14 14) u84 84),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1873,Z5431,Z1873,Z1873⟩,⟨Z2645,(R Z5774 u106 106),Z2645,Z2645⟩⟩,⟨⟨Z440,(R (R Z4082 u14 14) u106 106),Z7583,Z440⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4997 u14 14),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u71 Z2019 71),(R Z5511 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2851 u63 63),(R Z6455 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z689,Z4390,(R Z7754 u28 28),Z689⟩,⟨(R u62 Z1515 62),(R (R Z5105 u84 84) u106 106),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2236 u108 108) u123 123),(R Z5598 u106 106),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z6864,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3550,Z7216,(R u1 Z45 1)⟩,⟨Z958,Z4596,Z958,Z958⟩,⟨Z1787,Z5252,Z1787,Z1787⟩,⟨Z2484,Z5698,Z2484,Z2484⟩⟩,⟨⟨(R u71 Z322 71),Z3803,Z7389,(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R Z4929 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1923,Z5448,Z1923,Z1923⟩,⟨Z2698,Z5797,Z2698,Z2698⟩⟩,⟨⟨Z519,(R (R Z4150 u84 84) u106 106),Z7618,Z519⟩,⟨Z1358,(R (R Z5017 u14 14) u106 106),Z1358,Z1358⟩,⟨Z2057,(R Z5532 u106 106),Z2057,Z2057⟩,⟨Z2878,Z6733,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z723 7),Z4434,(R Z7810 u52 52),(R u7 Z723 7)⟩,⟨(R u127 Z1594 127),(R Z5131 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2308,(R Z5615 u106 106),Z2308,Z2308⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6927,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3617,(R Z7252 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1038,Z4644,Z1038,Z1038⟩,⟨Z1814,Z5278,Z1814,Z1814⟩,⟨(R u121 Z2542 121),Z5727,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3839,Z7462,(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R Z4962 u14 14),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1957,(R Z5467 u106 106),Z1957,Z1957⟩,⟨(R Z2743 u54 54),Z5826,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4216 u106 106),Z7668,(R u76 Z589 76)⟩,⟨(R Z1393 u123 123),(R Z5037 u14 14),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2077,Z5555,Z2077,Z2077⟩,⟨(R Z2926 u128 128),Z6786,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z788,(R Z4476 u106 106),Z7836,Z788⟩,⟨Z1649,(R (R Z5155 u84 84) u106 106),Z1649,Z1649⟩,⟨(R Z2345 u125 125),Z5636,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3355,Z6976,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3424,(R Z7116 u52 52),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z4527,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z5211,Z1712,Z1712⟩,⟨(R Z2424 u63 63),(R Z5665 u106 106),(R Z2424 u63 63),(R Z2424 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3694,Z7286,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z4704,Z1077,Z1077⟩,⟨Z1854,Z5310,Z1854,Z1854⟩,⟨(R Z2612 u122 122),(R Z5759 u106 106),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u1 Z398 1),Z3918,(R Z7523 u28 28),(R u1 Z398 1)⟩,⟨(R Z1230 u84 84),(R Z4984 u14 14),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u7 Z1990 7),Z5490,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2813 126),Z5869,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z644,Z4353,Z7726,Z644⟩,⟨Z1471,(R Z5090 u84 84),Z1471,Z1471⟩,⟨(R u44 Z2147 44),Z5582,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z6840 u28 28),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3512,(R Z7186 u52 52),(R u65 Z32 65)⟩,⟨(R u90 Z899 90),(R Z4570 u106 106),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1750,Z5236,Z1750,Z1750⟩,⟨(R u127 Z2446 127),Z5683,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z296,Z3775,Z7348,Z296⟩,⟨Z1109,(R (R Z4914 u14 14) u84 84),Z1109,Z1109⟩,⟨Z1899,Z5435,Z1899,Z1899⟩,⟨Z2652,(R Z5779 u106 106),Z2652,Z2652⟩⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u26 26),(R Z4092 u14 14),(R Z7590 u28 28),(R (R (R Z466 u12 12) u14 14) u26 26)⟩,⟨(R u121 Z1277 121),(R (R Z5002 u14 14) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2024,Z5518,Z2024,Z2024⟩,⟨Z2855,Z6503,Z2855,Z2855⟩⟩,⟨⟨(R Z702 u94 94),Z4400,(R (R Z7768 u28 28) u52 52),(R Z702 u94 94)⟩,⟨Z1559,(R Z5112 u84 84),Z1559,Z1559⟩,⟨(R Z2241 u123 123),Z5602,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6876 u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R Z7236 u52 52),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),Z4614,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1791,(R Z5258 u106 106),Z1791,Z1791⟩,⟨(R (R Z2503 u108 108) u128 128),Z5703,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z3823,Z7416,(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R Z4933 u14 14),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1931,Z5452,Z1931,Z1931⟩,⟨Z2709,Z5805,Z2709,Z2709⟩⟩,⟨⟨(R u76 Z525 76),(R Z4162 u84 84),(R Z7633 u28 28),(R u76 Z525 76)⟩,⟨(R Z1365 u28 28),(R Z5022 u14 14),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2062,Z5539,Z2062,Z2062⟩,⟨(R (R Z2902 u54 54) u64 64),Z6743,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4444,Z7818,(R u71 Z740 71)⟩,⟨Z1600,(R Z5135 u84 84),Z1600,Z1600⟩,⟨Z2318,Z5621,Z2318,Z2318⟩,⟨Z3321,Z6939,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3641,(R Z7263 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,Z4652,Z1049,Z1049⟩,⟨Z1818,Z5286,Z1818,Z1818⟩,⟨(R u121 Z2550 121),Z5732,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3858,Z7467,(R u7 Z343 7)⟩,⟨Z1193,(R Z4967 u14 14),Z1193,Z1193⟩,⟨Z1963,(R Z5471 u106 106),Z1963,Z1963⟩,⟨Z2755,Z5833,Z2755,Z2755⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4244,(R Z7680 u52 52),(R (R u76 Z596 76) u108 108)⟩,⟨(R u76 Z1426 76),(R Z5043 u14 14),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2081,Z5560,Z2081,Z2081⟩,⟨(R u57 Z2935 57),(R Z6796 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z797 76),Z4483,(R Z7848 u52 52),(R u76 Z797 76)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5165 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u62 Z2351 62),Z5641,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,(R Z6990 u52 52),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3430,(R Z7130 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z4546,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1723,Z5215,Z1723,Z1723⟩,⟨Z2431,(R Z5669 u106 106),Z2431,Z2431⟩⟩,⟨⟨(R Z269 u14 14),Z3712,Z7298,(R Z269 u14 14)⟩,⟨Z1082,Z4716,Z1082,Z1082⟩,⟨Z1863,(R Z5421 u106 106),Z1863,Z1863⟩,⟨Z2632,(R Z5764 u106 106),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z421 65),(R Z4056 u14 14),Z7547,(R u65 Z421 65)⟩,⟨Z1235,(R Z4988 u14 14),Z1235,Z1235⟩,⟨(R u7 Z1996 7),Z5497,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2821,Z6127,Z2821,Z2821⟩⟩,⟨⟨Z650,Z4358,(R (R Z7739 u28 28) u52 52),Z650⟩,⟨Z1487,(R Z5094 u84 84),Z1487,Z1487⟩,⟨(R u44 Z2194 44),Z5589,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z3020 57),(R (R Z6846 u28 28) u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3522,Z7194,(R u1 Z37 1)⟩,⟨(R u90 Z910 90),(R Z4580 u106 106),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1759 u106 106),Z5243,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u44 Z2461 44),Z5688,(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨(R u7 Z305 7),Z3782,Z7372,(R u7 Z305 7)⟩,⟨Z1121,(R (R Z4919 u14 14) u84 84),Z1121,Z1121⟩,⟨Z1905,Z5439,Z1905,Z1905⟩,⟨(R Z2661 u123 123),(R Z5784 u106 106),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4096 u14 14),(R Z7596 u28 28),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 Z1317 90),(R Z5008 u14 14),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2042,Z5523,Z2042,Z2042⟩,⟨(R u127 Z2859 127),(R Z6551 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4414,(R Z7789 u52 52),(R u7 Z707 7)⟩,⟨Z1582,(R Z5118 u84 84),Z1582,Z1582⟩,⟨(R u44 Z2247 44),Z5606,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u62 Z3193 62),Z6909,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,Z7240,(R u65 Z69 65)⟩,⟨Z973,Z4623,Z973,Z973⟩,⟨Z1796,(R Z5269 u106 106),Z1796,Z1796⟩,⟨Z2507,(R Z5710 u106 106),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z331 71),Z3827,Z7437,(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R Z4953 u14 14),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1948 u54 54),Z5457,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2716 u84 84),Z5812,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4180 u84 84),Z7637,(R u76 Z574 76)⟩,⟨Z1372,(R Z5026 u14 14),Z1372,Z1372⟩,⟨Z2069,(R Z5544 u106 106),Z2069,Z2069⟩,⟨Z2910,Z6749,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z748 71),Z4462,Z7824,(R u71 Z748 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5142 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2323,Z5626,Z2323,Z2323⟩,⟨Z3328,Z6945,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3647,Z7267,(R u76 Z178 76)⟩,⟨Z1056,Z4665,Z1056,Z1056⟩,⟨(R u44 Z1823 44),Z5290,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2581 u52 52) u54 54),Z5741,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z363 71),Z3862,Z7474,(R u71 Z363 71)⟩,⟨Z1200,(R Z4971 u14 14),Z1200,Z1200⟩,⟨Z1969,Z5476,Z1969,Z1969⟩,⟨Z2764,Z5840,Z2764,Z2764⟩⟩,⟨⟨Z615,Z4316,(R Z7692 u28 28),Z615⟩,⟨(R u90 Z1433 90),(R Z5049 u14 14),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u57 Z2089 57),Z5564,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2940 57),Z6807,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z801 76),Z4489,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1666 1),(R Z5174 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2362 62),Z5650,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3382,(R Z7014 u52 52),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,Z7153,(R u65 Z23 65)⟩,⟨Z871,(R Z4558 u106 106),Z871,Z871⟩,⟨Z1730,Z5223,Z1730,Z1730⟩,⟨(R u127 Z2435 127),Z5674,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨Z287,Z3737,Z7306,Z287⟩,⟨Z1090,(R (R Z4906 u14 14) u84 84),Z1090,Z1090⟩,⟨(R Z1868 u108 108),Z5426,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2638 u52 52),(R Z5769 u106 106),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4072 u14 14),Z7570,(R u65 Z428 65)⟩,⟨(R u57 Z1253 57),(R Z4993 u14 14),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2012 71),Z5504,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2829,Z6405,Z2829,Z2829⟩⟩,⟨⟨Z682,Z4376,(R (R Z7746 u28 28) u52 52),Z682⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5098 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2226,Z5593,Z2226,Z2226⟩,⟨(R u57 Z3033 57),Z6857,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3530,(R Z7200 u52 52),(R u1 Z41 1)⟩,⟨Z924,Z4592,Z924,Z924⟩,⟨(R Z1763 u106 106),(R Z5248 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2469,Z5693,Z2469,Z2469⟩⟩,⟨⟨(R u71 Z318 71),Z3787,Z7378,(R u71 Z318 71)⟩,⟨(R Z1127 u94 94),(R Z4925 u14 14),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1919,(R Z5444 u106 106),Z1919,Z1919⟩,⟨Z2693,Z5792,Z2693,Z2693⟩⟩,⟨⟨Z512,(R Z4114 u14 14),(R Z7610 u52 52),Z512⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5013 u14 14) u106 106),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2050,Z5527,Z2050,Z2050⟩,⟨(R u127 Z2866 127),Z6723,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4429 u106 106),(R Z7801 u52 52),(R u7 Z716 7)⟩,⟨(R u127 Z1588 127),(R Z5127 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u44 Z2254 44),(R Z5611 u106 106),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3257 127),(R Z6915 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z7245,Z88⟩,⟨(R (R Z994 u28 28) u52 52),Z4636,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1803,(R Z5273 u106 106),Z1803,Z1803⟩,⟨(R u57 Z2524 57),Z5718,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3832,(R (R Z7451 u28 28) u52 52),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R Z4957 u14 14),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1953,Z5462,Z1953,Z1953⟩,⟨Z2731,Z5819,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z580 76),Z4212,(R Z7647 u28 28),(R u76 Z580 76)⟩,⟨(R Z1389 u123 123),(R Z5032 u14 14),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2073,(R Z5548 u106 106),Z2073,Z2073⟩,⟨Z2917,Z6759,Z2917,Z2917⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z4472,Z7831,(R (R Z779 u12 12) u14 14)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5150 u84 84) u106 106),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2336,Z5632,Z2336,Z2336⟩,⟨Z3341,(R Z6969 u52 52),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z194,Z3665,Z7273,Z194⟩,⟨Z1064,Z4676,Z1064,Z1064⟩,⟨Z1831,Z5295,Z1831,Z1831⟩,⟨Z2590,Z5748,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z367 71),Z3873,Z7482,(R u71 Z367 71)⟩,⟨Z1210,(R Z4975 u14 14),Z1210,Z1210⟩,⟨Z1974,Z5481,Z1974,Z1974⟩,⟨(R Z2770 u125 125),Z5848,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z625,(R Z4332 u106 106),Z7705,Z625⟩,⟨Z1450,(R Z5059 u84 84),Z1450,Z1450⟩,⟨(R u121 Z2121 121),Z5569,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2944 57),Z6813,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z808,Z4505,Z808,Z808⟩,⟨(R u65 Z1694 65),(R Z5181 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2384 126),Z5656,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3388,Z7028,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3417,Z7099,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),Z4524,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z5208,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2401,Z5661,Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3690,Z7282,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1074,Z4698,Z1074,Z1074⟩,⟨Z1848,Z5305,Z1848,Z1848⟩,⟨(R Z2608 u122 122),(R Z5756 u106 106),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z387,Z3878,(R Z7512 u28 28),Z387⟩,⟨Z1224,(R (R Z4981 u14 14) u106 106),Z1224,Z1224⟩,⟨(R u7 Z1984 7),Z5486,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2807 126),Z5863,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z635,Z4344,Z7720,Z635⟩,⟨Z1464,(R Z5067 u84 84),Z1464,Z1464⟩,⟨(R Z2131 u106 106),Z5578,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2961 121),Z6831,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,Z7173,(R u65 Z29 65)⟩,⟨(R Z888 u26 26),(R Z4564 u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1739,Z5232,Z1739,Z1739⟩,⟨(R u127 Z2441 127),Z5680,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z293,Z3757,Z7338,Z293⟩,⟨Z1103,(R (R (R Z4911 u14 14) u84 84) u106 106),Z1103,Z1103⟩,⟨Z1879,Z5432,Z1879,Z1879⟩,⟨Z2646,(R Z5775 u106 106),Z2646,Z2646⟩⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),(R (R Z4084 u14 14) u106 106),(R Z7586 u52 52),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4998 u14 14),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u71 Z2021 71),Z5513,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2852,Z6469,Z2852,Z2852⟩⟩,⟨⟨Z693,Z4392,(R (R Z7757 u28 28) u52 52),Z693⟩,⟨Z1553,(R Z5107 u84 84),Z1553,Z1553⟩,⟨(R (R Z2238 u108 108) u123 123),Z5599,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),Z6866,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,Z7220,(R u65 Z62 65)⟩,⟨Z961,Z4602,Z961,Z961⟩,⟨Z1788,Z5253,Z1788,Z1788⟩,⟨Z2489,Z5699,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z324 71),Z3805,(R Z7390 u52 52),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),(R Z4930 u14 14),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1924,Z5449,Z1924,Z1924⟩,⟨Z2700,Z5798,Z2700,Z2700⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4152 u84 84) u106 106),(R Z7621 u52 52),(R u76 Z520 76)⟩,⟨(R Z1362 u28 28),(R (R Z5018 u14 14) u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2058,Z5534,Z2058,Z2058⟩,⟨Z2888,Z6735,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z733 71),Z4438,Z7811,(R u71 Z733 71)⟩,⟨(R u127 Z1595 127),(R Z5132 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2310,Z5617,Z2310,Z2310⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z6931,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3619,(R (R Z7255 u28 28) u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1041,Z4649,Z1041,Z1041⟩,⟨Z1815,Z5282,Z1815,Z1815⟩,⟨(R u121 Z2544 121),Z5728,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3840,Z7463,(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R Z4963 u14 14),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1959,(R Z5468 u106 106),Z1959,Z1959⟩,⟨(R Z2744 u54 54),Z5828,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u76 Z593 76),Z4218,(R Z7671 u52 52),(R u76 Z593 76)⟩,⟨(R u90 Z1421 90),(R Z5038 u14 14),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2078,Z5556,Z2078,Z2078⟩,⟨(R Z2928 u128 128),Z6788,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u76 Z791 76),Z4478,(R Z7840 u52 52),(R u76 Z791 76)⟩,⟨(R Z1653 u94 94),(R Z5158 u84 84),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2346 u125 125),Z5638,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3357,(R Z6982 u28 28),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3425,Z7119,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z4528,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1713,(R Z5212 u106 106),Z1713,Z1713⟩,⟨(R Z2426 u63 63),(R Z5666 u106 106),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z247,Z3696,Z7291,Z247⟩,⟨Z1078,Z4710,Z1078,Z1078⟩,⟨Z1856,Z5418,Z1856,Z1856⟩,⟨Z2613,(R Z5761 u106 106),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z402 1),Z3947,(R Z7525 u28 28),(R u1 Z402 1)⟩,⟨(R Z1231 u84 84),(R Z4985 u14 14),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u7 Z1992 7),Z5491,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2815 126),Z5985,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z646,Z4354,(R Z7730 u52 52),Z646⟩,⟨Z1472,(R Z5091 u84 84),Z1472,Z1472⟩,⟨(R u44 Z2151 44),Z5584,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6841 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3515,Z7187,(R u65 Z33 65)⟩,⟨(R u90 Z907 90),(R Z4574 u106 106),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1751,(R Z5237 u106 106),Z1751,Z1751⟩,⟨Z2449,Z5684,Z2449,Z2449⟩⟩,⟨⟨Z298,Z3776,(R Z7351 u52 52),Z298⟩,⟨Z1114,(R (R Z4915 u14 14) u84 84),Z1114,Z1114⟩,⟨Z1900,Z5436,Z1900,Z1900⟩,⟨Z2655,(R Z5780 u106 106),Z2655,Z2655⟩⟩,⟨⟨(R u76 Z467 76),(R Z4093 u14 14),(R Z7591 u28 28),(R u76 Z467 76)⟩,⟨(R u121 Z1279 121),(R Z5003 u14 14),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2030,Z5519,Z2030,Z2030⟩,⟨(R u127 Z2856 127),(R Z6525 u52 52),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z703 u94 94),Z4404,Z7769,(R Z703 u94 94)⟩,⟨(R Z1579 u63 63),(R Z5113 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u44 Z2243 44),Z5603,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6881 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,Z7237,(R u65 Z66 65)⟩,⟨(R Z968 u84 84),Z4616,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1792,Z5261,Z1792,Z1792⟩,⟨(R Z2504 u128 128),Z5705,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z3824,(R Z7421 u52 52),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R Z4934 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1933,(R Z5454 u106 106),Z1933,Z1933⟩,⟨Z2713,Z5808,Z2713,Z2713⟩⟩,⟨⟨(R u76 Z529 76),(R Z4168 u84 84),Z7634,(R u76 Z529 76)⟩,⟨(R Z1366 u28 28),(R Z5023 u14 14),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2064,Z5540,Z2064,Z2064⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6745,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4448,Z7820,(R u71 Z742 71)⟩,⟨Z1606,(R Z5136 u84 84),Z1606,Z1606⟩,⟨Z2319,Z5622,Z2319,Z2319⟩,⟨Z3323,Z6940,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z141,Z3642,Z7264,Z141⟩,⟨Z1051,Z4654,Z1051,Z1051⟩,⟨Z1819,Z5287,Z1819,Z1819⟩,⟨(R u121 Z2551 121),Z5734,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3859,Z7469,(R u7 Z344 7)⟩,⟨Z1195,(R Z4968 u14 14),Z1195,Z1195⟩,⟨Z1965,Z5473,Z1965,Z1965⟩,⟨Z2757,Z5835,Z2757,Z2757⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4245,(R Z7688 u28 28),(R (R u76 Z597 76) u108 108)⟩,⟨Z1427,(R Z5044 u14 14),Z1427,Z1427⟩,⟨Z2082,Z5561,Z2082,Z2082⟩,⟨(R u57 Z2936 57),Z6798,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z798,Z4484,Z798,Z798⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5167 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u62 Z2354 62),Z5644,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3376,(R Z6996 u28 28),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3441,(R Z7132 u28 28),(R u65 Z20 65)⟩,⟨Z859,Z4548,Z859,Z859⟩,⟨Z1724,Z5218,Z1724,Z1724⟩,⟨Z2432,(R Z5670 u106 106),Z2432,Z2432⟩⟩,⟨⟨Z270,Z3713,Z7300,Z270⟩,⟨Z1084,Z4722,Z1084,Z1084⟩,⟨(R Z1865 u108 108),Z5422,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2634 u52 52),(R Z5765 u106 106),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4062 u14 14),(R Z7559 u52 52),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z4989 u14 14),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1997 7),Z5500,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,(R Z6163 u52 52),Z2825,Z2825⟩⟩,⟨⟨Z651,Z4360,(R Z7740 u28 28),Z651⟩,⟨Z1490,(R Z5095 u84 84),Z1490,Z1490⟩,⟨(R u44 Z2196 44),Z5590,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u57 Z3021 57),(R Z6847 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3524,Z7195,(R u1 Z38 1)⟩,⟨(R Z913 u84 84),(R Z4582 u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1760 u106 106),Z5244,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2463,Z5689,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z314 7),Z3783,(R Z7375 u52 52),(R u7 Z314 7)⟩,⟨(R Z1123 u94 94),(R Z4922 u14 14),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1908,Z5440,Z1908,Z1908⟩,⟨(R Z2663 u123 123),(R Z5786 u106 106),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4100 u14 14),Z7605,(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 Z1322 90),(R Z5009 u14 14),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2044,Z5524,Z2044,Z2044⟩,⟨(R u127 Z2860 127),(R (R Z6563 u28 28) u52 52),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4416,Z7797,(R u7 Z710 7)⟩,⟨(R u127 Z1583 127),(R Z5119 u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u44 Z2248 44),(R Z5608 u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R u62 (R Z3194 u54 54) 62) u64 64),Z6910,(R (R u62 (R Z3194 u54 54) 62) u64 64),(R (R u62 (R Z3194 u54 54) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,Z7241,(R u65 Z70 65)⟩,⟨Z976,Z4630,Z976,Z976⟩,⟨Z1797,(R Z5270 u106 106),Z1797,Z1797⟩,⟨(R u57 Z2509 57),(R Z5713 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z332 71),Z3828,(R Z7442 u52 52),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R Z4954 u14 14),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1949 u54 54),Z5459,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R Z2717 u84 84),Z5814,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4182 u84 84),Z7638,(R u76 Z575 76)⟩,⟨Z1378,(R Z5027 u14 14),Z1378,Z1378⟩,⟨Z2070,(R Z5545 u106 106),Z2070,Z2070⟩,⟨Z2911,Z6753,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z749 71),Z4464,(R Z7825 u52 52),(R u71 Z749 71)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5145 u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2325,Z5627,Z2325,Z2325⟩,⟨Z3333,(R Z6949 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3649,(R Z7270 u52 52),(R u76 Z182 76)⟩,⟨Z1058,Z4666,Z1058,Z1058⟩,⟨Z1825,Z5292,Z1825,Z1825⟩,⟨(R (R Z2582 u52 52) u54 54),Z5743,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z364 71),Z3864,Z7478,(R u71 Z364 71)⟩,⟨Z1202,(R Z4972 u14 14),Z1202,Z1202⟩,⟨Z1971,Z5477,Z1971,Z1971⟩,⟨(R Z2766 u125 125),Z5841,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z618,(R Z4329 u106 106),(R (R Z7695 u28 28) u52 52),Z618⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5051 u14 14),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u57 Z2095 57),Z5566,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2941 57),(R Z6808 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z802 76),Z4491,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u1 Z1672 1),(R Z5175 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2365 62),(R Z5653 u106 106),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3384,Z7017,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3470,Z7155,(R u65 Z25 65)⟩,⟨Z877,(R Z4560 u106 106),Z877,Z877⟩,⟨Z1731,(R Z5225 u106 106),Z1731,Z1731⟩,⟨(R u127 Z2437 127),Z5675,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z288,Z3738,(R Z7310 u28 28),Z288⟩,⟨Z1093,(R (R Z4907 u14 14) u84 84),Z1093,Z1093⟩,⟨(R Z1869 u108 108),Z5427,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2640,(R Z5770 u106 106),Z2640,Z2640⟩⟩,⟨⟨(R u65 Z430 65),(R Z4076 u14 14),(R Z7578 u28 28),(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),(R Z4994 u14 14),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u71 Z2013 71),Z5506,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2831,Z6407,Z2831,Z2831⟩⟩,⟨⟨Z683,Z4380,(R Z7749 u28 28),Z683⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5100 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2228,Z5594,Z2228,Z2228⟩,⟨(R u57 Z3034 57),Z6858,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,Z7201,(R u1 Z42 1)⟩,⟨Z926,Z4593,Z926,Z926⟩,⟨(R Z1764 u106 106),Z5249,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u44 Z2472 44),Z5694,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u71 Z319 71),Z3789,(R Z7381 u52 52),(R u71 Z319 71)⟩,⟨(R Z1128 u94 94),(R Z4926 u14 14),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1920,Z5445,Z1920,Z1920⟩,⟨Z2694,Z5793,Z2694,Z2694⟩⟩,⟨⟨(R Z514 u12 12),(R Z4116 u14 14),Z7612,(R Z514 u12 12)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5014 u14 14) u106 106),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2052,Z5528,Z2052,Z2052⟩,⟨(R u127 Z2868 127),Z6724,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4430 u106 106),Z7802,(R u7 Z719 7)⟩,⟨(R u127 Z1589 127),(R (R Z5128 u84 84) u106 106),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u44 Z2256 44),(R Z5612 u106 106),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z6916,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3614,(R Z7246 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),Z4638,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1805,(R Z5274 u106 106),Z1805,Z1805⟩,⟨(R u121 Z2535 121),Z5722,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3833,Z7456,(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R Z4958 u14 14),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1954,(R Z5464 u106 106),Z1954,Z1954⟩,⟨Z2735,Z5820,Z2735,Z2735⟩⟩,⟨⟨(R u76 Z583 76),(R Z4213 u106 106),(R (R Z7650 u28 28) u52 52),(R u76 Z583 76)⟩,⟨(R Z1390 u123 123),(R Z5033 u14 14),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2074,(R Z5549 u106 106),Z2074,Z2074⟩,⟨Z2920,(R Z6762 u52 52),Z2920,Z2920⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z4473 u106 106),(R Z7832 u52 52),(R (R Z780 u12 12) u14 14)⟩,⟨Z1637,(R (R Z5151 u84 84) u106 106),Z1637,Z1637⟩,⟨Z2339,Z5633,Z2339,Z2339⟩,⟨Z3351,Z6971,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3670,(R Z7276 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1067,Z4680,Z1067,Z1067⟩,⟨(R u44 Z1833 44),Z5296,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2596,Z5750,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z368 71),Z3874,Z7487,(R u71 Z368 71)⟩,⟨Z1212,(R Z4976 u14 14),Z1212,Z1212⟩,⟨Z1975,Z5482,Z1975,Z1975⟩,⟨(R Z2771 u125 125),Z5850,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z628,Z4334,Z7713,Z628⟩,⟨Z1453,(R Z5061 u84 84),Z1453,Z1453⟩,⟨(R u121 Z2123 121),Z5570,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2945 57),(R Z6816 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4506,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),(R Z5185 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2388 126),Z5657,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,(R Z7029 u52 52),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3420,Z7100,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),Z4525,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z5209,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2402,(R Z5663 u106 106),Z2402,Z2402⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3691,Z7284,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1075,Z4700,Z1075,Z1075⟩,⟨Z1850,Z5307,Z1850,Z1850⟩,⟨(R Z2610 u122 122),(R Z5757 u106 106),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u1 Z389 1),Z3879,Z7514,(R u1 Z389 1)⟩,⟨Z1228,(R Z4982 u14 14),Z1228,Z1228⟩,⟨(R u7 Z1986 7),Z5488,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2809 126),Z5864,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z637,Z4348,(R Z7721 u52 52),Z637⟩,⟨Z1469,(R Z5069 u84 84),Z1469,Z1469⟩,⟨Z2141,Z5579,Z2141,Z2141⟩,⟨(R u121 Z2962 121),Z6832,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3509,Z7179,(R u65 Z30 65)⟩,⟨(R u90 Z895 90),(R Z4566 u106 106),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1741,Z5233,Z1741,Z1741⟩,⟨(R u127 Z2443 127),Z5681,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z294,Z3762,Z7342,Z294⟩,⟨Z1105,(R (R Z4912 u14 14) u84 84),Z1105,Z1105⟩,⟨Z1894,(R Z5433 u106 106),Z1894,Z1894⟩,⟨Z2649,(R Z5776 u106 106),Z2649,Z2649⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z4086 u14 14),Z7587,(R (R Z462 u12 12) u14 14)⟩,⟨(R u121 Z1274 121),(R Z4999 u14 14),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2022 71),Z5514,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2853 127),(R Z6493 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R Z699 u94 94),Z4394,(R (R Z7761 u28 28) u52 52),(R Z699 u94 94)⟩,⟨Z1554,(R Z5108 u84 84),Z1554,Z1554⟩,⟨(R (R Z2239 u108 108) u123 123),Z5600,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R Z6867 u52 52),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,Z7227,(R u65 Z63 65)⟩,⟨(R Z964 u84 84),Z4610,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1789,Z5254,Z1789,Z1789⟩,⟨Z2495,Z5700,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z325 71),Z3806,Z7391,(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R Z4931 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1925,Z5450,Z1925,Z1925⟩,⟨Z2703,Z5799,Z2703,Z2703⟩⟩,⟨⟨(R u76 Z522 76),(R Z4154 u84 84),(R Z7625 u52 52),(R u76 Z522 76)⟩,⟨(R Z1363 u28 28),(R (R Z5019 u14 14) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2059,Z5535,Z2059,Z2059⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6740,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4440,(R Z7815 u52 52),(R u71 Z736 71)⟩,⟨(R u127 Z1597 127),(R Z5133 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2313,Z5618,Z2313,Z2313⟩,⟨Z3317,Z6935,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3620,(R Z7256 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,Z4650,Z1044,Z1044⟩,⟨Z1816,Z5283,Z1816,Z1816⟩,⟨(R u121 Z2547 121),Z5729,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3841,Z7465,(R u7 Z341 7)⟩,⟨Z1182,(R Z4964 u14 14),Z1182,Z1182⟩,⟨Z1961,(R Z5469 u106 106),Z1961,Z1961⟩,⟨Z2748,Z5829,Z2748,Z2748⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4226,Z7672,(R (R u76 Z594 76) u108 108)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5039 u14 14),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2079,Z5557,Z2079,Z2079⟩,⟨(R Z2929 u128 128),(R Z6791 u52 52),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u76 Z795 76),Z4481,(R Z7842 u52 52),(R u76 Z795 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5162 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2347 u125 125),Z5639,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3372,Z6983,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3427,Z7121,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),Z4542,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1718,Z5213,Z1718,Z1718⟩,⟨Z2428,(R Z5667 u106 106),Z2428,Z2428⟩⟩,⟨⟨Z263,Z3707,(R Z7292 u52 52),Z263⟩,⟨Z1079,Z4712,Z1079,Z1079⟩,⟨Z1857,Z5419,Z1857,Z1857⟩,⟨Z2629,(R Z5762 u106 106),Z2629,Z2629⟩⟩,⟨⟨(R u65 Z415 65),Z3958,(R (R Z7529 u28 28) u52 52),(R u65 Z415 65)⟩,⟨(R Z1233 u84 84),(R Z4986 u14 14),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u7 Z1993 7),Z5492,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2816 126),Z5987,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z647,Z4355,(R Z7732 u52 52),Z647⟩,⟨Z1484,(R (R Z5092 u84 84) u106 106),Z1484,Z1484⟩,⟨Z2161,Z5587,Z2161,Z2161⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6842 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,Z7191,(R u65 Z34 65)⟩,⟨(R u90 Z908 90),(R Z4576 u106 106),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1754,Z5239,Z1754,Z1754⟩,⟨Z2454,Z5685,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z302 7),Z3778,(R Z7357 u28 28),(R u7 Z302 7)⟩,⟨Z1115,(R (R Z4917 u14 14) u84 84),Z1115,Z1115⟩,⟨Z1902,Z5437,Z1902,Z1902⟩,⟨Z2658,(R Z5781 u106 106),Z2658,Z2658⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4094 u14 14),(R Z7592 u28 28),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u121 Z1280 121),(R Z5004 u14 14),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2038,Z5521,Z2038,Z2038⟩,⟨Z2857,(R Z6527 u52 52),Z2857,Z2857⟩⟩,⟨⟨(R Z704 u94 94),Z4408,(R Z7774 u52 52),(R Z704 u94 94)⟩,⟨Z1580,(R Z5115 u84 84),Z1580,Z1580⟩,⟨(R u44 Z2244 44),Z5604,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6902,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R Z7238 u28 28),(R u65 Z67 65)⟩,⟨Z969,Z4621,Z969,Z969⟩,⟨Z1793,Z5266,Z1793,Z1793⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z5708 u106 106),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z3825,Z7435,(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R Z4935 u14 14),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1937,Z5455,Z1937,Z1937⟩,⟨(R Z2714 u84 84),Z5809,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z545,(R Z4172 u84 84),Z7635,Z545⟩,⟨Z1367,(R Z5024 u14 14),Z1367,Z1367⟩,⟨Z2067,(R Z5542 u106 106),Z2067,Z2067⟩,⟨Z2905,(R Z6746 u52 52),Z2905,Z2905⟩⟩,⟨⟨(R u71 Z745 71),Z4456,(R Z7821 u52 52),(R u71 Z745 71)⟩,⟨Z1608,(R (R Z5138 u84 84) u106 106),Z1608,Z1608⟩,⟨Z2320,Z5623,Z2320,Z2320⟩,⟨Z3326,Z6941,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3644,Z7265,(R Z162 u12 12)⟩,⟨Z1053,Z4658,Z1053,Z1053⟩,⟨(R u44 Z1820 44),Z5288,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2556,Z5735,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z361 71),Z3860,(R Z7472 u52 52),(R u71 Z361 71)⟩,⟨Z1197,(R (R Z4969 u14 14) u106 106),Z1197,Z1197⟩,⟨Z1966,Z5474,Z1966,Z1966⟩,⟨Z2758,Z5838,Z2758,Z2758⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4246,(R Z7690 u28 28),(R (R u76 Z598 76) u108 108)⟩,⟨(R u76 Z1430 76),(R Z5045 u14 14),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2083,Z5562,Z2083,Z2083⟩,⟨(R u57 Z2938 57),Z6799,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z799,Z4486,Z799,Z799⟩,⟨Z1659,(R Z5170 u84 84),Z1659,Z1659⟩,⟨(R u62 Z2356 62),Z5645,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3378,(R (R Z6999 u28 28) u52 52),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R Z7143 u52 52),(R u65 Z21 65)⟩,⟨Z864,(R Z4554 u106 106),Z864,Z864⟩,⟨Z1726,Z5219,Z1726,Z1726⟩,⟨(R u127 Z2433 127),Z5672,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R Z271 u14 14),Z3733,Z7302,(R Z271 u14 14)⟩,⟨Z1087,Z4724,Z1087,Z1087⟩,⟨(R Z1866 u108 108),Z5423,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2635 u52 52),(R Z5766 u106 106),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4064 u14 14),(R Z7564 u52 52),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),(R Z4991 u14 14),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2007 71),Z5501,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2826,(R Z6195 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z679,Z4362,(R Z7741 u28 28),Z679⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5096 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u44 Z2198 44),Z5591,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u57 Z3022 57),Z6849,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3527,Z7197,(R u1 Z39 1)⟩,⟨Z917,(R Z4584 u106 106),Z917,Z917⟩,⟨Z1761,Z5245,Z1761,Z1761⟩,⟨(R u44 Z2465 44),Z5690,(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨(R u7 Z316 7),Z3784,Z7376,(R u7 Z316 7)⟩,⟨(R Z1124 u94 94),(R Z4923 u14 14),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1909,Z5441,Z1909,Z1909⟩,⟨(R Z2664 u123 123),Z5789,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4108 u14 14),Z7606,(R u90 Z483 90)⟩,⟨(R u90 Z1328 90),(R Z5010 u14 14),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2046,Z5525,Z2046,Z2046⟩,⟨(R u127 Z2862 127),(R Z6623 u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4424,Z7798,(R u7 Z713 7)⟩,⟨Z1584,(R Z5120 u84 84),Z1584,Z1584⟩,⟨(R u44 Z2250 44),(R Z5609 u106 106),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u126 Z3207 126),Z6911,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,Z7242,(R u65 Z71 65)⟩,⟨Z982,Z4632,Z982,Z982⟩,⟨Z1799,(R Z5271 u106 106),Z1799,Z1799⟩,⟨(R u57 Z2512 57),(R Z5714 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z333 71),Z3829,Z7443,(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R Z4955 u14 14),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1951,Z5460,Z1951,Z1951⟩,⟨(R Z2718 u84 84),Z5817,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4184 u84 84),(R Z7641 u52 52),(R u76 Z577 76)⟩,⟨Z1379,(R Z5029 u14 14),Z1379,Z1379⟩,⟨Z2071,(R Z5546 u106 106),Z2071,Z2071⟩,⟨Z2914,Z6756,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z751 71),Z4469,Z7826,(R u71 Z751 71)⟩,⟨(R Z1630 u64 64),(R Z5146 u84 84),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2332,Z5629,Z2332,Z2332⟩,⟨Z3335,(R Z6961 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3651,Z7271,(R u76 Z185 76)⟩,⟨Z1060,Z4667,Z1060,Z1060⟩,⟨(R u44 Z1827 44),Z5293,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2585 u54 54),Z5744,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 Z365 71),Z3866,Z7480,(R u71 Z365 71)⟩,⟨Z1203,(R Z4973 u14 14),Z1203,Z1203⟩,⟨Z1972,Z5478,Z1972,Z1972⟩,⟨(R Z2767 u125 125),Z5845,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4330 u106 106),(R Z7696 u28 28),(R Z620 u14 14)⟩,⟨(R u76 Z1439 76),(R Z5052 u14 14),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2100 57),Z5567,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2942 57),Z6810,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z803 76),Z4492,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1689 65),(R Z5176 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2377 126),Z5654,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,(R Z7020 u52 52),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3471,(R Z7156 u52 52),(R u65 Z26 65)⟩,⟨Z880,(R Z4561 u106 106),Z880,Z880⟩,⟨Z1732,Z5227,Z1732,Z1732⟩,⟨Z2438,Z5676,Z2438,Z2438⟩⟩,⟨⟨Z289,Z3739,Z7324,Z289⟩,⟨(R Z1098 u54 54),(R (R Z4908 u14 14) u84 84),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R Z1870 u108 108),Z5428,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2642,(R Z5771 u106 106),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z431 65),(R Z4080 u14 14),Z7580,(R u65 Z431 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4995 u14 14),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u71 Z2016 71),Z5509,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2832,Z6419,Z2832,Z2832⟩⟩,⟨⟨Z685,(R Z4382 u106 106),(R (R Z7752 u28 28) u52 52),Z685⟩,⟨(R u62 Z1504 62),(R Z5102 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2230,Z5595,Z2230,Z2230⟩,⟨Z3071,Z6860,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3534,(R Z7205 u28 28),(R u1 Z43 1)⟩,⟨Z938,Z4594,Z938,Z938⟩,⟨Z1765,Z5250,Z1765,Z1765⟩,⟨(R Z2478 u64 64),Z5695,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z3792,Z7382,(R u71 Z320 71)⟩,⟨Z1129,(R (R Z4927 u14 14) u106 106),Z1129,Z1129⟩,⟨Z1921,Z5446,Z1921,Z1921⟩,⟨Z2695,Z5794,Z2695,Z2695⟩⟩,⟨⟨(R Z515 u12 12),(R Z4122 u84 84),Z7613,(R Z515 u12 12)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5015 u14 14) u106 106),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2053,Z5529,Z2053,Z2053⟩,⟨(R u127 Z2869 127),(R Z6729 u52 52),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4431 u106 106),(R Z7806 u52 52),(R u7 Z720 7)⟩,⟨Z1591,(R Z5129 u84 84),Z1591,Z1591⟩,⟨(R u44 Z2259 44),(R Z5613 u106 106),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z6925,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3615,Z7247,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z4640,Z1023,Z1023⟩,⟨Z1808,(R Z5275 u106 106),Z1808,Z1808⟩,⟨(R u121 Z2538 121),Z5723,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3835,(R Z7459 u52 52),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z4959 u14 14),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1955,(R Z5465 u106 106),Z1955,Z1955⟩,⟨(R Z2740 u54 54),Z5821,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4214 u106 106),Z7660,(R u76 Z584 76)⟩,⟨(R Z1391 u123 123),(R Z5034 u14 14),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2075,Z5551,Z2075,Z2075⟩,⟨Z2923,Z6772,Z2923,Z2923⟩⟩,⟨⟨(R Z783 u12 12),(R Z4474 u106 106),Z7834,(R Z783 u12 12)⟩,⟨Z1638,(R (R Z5153 u84 84) u106 106),Z1638,Z1638⟩,⟨(R Z2342 u125 125),Z5634,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3352,Z6974,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3675,Z7277,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,Z4686,Z1070,Z1070⟩,⟨(R u44 Z1836 44),Z5299,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2599,(R Z5753 u106 106),Z2599,Z2599⟩⟩,⟨⟨(R u71 Z369 71),Z3875,(R Z7491 u28 28),(R u71 Z369 71)⟩,⟨Z1217,(R Z4977 u14 14),Z1217,Z1217⟩,⟨Z1976,Z5483,Z1976,Z1976⟩,⟨(R u126 Z2800 126),Z5855,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z629,Z4338,Z7715,Z629⟩,⟨Z1455,(R (R Z5063 u84 84) u106 106),Z1455,Z1455⟩,⟨(R u121 Z2125 121),Z5573,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2946 57),(R Z6819 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4508,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),(R Z5187 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2390 126),Z5658,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3412,Z7030,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3422,(R Z7105 u52 52),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),Z4526,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,Z5210,Z1706,Z1706⟩,⟨Z2403,(R Z5664 u106 106),Z2403,Z2403⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3692,(R Z7285 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,Z4702,Z1076,Z1076⟩,⟨Z1851,Z5308,Z1851,Z1851⟩,⟨(R Z2611 u122 122),(R Z5758 u106 106),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u1 Z392 1),Z3881,(R Z7520 u52 52),(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),(R Z4983 u14 14),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1987 7),Z5489,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2812 126),Z5866,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z641,Z4352,(R Z7725 u52 52),Z641⟩,⟨Z1470,(R Z5071 u84 84),Z1470,Z1470⟩,⟨Z2145,Z5581,Z2145,Z2145⟩,⟨(R u121 Z2963 121),(R Z6837 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3510,Z7183,(R u65 Z31 65)⟩,⟨Z897,(R Z4568 u106 106),Z897,Z897⟩,⟨Z1744,Z5235,Z1744,Z1744⟩,⟨(R u127 Z2444 127),Z5682,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z295,Z3763,Z7346,Z295⟩,⟨Z1108,(R (R Z4913 u14 14) u84 84),Z1108,Z1108⟩,⟨Z1898,Z5434,Z1898,Z1898⟩,⟨Z2651,(R Z5777 u106 106),Z2651,Z2651⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4088 u14 14),(R Z7589 u28 28),(R (R Z464 u12 12) u26 26)⟩,⟨(R u121 Z1276 121),(R Z5000 u14 14),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2023 71),Z5517,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2854,(R Z6495 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R Z701 u94 94),Z4396,(R Z7762 u28 28),(R Z701 u94 94)⟩,⟨Z1558,(R Z5111 u84 84),Z1558,Z1558⟩,⟨(R (R Z2240 u108 108) u123 123),Z5601,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),Z6875,(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,(R Z7228 u28 28),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),Z4612,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1790,Z5256,Z1790,Z1790⟩,⟨(R (R Z2501 u108 108) u128 128),Z5702,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z3808,(R Z7409 u52 52),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R Z4932 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1928,Z5451,Z1928,Z1928⟩,⟨Z2704,Z5800,Z2704,Z2704⟩⟩,⟨⟨(R u76 Z523 76),(R Z4156 u84 84),(R Z7630 u52 52),(R u76 Z523 76)⟩,⟨(R Z1364 u28 28),(R Z5021 u14 14),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2061,Z5538,Z2061,Z2061⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6741,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4442,(R Z7817 u52 52),(R u71 Z739 71)⟩,⟨(R u127 Z1598 127),(R Z5134 u84 84),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2316,Z5619,Z2316,Z2316⟩,⟨Z3319,Z6938,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3632,Z7260,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,Z4651,Z1046,Z1046⟩,⟨Z1817,Z5285,Z1817,Z1817⟩,⟨(R u121 Z2548 121),Z5730,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3854,(R Z7466 u52 52),(R u7 Z342 7)⟩,⟨Z1191,(R Z4966 u14 14),Z1191,Z1191⟩,⟨Z1962,(R Z5470 u106 106),Z1962,Z1962⟩,⟨Z2749,Z5830,Z2749,Z2749⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4228,Z7673,(R (R u76 Z595 76) u108 108)⟩,⟨(R u90 Z1424 90),(R Z5040 u14 14),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2080,Z5559,Z2080,Z2080⟩,⟨(R Z2930 u128 128),Z6794,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u76 Z796 76),Z4482,Z7847,(R u76 Z796 76)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5163 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2348,Z5640,Z2348,Z2348⟩,⟨Z3373,Z6985,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3428,(R Z7126 u52 52),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z4544,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1720,Z5214,Z1720,Z1720⟩,⟨(R u127 Z2430 127),(R Z5668 u106 106),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R Z268 u14 14),Z3708,Z7296,(R Z268 u14 14)⟩,⟨Z1081,Z4714,Z1081,Z1081⟩,⟨Z1860,Z5420,Z1860,Z1860⟩,⟨Z2630,(R Z5763 u106 106),Z2630,Z2630⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4052 u14 14) u84 84),(R Z7530 u28 28),(R u65 Z418 65)⟩,⟨(R Z1234 u84 84),(R Z4987 u14 14),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u7 Z1995 7),Z5496,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2818 126),(R Z6023 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z649,Z4356,(R Z7736 u28 28),Z649⟩,⟨Z1485,(R Z5093 u84 84),Z1485,Z1485⟩,⟨Z2189,(R Z5588 u106 106),Z2189,Z2189⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6843 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3521,Z7193,(R u1 Z36 1)⟩,⟨Z909,(R Z4578 u106 106),Z909,Z909⟩,⟨Z1757,Z5240,Z1757,Z1757⟩,⟨(R u44 Z2459 44),Z5687,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R u7 Z304 7),Z3780,Z7370,(R u7 Z304 7)⟩,⟨Z1118,(R (R Z4918 u14 14) u84 84),Z1118,Z1118⟩,⟨Z1903,Z5438,Z1903,Z1903⟩,⟨(R Z2660 u123 123),(R Z5783 u106 106),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4095 u14 14),(R (R Z7595 u28 28) u52 52),(R u90 Z472 90)⟩,⟨(R u90 Z1316 90),(R Z5005 u14 14),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2041,(R Z5522 u106 106),Z2041,Z2041⟩,⟨Z2858,(R Z6549 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z705,Z4412,(R Z7780 u52 52),Z705⟩,⟨Z1581,(R (R Z5117 u84 84) u106 106),Z1581,Z1581⟩,⟨(R u44 Z2245 44),Z5605,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u62 Z3183 62),Z6906,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,Z7239,(R u65 Z68 65)⟩,⟨Z971,Z4622,Z971,Z971⟩,⟨Z1794,(R Z5268 u106 106),Z1794,Z1794⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z5709 u106 106),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z3826,Z7436,(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R Z4952 u14 14),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1945 u54 54),Z5456,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R Z2715 u84 84),Z5811,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4176 u84 84),Z7636,(R u76 Z573 76)⟩,⟨Z1369,(R Z5025 u14 14),Z1369,Z1369⟩,⟨Z2068,(R Z5543 u106 106),Z2068,Z2068⟩,⟨Z2907,Z6747,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z746 71),Z4460,Z7822,(R u71 Z746 71)⟩,⟨Z1614,(R Z5141 u84 84),Z1614,Z1614⟩,⟨Z2321,Z5625,Z2321,Z2321⟩,⟨Z3327,Z6943,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3645,Z7266,(R Z163 u12 12)⟩,⟨Z1054,Z4662,Z1054,Z1054⟩,⟨Z1822,Z5289,Z1822,Z1822⟩,⟨Z2560,Z5736,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z362 71),Z3861,Z7473,(R u71 Z362 71)⟩,⟨Z1199,(R Z4970 u14 14),Z1199,Z1199⟩,⟨Z1968,Z5475,Z1968,Z1968⟩,⟨Z2761,Z5839,Z2761,Z2761⟩⟩,⟨⟨Z599,Z4248,(R Z7691 u28 28),Z599⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5048 u14 14),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u57 Z2086 57),Z5563,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2939 57),(R Z6804 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z800,Z4488,Z800,Z800⟩,⟨(R u1 Z1663 1),(R Z5172 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2360 62),Z5648,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3380,Z7009,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3447,(R Z7150 u52 52),(R u65 Z22 65)⟩,⟨Z868,(R Z4556 u106 106),Z868,Z868⟩,⟨Z1729,Z5220,Z1729,Z1729⟩,⟨Z2434,Z5673,Z2434,Z2434⟩⟩,⟨⟨Z285,Z3735,Z7304,Z285⟩,⟨Z1088,(R (R Z4904 u14 14) u84 84),Z1088,Z1088⟩,⟨Z1867,Z5424,Z1867,Z1867⟩,⟨(R Z2637 u52 52),(R Z5768 u106 106),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4068 u14 14),(R Z7568 u28 28),(R u65 Z427 65)⟩,⟨(R u57 Z1251 57),(R (R Z4992 u14 14) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u71 Z2010 71),Z5503,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2828,(R Z6255 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z680,Z4364,(R Z7743 u28 28),Z680⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5097 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2207,Z5592,Z2207,Z2207⟩,⟨(R u57 Z3032 57),Z6856,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3528,Z7199,(R u1 Z40 1)⟩,⟨Z922,Z4590,Z922,Z922⟩,⟨(R Z1762 u106 106),Z5247,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u44 Z2467 44),Z5691,(R u44 Z2467 44),(R u44 Z2467 44)⟩⟩,⟨⟨(R u7 Z317 7),Z3786,Z7377,(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),(R Z4924 u14 14),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1914,Z5443,Z1914,Z1914⟩,⟨(R Z2665 u123 123),Z5791,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z493,(R Z4112 u14 14),Z7607,Z493⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5012 u14 14) u106 106),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2047,Z5526,Z2047,Z2047⟩,⟨(R u127 Z2865 127),Z6653,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z714 7),Z4428,Z7800,(R u7 Z714 7)⟩,⟨(R u127 Z1586 127),(R Z5125 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u44 Z2253 44),(R Z5610 u106 106),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6912,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3610,Z7243,Z87⟩,⟨(R (R Z992 u28 28) u52 52),Z4634,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1802,(R Z5272 u106 106),Z1802,Z1802⟩,⟨(R u57 Z2518 57),(R Z5715 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z334,Z3830,(R Z7448 u28 28),Z334⟩,⟨(R u71 Z1165 71),(R (R Z4956 u14 14) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1952,Z5461,Z1952,Z1952⟩,⟨Z2719,Z5818,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z578 76),Z4200,(R Z7646 u28 28),(R u76 Z578 76)⟩,⟨Z1384,(R Z5031 u14 14),Z1384,Z1384⟩,⟨Z2072,(R Z5547 u106 106),Z2072,Z2072⟩,⟨Z2916,Z6757,Z2916,Z2916⟩⟩,⟨⟨Z758,Z4471,(R Z7830 u52 52),Z758⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5148 u84 84) u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2334,Z5630,Z2334,Z2334⟩,⟨Z3339,Z6963,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3663,Z7272,(R Z190 u84 84)⟩,⟨Z1062,Z4668,Z1062,Z1062⟩,⟨(R u44 Z1829 44),Z5294,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2586 u52 52) u54 54),Z5745,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z366 71),Z3868,(R Z7481 u52 52),(R u71 Z366 71)⟩,⟨Z1205,(R Z4974 u14 14),Z1205,Z1205⟩,⟨Z1973,Z5479,Z1973,Z1973⟩,⟨(R Z2769 u125 125),Z5847,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4331 u106 106),Z7700,(R Z621 u14 14)⟩,⟨Z1447,(R Z5054 u14 14),Z1447,Z1447⟩,⟨(R u57 Z2102 57),Z5568,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2943 57),Z6811,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z804,Z4500,Z804,Z804⟩,⟨(R u65 Z1692 65),(R Z5179 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2382 126),Z5655,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3386,Z7021,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3472,Z7157,(R u65 Z27 65)⟩,⟨Z883,(R Z4562 u106 106),Z883,Z883⟩,⟨Z1734,Z5228,Z1734,Z1734⟩,⟨(R u127 Z2439 127),Z5677,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨Z290,Z3741,(R Z7330 u52 52),Z290⟩,⟨(R Z1100 u54 54),(R (R Z4909 u14 14) u84 84),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1871,Z5429,Z1871,Z1871⟩,⟨Z2643,(R Z5772 u106 106),Z2643,Z2643⟩⟩,⟨⟨Z436,(R (R Z4081 u14 14) u106 106),Z7581,Z436⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4996 u14 14),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u71 Z2018 71),Z5510,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2850 u63 63),(R Z6443 u52 52),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z687,(R Z4384 u106 106),(R Z7753 u28 28),Z687⟩,⟨(R u62 Z1509 62),(R Z5103 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2233,Z5596,Z2233,Z2233⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6861 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,Z7208,(R u1 Z44 1)⟩,⟨Z940,Z4595,Z940,Z940⟩,⟨Z1773,Z5251,Z1773,Z1773⟩,⟨Z2482,Z5696,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z321 71),Z3801,Z7383,(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z4928 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1922,Z5447,Z1922,Z1922⟩,⟨Z2697,Z5796,Z2697,Z2697⟩⟩,⟨⟨(R Z518 u12 12),(R Z4136 u84 84),(R Z7616 u52 52),(R Z518 u12 12)⟩,⟨Z1341,(R (R Z5016 u14 14) u106 106),Z1341,Z1341⟩,⟨Z2055,Z5530,Z2055,Z2055⟩,⟨Z2874,Z6731,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z722 7),(R Z4432 u106 106),Z7809,(R u7 Z722 7)⟩,⟨(R u127 Z1592 127),(R Z5130 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2295,(R Z5614 u106 106),Z2295,Z2295⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z6926,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3616,(R Z7250 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,Z4642,Z1032,Z1032⟩,⟨Z1813,Z5277,Z1813,Z1813⟩,⟨(R u121 Z2541 121),Z5725,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3837,Z7461,(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z4960 u14 14),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1956,(R Z5466 u106 106),Z1956,Z1956⟩,⟨(R Z2741 u54 54),Z5823,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4215 u106 106),(R Z7665 u52 52),(R u76 Z586 76)⟩,⟨(R Z1392 u123 123),(R Z5036 u14 14),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2076,Z5552,Z2076,Z2076⟩,⟨(R Z2925 u128 128),Z6785,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u76 Z785 76),(R Z4475 u106 106),(R Z7835 u52 52),(R u76 Z785 76)⟩,⟨Z1640,(R (R Z5154 u84 84) u106 106),Z1640,Z1640⟩,⟨(R Z2344 u125 125),Z5635,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3353,Z6975,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3677,Z7278,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,Z4688,Z1072,Z1072⟩,⟨Z1845,Z5301,Z1845,Z1845⟩,⟨Z2602,(R Z5754 u106 106),Z2602,Z2602⟩⟩,⟨⟨(R u71 Z370 71),Z3876,Z7493,(R u71 Z370 71)⟩,⟨Z1222,(R Z4979 u14 14),Z1222,Z1222⟩,⟨Z1977,Z5484,Z1977,Z1977⟩,⟨(R u126 Z2803 126),Z5858,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z631,Z4340,(R Z7716 u52 52),Z631⟩,⟨Z1459,(R Z5064 u84 84),Z1459,Z1459⟩,⟨(R u121 Z2126 121),Z5575,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),Z6822,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4514 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),(R Z5188 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2394 126),Z5659,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3413,Z7046,Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40245 ok40245)
