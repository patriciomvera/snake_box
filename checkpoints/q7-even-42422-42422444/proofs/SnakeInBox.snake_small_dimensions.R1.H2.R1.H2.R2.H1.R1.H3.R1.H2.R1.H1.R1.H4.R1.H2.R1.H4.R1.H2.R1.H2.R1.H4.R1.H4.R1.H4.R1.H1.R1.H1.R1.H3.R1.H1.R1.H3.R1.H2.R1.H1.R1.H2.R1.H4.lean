import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s29169 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026930675263766600) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 9150638997438796218412) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 6493929528659879837704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773485231) (lf 6494019610548032061466) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 900799099506311300) (lf 981884780365135896) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611185293) (lf 1144016568389730362) (lf 11611185293) (lf 11611185293)) (node (lf 101553901350691461298487312) (lf 909828288926007304) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3260681) (lf 7453340383171314171946) (lf 3260681) (lf 3260681))) (node (node (lf 5436219409) (lf 1144042956669141016) (lf 5436219409) (lf 5436219409)) (node (lf 855785096552530086) (lf 1144042956669141056) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101272265) (lf 7305604284502109274124) (lf 15101272265) (lf 15101272265)) (lf 3277151)) (node (node (lf 120407194837147) (lf 9371927859933582409756) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042086981) (lf 9372062998708729348180) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 855785094202769428) (lf 57731139018789) (lf 57731139018789)) (lf 819749693805658123))) (node (node (node (lf 1204359) (lf 1080983766665396314) (lf 1204359) (lf 1204359)) (node (lf 1433767) (lf 1026920777310011446) (lf 1433767) (lf 1433767)) (node (lf 1679437) (lf 7010456377123196321800) (lf 1679437) (lf 1679437)) (node (lf 132507124760752) (lf 7305793443383040573466) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 81000833945388945089052676) (lf 1116994970222805016) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 8412697184591615311930) (lf 16040468655) (lf 16040468655)) (node (lf 8855446076609906966728) (lf 972885280778911752) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3227927) (lf 936853188446388286) (lf 3227927) (lf 3227927))) (node (node (lf 14161191059) (lf 7527091322972686172188) (lf 14161191059) (lf 14161191059)) (node (lf 12550824091) (lf 9371900862525073948744) (lf 12550824091) (lf 12550824091)) (node (lf 122610245001371) (lf 8781442889593360089100) (lf 122610245001371) (lf 122610245001371)) (lf 85771235328024)) (node (node (lf 10537361557) (lf 7527091331768779194412) (lf 10537361557) (lf 10537361557)) (node (lf 117111747289221) (lf 8855464099248444571744) (lf 117111747289221) (lf 117111747289221)) (node (lf 15973761190) (lf 972888580119150612) (lf 15973761190) (lf 15973761190)) (lf 100064618348598))) (node (node (node (lf 2483134469) (lf 1117021359777448042) (lf 2483134469) (lf 2483134469)) (node (lf 101166882275464) (lf 8043735279319965663286) (lf 101166882275464) (lf 101166882275464)) (node (lf 112713499443340) (lf 8781388844198808289288) (lf 112713499443340) (lf 112713499443340)) (node (lf 8523800631) (lf 828759099465662500) (lf 8523800631) (lf 8523800631))) (node (node (lf 253963) (lf 1053952271081603096) (lf 253963) (lf 253963)) (node (lf 11879686289) (lf 1053952271081603136) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 936823496263729160) (lf 14698569923) (lf 14698569923)) (node (lf 3211559) (lf 972885284402790462) (lf 3211559) (lf 3211559))) (node (node (lf 85771907383428) (lf 954848888547180572) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823216705591) (lf 8855491107652069310536) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114603743) (lf 828744804740546580) (lf 17114603743) (lf 17114603743)) (lf 123154362794008)) (node (node (lf 12819095707) (lf 1026915279751872556) (lf 12819095707) (lf 12819095707)) (node (lf 1646791) (lf 5534653800828964536328) (lf 1646791) (lf 1646791)) (node (lf 131407411962059) (lf 7305649325995941199894) (lf 131407411962059) (lf 131407411962059)) (lf 900822189384204346))) (node (node (node (lf 1105927) (lf 819749693805658136) (lf 1105927) (lf 1105927)) (node (lf 8633913991695749628042) (lf 8855464076158700388406) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040730831) (lf 7674611221371986198536) (lf 16040730831) (lf 16040730831)) (node (lf 140203773386943) (lf 118759605190694) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1302663) (lf 1008926169741606936) (lf 1302663) (lf 1302663)) (node (lf 409636) (lf 1144030862041055296) (lf 409636) (lf 409636)) (node (lf 14967054547) (lf 7453151215494289850380) (lf 14967054547) (lf 14967054547)) (node (lf 3162439) (lf 999906876395864132) (lf 3162439) (lf 3162439))) (node (node (lf 819742003734659206) (lf 8412634117704157593628) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4765294659) (lf 9372026965513663807564) (lf 4765294659) (lf 4765294659)) (node (lf 15101313240) (lf 693635713455046676) (lf 15101313240) (lf 15101313240)) (lf 819740903416971292)) (node (node (lf 10625756948515482959888) (lf 9371864818334892130348) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 110514274869385) (lf 5682263782215928414216) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503521126143666798638) (lf 7305793441184017317910) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 123151745286155)))) (node (node (node (node (lf 155659) (lf 1117002667811340360) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 9372062976718496792620) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 7305586267904576503816) (lf 113813212455107) (lf 113813212455107)) (node (lf 1974385) (lf 7674611231267590848538) (lf 1974385) (lf 1974385))) (node (node (lf 352267) (lf 1080963973643681816) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 8265042167208377647162) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573321) (lf 101164197412872) (lf 123709085573321) (lf 123709085573321)) (node (lf 3195149) (lf 891806191687614506) (lf 3195149) (lf 3195149))) (node (node (lf 11879456905) (lf 6715389547731715719196) (lf 11879456905) (lf 11879456905)) (node (lf 855784546461073558) (lf 7822338331533634011208) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136904298930389) (lf 7010501415318493364236) (lf 136904298930389) (lf 136904298930389)) (lf 3342697)) (node (node (lf 120409073901723) (lf 9150593952646429409308) (lf 120409073901723) (lf 120409073901723)) (node (lf 117111478853827) (lf 9150593986731289870426) (lf 117111478853827) (lf 117111478853827)) (node (lf 57181383196708) (lf 972881983049285652) (lf 57181383196708) (lf 57181383196708)) (lf 918828891043889196))) (node (node (node (lf 1335435) (lf 1026943869403299936) (lf 1335435) (lf 1335435)) (node (lf 12416508069) (lf 7822320307239519846454) (lf 12416508069) (lf 12416508069)) (node (lf 44535388872717) (lf 7674539163777948139528) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 7453376403172240179226) (lf 974931) (lf 974931))) (node (node (lf 112710479126669) (lf 119852807749656) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226791) (lf 9150593969139103825978) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609906933904) (lf 7453376393276635529224) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3162395) (lf 107764488405060) (lf 3162395) (lf 3162395))) (node (node (lf 12013756563) (lf 8633895967397272535068) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 8855419050058031251528) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410617757850) (lf 7305766414088694906892) (lf 120410617757850) (lf 120410617757850)) (lf 102258473893899)) (node (node (lf 1302559) (lf 8412535047308448284716) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 9371999954911015813216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642341) (lf 936830093333495828) (lf 66528037642341) (lf 66528037642341)) (lf 900819985864507403))) (node (node (node (lf 4630814725) (lf 774704900767711256) (lf 4630814725) (lf 4630814725)) (node (lf 58827831894059) (lf 8855392018564662329398) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 7231871349203642138632) (lf 5436465223) (lf 5436465223)) (node (lf 991350) (lf 792723701350400036) (lf 991350) (lf 991350))) (node (node (lf 385055) (lf 954875276826345496) (lf 385055) (lf 385055)) (node (lf 1466419) (lf 1008918473160097856) (lf 1466419) (lf 1466419)) (node (lf 5704925204) (lf 999873891047030792) (lf 5704925204) (lf 5704925204)) (node (lf 3326247) (lf 118760007335998) (lf 3326247) (lf 3326247))) (node (node (lf 954848892909928580) (lf 1080949679992602652) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200551866543) (lf 9372026963314640552008) (lf 140200551866543) (lf 140200551866543)) (node (lf 14967070927) (lf 7674521155976508391444) (lf 14967070927) (lf 14967070927)) (lf 125353654517784)) (node (node (lf 14966841503) (lf 7527172396562072010796) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 6493884492663606050824) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857656139978) (lf 7305703369191469744150) (lf 130857656139978) (lf 130857656139978)) (lf 1080966172666970123))) (node (node (node (lf 581639) (lf 918828887084204056) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 9150639002936354357302) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 828759097586614280) (lf 14966972615) (lf 14966972615)) (node (lf 140203706269886) (lf 972885282792177702) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1695903) (lf 1117012562409111576) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 1080983764853276736) (lf 1499191) (lf 1499191)) (node (lf 14967054487) (lf 666609717644263436) (lf 14967054487) (lf 14967054487)) (node (lf 3293511) (lf 999917877820375110) (lf 3293511) (lf 3293511))) (node (node (lf 1677893641) (lf 8043735265026314502172) (lf 1677893641) (lf 1677893641)) (node (lf 13624713411) (lf 8412724220483030745172) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 7674584206371291693076) (lf 1859683) (lf 1859683)) (lf 900805696709787676)) (node (node (lf 2885984291) (lf 9371900847131911159852) (lf 2885984291) (lf 2885984291)) (node (lf 119311039013061) (lf 7010429355525432049672) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175194347) (lf 972886381230080022) (lf 16175194347) (lf 16175194347)) (lf 136348502523968)))) (node (node (node (node (lf 548883) (lf 1144024265844047944) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 8264979114614571089974) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314784459) (lf 8191029983444245594120) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129454063665) (lf 972874286870429722) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1400971) (lf 900822184887795736) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 9150485882748046737466) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579145) (lf 7453340364479616499720) (lf 132505178579145) (lf 132505178579145)) (node (lf 3162383) (lf 7674728336952530599984) (lf 3162383) (lf 3162383))) (node (node (lf 1204243) (lf 7822194192156302082076) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 8855355999663247949896) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 828755799320117260) (lf 1794139) (lf 1794139)) (lf 3342703)) (node (node (lf 8043618172539944263818) (lf 9150611967044938924060) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125908377182403) (lf 9150612001129799385178) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909249589412) (lf 972885281584218132) (lf 125909249589412) (lf 125909249589412)) (lf 1008900883591462956))) (node (node (node (lf 1597603) (lf 1117015861950873696) (lf 1597603) (lf 1597603)) (node (lf 12416508041) (lf 8633977046484216512566) (lf 12416508041) (lf 12416508041)) (node (lf 43985633050636) (lf 6272631650169745866760) (lf 43985633050636) (lf 43985633050636)) (node (lf 679987) (lf 936833391868379162) (lf 679987) (lf 679987))) (node (node (lf 7526974222789667537028) (lf 131948912050200) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 9150666026733141884986) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107586627) (lf 891787499989942280) (lf 6107586627) (lf 6107586627)) (node (lf 3293467) (lf 118760813297738) (lf 3293467) (lf 3293467))) (node (node (lf 15944596496403) (lf 837755296893321244) (lf 15944596496403) (lf 15944596496403)) (node (lf 1417373) (lf 8634085142770878251080) (lf 1417373) (lf 1417373)) (node (lf 69825498701903) (lf 972888579582279692) (lf 69825498701903) (lf 69825498701903)) (lf 109960223064088)) (node (node (lf 778271) (lf 7379535393577343860780) (lf 778271) (lf 778271)) (node (lf 8412670172896167501956) (lf 9150639028225121796196) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1621361844068098148) (lf 999880488116797460) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 1026920777309929483))) (node (node (node (lf 13221568645) (lf 900805692213133336) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 8412697182392592056374) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 8191102041038283653128) (lf 6375989323) (lf 6375989323)) (node (lf 16711876792) (lf 118759605174308) (lf 16711876792) (lf 16711876792))) (node (node (lf 1187979) (lf 1117004865827602456) (lf 1187979) (lf 1187979)) (node (lf 417811) (lf 1117004865827602496) (lf 417811) (lf 417811)) (node (lf 119311307530389) (lf 6051198665889813790732) (lf 119311307530389) (lf 119311307530389)) (node (lf 3309867) (lf 891820485338775620) (lf 3309867) (lf 3309867))) (node (node (lf 30238650343447) (lf 8043681221830785957916) (lf 30238650343447) (lf 30238650343447)) (node (lf 860289795624386718) (lf 9371900864724097204300) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 17114587343) (lf 6125012668180596998164) (lf 17114587343) (lf 17114587343)) (lf 136348502523928)) (node (node (lf 4362330137) (lf 8412616112101741101100) (lf 4362330137) (lf 4362330137)) (node (lf 44535120453641) (lf 7305541231908302716936) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071985919098699946) (lf 909828289865531414) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1144016568389681163))) (node (node (node (lf 1630343) (lf 1026915279751708696) (lf 1630343) (lf 1630343)) (node (lf 26391299260428) (lf 900822184887844922) (lf 26391299260428) (lf 26391299260428)) (node (lf 53331750412361) (lf 7453277314084833198088) (lf 53331750412361) (lf 53331750412361)) (node (lf 3252619) (lf 972886382303821862) (lf 3252619) (lf 3252619))) (node (node (lf 139277) (lf 1080987063388209176) (lf 139277) (lf 139277)) (node (lf 101717107957927) (lf 1080987063388209216) (lf 101717107957927) (lf 101717107957927)) (node (lf 122060287918278) (lf 828744804203675660) (lf 122060287918278) (lf 122060287918278)) (node (lf 3244363) (lf 1071965570348154950) (lf 3244363) (lf 3244363))) (node (node (lf 50031738724379) (lf 8855392004271011168284) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 8634103163766457532500) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 7674593213570546450452) (lf 15369789635) (lf 15369789635)) (lf 1008892087766876188)) (node (node (lf 12013838499) (lf 8855419034664868462636) (lf 12013838499) (lf 12013838499)) (node (lf 972891882211819716) (lf 7674512142180183867400) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17114734831) (lf 118757322981398) (lf 17114734831) (lf 17114734831)) (lf 139646432968715)))) (node (node (node (node (lf 1138821) (lf 1080980468130512980) (lf 1138821) (lf 1138821)) (node (lf 1324083581831888902) (lf 9371783759039157452854) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 8634004080183119200394) (lf 6125012661583527231496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129386946608) (lf 7453340374375221149722) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 42333143965709) (lf 1008908577555300376) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449600047) (lf 8265096210403906191418) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353737) (lf 855758702970912776) (lf 132506252353737) (lf 132506252353737)) (node (lf 3293455) (lf 118759067811888) (lf 3293455) (lf 3293455))) (node (node (lf 5570224147) (lf 9150359765465805717532) (lf 5570224147) (lf 5570224147)) (node (lf 32438948806682) (lf 8412670170690432434248) (lf 32438948806682) (lf 32438948806682)) (node (lf 51683154018330) (lf 972870987395973132) (lf 51683154018330) (lf 51683154018330)) (lf 9059893259)) (node (node (lf 1946378253) (lf 9150666010240467468316) (lf 1946378253) (lf 1946378253)) (node (lf 125908377215173) (lf 9150666044325327929434) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040878247) (lf 972886381095862292) (lf 16040878247) (lf 16040878247)) (lf 1080958477629521964))) (node (node (node (lf 1409359877) (lf 1117018061242564708) (lf 1409359877) (lf 1409359877)) (node (lf 12416589961) (lf 7822338321638029361206) (lf 12416589961) (lf 12416589961)) (node (lf 114912724033677) (lf 7305649318299359805448) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 6494019616045590200356) (lf 1728691) (lf 1728691))) (node (node (lf 139275) (lf 954873077803057176) (lf 139275) (lf 139275)) (node (lf 11216124826914795126800) (lf 954873077803057216) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916691) (lf 8191264170624869285896) (lf 14295916691) (lf 14295916691)) (node (lf 3277089) (lf 114361558171728) (lf 3277089) (lf 3277089))) (node (node (lf 5704458261) (lf 8264979100320919928860) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956091) (lf 8634103157169387765832) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321435) (lf 118756651892748) (lf 15101321435) (lf 15101321435)) (lf 116557292929048)) (node (node (lf 4228112407) (lf 918828887084367916) (lf 4228112407) (lf 4228112407)) (node (lf 1468216364308684806) (lf 9150666053121420951658) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 61030076604459) (lf 7305604289999667413014) (lf 61030076604459) (lf 61030076604459)) (lf 1080963975456096310))) (node (node (node (lf 11074183301) (lf 1026906483658555416) (lf 11074183301) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 9371927874227233570870) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 7010528434717234380808) (lf 7449862223) (lf 7449862223)) (node (lf 69826908110942) (lf 1071946878650482724) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 1695889) (lf 1053958868151468056) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 1026937269984591936) (lf 12282388627) (lf 12282388627)) (node (lf 118761551708308) (lf 828743704692031500) (lf 118761551708308) (lf 118761551708308)) (node (lf 3309873) (lf 8191291225207982391364) (lf 3309873) (lf 3309873))) (node (node (lf 10256632915856606773254) (lf 8855337961075482624028) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1144019320927797406) (lf 9150593979034708475980) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510338129) (lf 7305604288900155785236) (lf 6510338129) (lf 6510338129)) (lf 139646432641035)) (node (node (lf 4362280977) (lf 8265060173910305767468) (lf 4362280977) (lf 4362280977)) (node (lf 57729259970569) (lf 8190984947447971807240) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856929839) (lf 101165136936982) (lf 62129856929839) (lf 62129856929839)) (lf 116557292929088))) (node (node (node (lf 9740205138888510980100) (lf 100059853537304) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611234469) (lf 1026922976333267002) (lf 11611234469) (lf 11611234469)) (node (lf 62128917192781) (lf 8781442887394336833544) (lf 62128917192781) (lf 62128917192781)) (node (lf 3350935) (lf 7010555475006696325162) (lf 3350935) (lf 3350935))) (node (node (lf 3288473609) (lf 1080989262411497496) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 1080989262411497536) (lf 101717107859607) (lf 101717107859607)) (node (lf 122059885166742) (lf 6125012663782550487052) (lf 122059885166742) (lf 122059885166742)) (node (lf 3178833) (lf 999913473465630800) (lf 3178833) (lf 3178833))) (node (node (lf 85232590831888008332066826) (lf 8412697168098940895260) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412128323) (lf 8855491114249139077204) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859747) (lf 972870987932844052) (lf 1859747) (lf 1859747)) (lf 1080949681536499740)) (node (node (lf 15235080355) (lf 8634085127377715462188) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 5682272789415183171592) (lf 1663051) (lf 1663051)) (node (lf 140203907735727) (lf 972867689800564762) (lf 140203907735727) (lf 140203907735727)) (lf 954873077803057163))))) (node (node (node (node (node (lf 155653) (lf 1026930675532202056) (lf 155653) (lf 155653)) (node (lf 6778363941) (lf 9371999926323713490988) (lf 6778363941) (lf 6778363941)) (node (lf 99740291179273090748661770) (lf 828744803935240200) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718415) (lf 828755800259641370) (lf 17114718415) (lf 17114718415))) (node (node (lf 1138699) (lf 1008906378532012056) (lf 1138699) (lf 1138699)) (node (lf 792728653582860428) (lf 7527172404258653405242) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461298454544) (lf 936849886690279432) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293449) (lf 972885283060613162) (lf 3293449) (lf 3293449))) (node (node (lf 9731940489) (lf 1117024657037197336) (lf 9731940489) (lf 9731940489)) (node (lf 855785096552530070) (lf 1117024657037197376) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 16711950553) (lf 7453178237092054122508) (lf 16711950553) (lf 16711950553)) (lf 3318163)) (node (node (lf 120407060603027) (lf 8412724189696705167388) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412128261) (lf 8412724223781565628506) (lf 46734412128261) (lf 46734412128261)) (node (lf 57181383442500) (lf 936849887495585812) (lf 57181383442500) (lf 57181383442500)) (lf 837764092583575563))) (node (node (node (lf 1335431) (lf 1117012563684425818) (lf 1335431) (lf 1335431)) (node (lf 1499303) (lf 1080963973643763766) (lf 1499303) (lf 1499303)) (node (lf 44535388921925) (lf 7231817306008113594376) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124760752) (lf 7674728324857902694426) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 81000834017446539126980612) (lf 1144016568389681176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 8855419042361449857082) (lf 11745452199) (lf 11745452199)) (node (lf 8265082710607389065360) (lf 8191237149027105013768) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3277079) (lf 118760007991358) (lf 3277079) (lf 3277079))) (node (node (lf 10403111059) (lf 7822239228152575868956) (lf 10403111059) (lf 10403111059)) (node (lf 12550758555) (lf 8265123239698251857992) (lf 12550758555) (lf 12550758555)) (node (lf 122060489244874) (lf 855785093665898508) (lf 122060489244874) (lf 122060489244874)) (lf 94567328481304)) (node (node (lf 10537361549) (lf 7822239236948668891180) (lf 10537361549) (lf 10537361549)) (node (lf 125907840311429) (lf 9150612004428334268512) (lf 125907840311429) (lf 125907840311429)) (node (lf 15168225446) (lf 909808495569223700) (lf 15168225446) (lf 15168225446)) (lf 100059853537291))) (node (node (node (lf 4630618117) (lf 1117024658043895920) (lf 4630618117) (lf 4630618117)) (node (lf 101166882259080) (lf 8265096208204882935862) (lf 101166882259080) (lf 101166882259080)) (node (lf 114362968211596) (lf 6272640657369000624136) (lf 114362968211596) (lf 114362968211596)) (node (lf 2039929) (lf 7010555471708161441828) (lf 2039929) (lf 2039929))) (node (node (lf 385035) (lf 1080973869248479256) (lf 385035) (lf 385035)) (node (lf 16174686381) (lf 1080973869248479296) (lf 16174686381) (lf 16174686381)) (node (lf 14698569875) (lf 999917873659625480) (lf 14698569875) (lf 14698569875)) (node (lf 3227943) (lf 7674737351848366751806) (lf 3227943) (lf 3227943))) (node (node (lf 954848892909928580) (lf 981870486714056732) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96111964126363120197550110) (lf 9150639012831959007304) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321375) (lf 7010438369321756573716) (lf 15101321375) (lf 15101321375)) (lf 123151744958475)) (node (node (lf 14966579355) (lf 1053936877918748716) (lf 14966579355) (lf 14966579355)) (node (lf 1630403) (lf 5682227753418909384712) (lf 1630403) (lf 1630403)) (node (lf 131407411962027) (lf 7305658333195195957270) (lf 131407411962027) (lf 131407411962027)) (lf 1026922976333217803))) (node (node (node (lf 73735) (lf 837764092583575576) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 9150611981338590085174) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 8191120055436793167880) (lf 13893198023) (lf 13893198023)) (node (lf 17114710238) (lf 972881984257245222) (lf 17114710238) (lf 17114710238))) (node (node (lf 1433735) (lf 1026940568519524376) (lf 1433735) (lf 1433735)) (node (lf 409620) (lf 1008926169741606976) (lf 409620) (lf 409620)) (node (lf 14564352199) (lf 7674512144379207122956) (lf 14564352199) (lf 14564352199)) (node (lf 3211591) (lf 909835983359918150) (lf 3211591) (lf 3211591))) (node (node (lf 1677910037) (lf 8633995046589074866204) (lf 1677910037) (lf 1677910037)) (node (lf 5033730115) (lf 8265123246295321624660) (lf 5033730115) (lf 5033730115)) (node (lf 15101313232) (lf 828752501322055700) (lf 15101313232) (lf 15101313232)) (lf 837755301926486044)) (node (node (lf 10625756967207314849808) (lf 8265096202707324796972) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 119311039013063) (lf 6124985639985762959368) (lf 119311039013063) (lf 119311039013063)) (node (lf 110621361578709332567638062) (lf 972885281718435862) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 125353386082368)))) (node (node (node (node (lf 286731) (lf 1117002668079775816) (lf 286731) (lf 286731)) (node (lf 11611185285) (lf 7379535399074901999670) (lf 11611185285) (lf 11611185285)) (node (lf 120410416455883) (lf 7453160220494521352200) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856913489) (lf 972870988335497242) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 614411) (lf 1116992771199516696) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 8412616119798322495546) (lf 4228259887) (lf 4228259887)) (node (lf 132505178595529) (lf 1071957875511640072) (lf 132505178595529) (lf 132505178595529)) (node (lf 3244301) (lf 8781541985277836836906) (lf 3244301) (lf 3244301))) (node (node (lf 14026940553) (lf 774704902110019612) (lf 14026940553) (lf 14026940553)) (node (lf 16711622839) (lf 8043699260418551283784) (lf 16711622839) (lf 16711622839)) (node (lf 136903762026697) (lf 7453223273088327909388) (lf 136903762026697) (lf 136903762026697)) (lf 3162479)) (node (node (lf 120409073868947) (lf 9371954881531346681884) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907571876035) (lf 9371954915616207143002) (lf 125907571876035) (lf 125907571876035)) (node (lf 125909316706469) (lf 7305793440084505690132) (lf 125909316706469) (lf 125909316706469)) (lf 918828891312324652))) (node (node (node (lf 1597579) (lf 1026943869671735392) (lf 1597579) (lf 1597579)) (node (lf 11208532105) (lf 8043681236124437119030) (lf 11208532105) (lf 11208532105)) (node (lf 43985633099844) (lf 972862191034384392) (lf 43985633099844) (lf 43985633099844)) (node (lf 974899) (lf 7674737332057157451802) (lf 974899) (lf 974899))) (node (node (lf 112711552868493) (lf 123151745286168) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 8855464078357723643962) (lf 16040452263) (lf 16040452263)) (node (lf 8855446076609772716176) (lf 7674737322161552801800) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3195163) (lf 936857586492899398) (lf 3195163) (lf 3195163))) (node (node (lf 14161240211) (lf 8855256896282189807644) (lf 14161240211) (lf 14161240211)) (node (lf 855786745484361882) (lf 9150566955237920948296) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 7674728317161321299980) (lf 999919527894007962) (lf 999919527894007962)) (lf 102263909990424)) (node (node (lf 253979) (lf 8855256905078282829868) (lf 253979) (lf 253979)) (node (lf 8412634141899923931268) (lf 9150666047623862812768) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227529) (lf 8781587009179482718228) (lf 62129454227529) (lf 62129454227529)) (lf 900819990360948790))) (node (node (node (lf 9463472261) (lf 819740897712504856) (lf 9463472261) (lf 9463472261)) (node (lf 58827831861283) (lf 9150539923744552026166) (lf 58827831861283) (lf 58827831861283)) (node (lf 6376005711) (lf 7305658325498614562824) (lf 6376005711) (lf 6376005711)) (node (lf 991336) (lf 855785095276511268) (lf 991336) (lf 991336))) (node (node (lf 647199) (lf 1008918473160097816) (lf 647199) (lf 647199)) (node (lf 450611) (lf 1026932871938015296) (lf 450611) (lf 450611)) (node (lf 46734747664404) (lf 1071931485487693832) (lf 46734747664404) (lf 46734747664404)) (node (lf 3162411) (lf 7453376426261984362564) (lf 3162411) (lf 3162411))) (node (node (lf 116558702747780) (lf 1116978477548437532) (lf 116558702747780) (lf 116558702747780)) (node (lf 140200551866527) (lf 9372062992111659581512) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114587355) (lf 972859992816402452) (lf 17114587355) (lf 17114587355)) (lf 128652189450264)) (node (node (lf 999903581552459926) (lf 7822320301741961707564) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729259987013) (lf 828739306377019400) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857656139946) (lf 972874286601994262) (lf 130857656139946) (lf 130857656139946)) (lf 1080966174479351866))) (node (node (node (lf 1122439) (lf 954857684640038936) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 9150666024534118629430) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 7010555456314998652936) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 882796793409601574) (lf 3187075) (lf 3187075))) (node (node (lf 1695919) (lf 1144034160575987736) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 1117012562409111616) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564253847) (lf 8781316788803793485836) (lf 14564253847) (lf 14564253847)) (node (lf 3342663) (lf 118760544206918) (lf 3342663) (lf 3342663))) (node (node (lf 1269787) (lf 8265096193911231774748) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 8855446078252865290324) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 972867689397911572) (lf 7181475939) (lf 7181475939)) (lf 954848891969896476)) (node (node (lf 2886000675) (lf 8265123224305089069100) (lf 2886000675) (lf 2886000675)) (node (lf 114912455598217) (lf 7231790284410349322248) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203907735787) (lf 8191246163922941165590) (lf 140203907735787) (lf 140203907735787)) (lf 136347495432203)))) (node (node (node (node (lf 548899) (lf 1080976070084001868) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 8412553067204515938358) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 675614717875765256) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129789796432) (lf 8781442897289941483546) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 1663115) (lf 918836583665713176) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 9371846811632964010042) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353741) (lf 7674701293364533772296) (lf 132506252353741) (lf 132506252353741)) (node (lf 3211535) (lf 972885283463266352) (lf 3211535) (lf 3211535))) (node (node (lf 1543675923) (lf 8264916049926136627228) (lf 1543675923) (lf 1543675923)) (node (lf 34088820293674) (lf 9150503904843137646664) (lf 34088820293674) (lf 34088820293674)) (node (lf 52232909840411) (lf 7010528436916257636364) (lf 52232909840411) (lf 52232909840411)) (lf 3252619)) (node (node (lf 8043618172539877081226) (lf 9371972895929856196636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111747322053) (lf 9371972930014716657754) (lf 117111747322053) (lf 117111747322053)) (node (lf 125909249589412) (lf 882786897804951572) (lf 125909249589412) (lf 125909249589412)) (lf 1008900880973791243))) (node (node (node (lf 7158066364012550996100) (lf 1117015862219309152) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589989) (lf 8855337975369133785142) (lf 12416589989) (lf 12416589989)) (node (lf 114912724082885) (lf 6493992579054663139336) (lf 114912724082885) (lf 114912724082885)) (node (lf 64877763379250) (lf 118757591416858) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 7527046280383705464964) (lf 136347495432216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695672337) (lf 9372026955618059157562) (lf 62125695672337) (lf 62125695672337)) (node (lf 1745107) (lf 8781541966586139164680) (lf 1745107) (lf 1745107)) (node (lf 3178785) (lf 111063023288394) (lf 3178785) (lf 3178785))) (node (node (lf 1946329107) (lf 7379535384781250838556) (lf 1946329107) (lf 1946329107)) (node (lf 12483657884) (lf 8855446071655795523656) (lf 12483657884) (lf 12483657884)) (node (lf 69825498701855) (lf 909804097522712588) (lf 69825498701855) (lf 69825498701855)) (lf 109960491499544)) (node (node (lf 2080595991) (lf 8264979109117012951084) (lf 2080595991) (lf 2080595991)) (node (lf 12027628456416746422278) (lf 9371999957110039068772) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1621357445551784008) (lf 6272586621870053474326) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 1026920779927552054))) (node (node (node (lf 10000375941) (lf 954848888546885656) (lf 10000375941) (lf 10000375941)) (node (lf 129205167038635) (lf 8634058111277509328950) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731147) (lf 747672311913824264) (lf 7449731147) (lf 7449731147)) (node (lf 16711876792) (lf 7674728330355460833316) (lf 16711876792) (lf 16711876792))) (node (node (lf 1187975) (lf 981901273039798296) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 1144026463994478656) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 6124985642184786214924) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178801) (lf 8781541999571487998020) (lf 3178801) (lf 3178801))) (node (node (lf 84022336846697872777953286) (lf 8265042150715703230492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1144019321196298414) (lf 9150566957436944203852) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 17114587295) (lf 6272586620770541846548) (lf 17114587295) (lf 17114587295)) (lf 136347495104523)) (node (node (lf 4362313753) (lf 8855337969871575646252) (lf 4362313753) (lf 4362313753)) (node (lf 57729259986953) (lf 7453115184498247565320) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 936849887629803542) (lf 1957999) (lf 1957999)) (lf 109955995140103))) (node (node (node (lf 1122313) (lf 1116987273641295896) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 954865381221597242) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434569) (lf 972874285662470152) (lf 62127843434569) (lf 62127843434569)) (node (lf 3260675) (lf 891803992664358950) (lf 3260675) (lf 3260675))) (node (node (lf 3288473613) (lf 1117015860944044056) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 1117015860944044096) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060287918230) (lf 7305586270103599759372) (lf 122060287918230) (lf 122060287918230)) (node (lf 3260747) (lf 936859780147445834) (lf 3260747) (lf 3260747))) (node (node (lf 50031738740763) (lf 9150539909450900865052) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 8855464092651374805076) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 972868788909555732) (lf 15369789603) (lf 15369789603)) (lf 1026906483658555403)) (node (node (lf 15235063971) (lf 9150566939844758159404) (lf 15235063971) (lf 15235063971)) (node (lf 936859236700815496) (lf 972858892499451912) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175194319) (lf 999881587628425238) (lf 16175194319) (lf 16175194319)) (lf 918844284475113544)))) (node (node (node (node (lf 1204357) (lf 1117009265149542484) (lf 1204357) (lf 1204357)) (node (lf 1324087980348203014) (lf 900819985864589366) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 8634058124478226456714) (lf 6272586614173472079880) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507191877809) (lf 972881983451938842) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 42333143932933) (lf 1026922976333217816) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879702699) (lf 8855392020763685584954) (lf 11879702699) (lf 11879702699)) (node (lf 123709085524113) (lf 7305793433487435923464) (lf 123709085524113) (lf 123709085524113)) (node (lf 3326223) (lf 882809992917844030) (lf 3326223) (lf 3326223))) (node (node (lf 10134659219) (lf 9371720694350722990108) (lf 10134659219) (lf 10134659219)) (node (lf 12819325107) (lf 8634031099575349706824) (lf 12819325107) (lf 12819325107)) (node (lf 50033282596890) (lf 8781415867995595816972) (lf 50033282596890) (lf 50033282596890)) (lf 123154362793995)) (node (node (lf 15944730714125) (lf 9372026939125384740892) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853765) (lf 9372026973210245202010) (lf 117111478853765) (lf 117111478853765)) (node (lf 15235342503) (lf 8191246162823429537812) (lf 15235342503) (lf 15235342503)) (lf 1116987273641295879))) (node (node (node (lf 2483101701) (lf 1144039658134208523) (lf 2483101701) (lf 2483101701)) (node (lf 101166882275492) (lf 8855355989767643299894) (lf 101166882275492) (lf 101166882275492)) (node (lf 114362968260804) (lf 7453223270889304653832) (lf 114362968260804) (lf 114362968260804)) (node (lf 15168323762) (lf 7010528450110397169700) (lf 15168323762) (lf 15168323762))) (node (node (lf 253969) (lf 981894675969933336) (lf 253969) (lf 253969)) (node (lf 11216124835161333678096) (lf 981894675969933376) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1794259) (lf 909801898499457032) (lf 1794259) (lf 1794259)) (node (lf 3195173) (lf 122060287705182) (lf 3195173) (lf 3195173))) (node (node (lf 5704491029) (lf 9150422815860589019164) (lf 5704491029) (lf 5704491029)) (node (lf 35738356211759) (lf 8855464086054305038408) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202833862875) (lf 1071975467966119948) (lf 140202833862875) (lf 140202833862875)) (lf 116557561364504)) (node (node (lf 6375596055) (lf 954857684640202796) (lf 6375596055) (lf 6375596055)) (node (lf 1468216364241534982) (lf 9372063010803357253738) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 60480320979018) (lf 972862191973908502) (lf 60480320979018) (lf 60480320979018)) (lf 1116992772475125814))) (node (node (node (lf 13221666949) (lf 1080949679992307736) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 8412724203990356328502) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 7231889363602151653384) (lf 14027448523) (lf 14027448523)) (node (lf 69826908110910) (lf 7305676356389798494246) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 1302667) (lf 1080980466318344216) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 1053958868151468096) (lf 12550824099) (lf 12550824099)) (node (lf 972894631594852500) (lf 7010429357724455305228) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3309887) (lf 936856481612562500) (lf 3309887) (lf 3309887))) (node (node (lf 10671546515) (lf 9150485866255372320796) (lf 10671546515) (lf 10671546515)) (node (lf 9371806279240076607646) (lf 8855491109851092566092) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6510329936) (lf 7453178241490100633620) (lf 6510329936) (lf 6510329936)) (lf 774704900767711243)) (node (node (lf 6509764625) (lf 8412634126500250615852) (lf 6509764625) (lf 6509764625)) (node (lf 57729796874249) (lf 630578721601978376) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438324303) (lf 7305766419586253045782) (lf 69826438324303) (lf 69826438324303)) (lf 116553870213131))) (node (node (node (lf 9740205143287027277830) (lf 900819985864507416) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11611234445) (lf 1053944574500143162) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192777) (lf 855785093397463048) (lf 62128917192777) (lf 62128917192777)) (node (lf 3178761) (lf 7453277332776530870314) (lf 3178761) (lf 3178761))) (node (node (lf 5435957257) (lf 1117018059967332376) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841255) (lf 1117018059967332416) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 6272586616372495335436) (lf 15101272277) (lf 15101272277)) (node (lf 3211601) (lf 122060287049822) (lf 3211601) (lf 3211601))) (node (node (lf 85232590957989897477251082) (lf 8634058096983858167836) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734412161093) (lf 9150639019429028773972) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442819) (lf 7674638249566820237332) (lf 15772442819) (lf 15772442819)) (lf 1080949681804935196)) (node (node (lf 12013887651) (lf 9150593961442522431532) (lf 12013887651) (lf 12013887651)) (node (lf 58829174317131) (lf 6051207670890045292552) (lf 58829174317131) (lf 58829174317131)) (node (lf 17114718443) (lf 6272640667264605274138) (lf 17114718443) (lf 17114718443)) (lf 954873081494143048))))) (node (node (node (node (node (lf 286725) (lf 1053952273028038728) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 9150666019036560490540) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385855918090) (lf 7010438362724686807048) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17114718383) (lf 7305676349792728727578) (lf 17114718383) (lf 17114718383))) (node (node (lf 106507) (lf 1026920777309929496) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 7822320309438543102010) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 118759604944904) (lf 123709085573325) (lf 123709085573325)) (node (lf 3326217) (lf 7674737340853250474026) (lf 3326217) (lf 3326217))) (node (node (lf 11879456909) (lf 1144046255204073496) (lf 11879456909) (lf 11879456909)) (node (lf 828762948696850582) (lf 1144046255204073536) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16711885001) (lf 972862191302819852) (lf 16711885001) (lf 16711885001)) (lf 3178857)) (node (node (lf 120409073885339) (lf 8634085118581622439964) (lf 120409073885339) (lf 120409073885339)) (node (lf 55530505150469) (lf 8634085152666482901082) (lf 55530505150469) (lf 55530505150469)) (node (lf 57181383442468) (lf 101165002719252) (lf 57181383442468) (lf 57181383442468)) (lf 94562295316491))) (node (node (node (lf 1597575) (lf 1144034161180262490) (lf 1597575) (lf 1597575)) (node (lf 12282290339) (lf 1116992771199598646) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921869) (lf 7305604282303086018568) (lf 44535388921869) (lf 44535388921869)) (node (lf 16174940336) (lf 972885281986871322) (lf 16174940336) (lf 16174940336))) (node (node (lf 81000834017453136398098442) (lf 109955995140120) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226795) (lf 9150566947541339553850) (lf 12819226795) (lf 12819226795)) (node (lf 8855378520966094717072) (lf 882780300735184904) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3293463) (lf 104465953521726) (lf 3293463) (lf 3293463))) (node (node (lf 12013723795) (lf 8264961085922410414108) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276699) (lf 8412697192288196706376) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060489244826) (lf 909828289194442764) (lf 122060489244826) (lf 122060489244826)) (lf 100064618266648)) (node (node (lf 10537312397) (lf 8043600165833586163756) (lf 10537312397) (lf 10537312397)) (node (lf 125908377182341) (lf 9371972933313251541088) (lf 125908377182341) (lf 125908377182341)) (node (lf 15973531814) (lf 972891878654083092) (lf 15973531814) (lf 15973531814)) (lf 900819985864507399))) (node (node (node (lf 2483200005) (lf 1117024658312331376) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 8412670160794827784246) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 828753600028393480) (lf 1695823) (lf 1695823)) (node (lf 8121139304) (lf 7453277329477995986980) (lf 8121139304) (lf 8121139304))) (node (node (lf 647179) (lf 1117002666804314136) (lf 647179) (lf 647179)) (node (lf 16174686353) (lf 1117002666804314176) (lf 16174686353) (lf 16174686353)) (node (lf 46734814781461) (lf 118756383457288) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260711) (lf 972886383914434622) (lf 3260711) (lf 3260711))) (node (node (lf 116558702747794) (lf 1026906483658850332) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015911309471) (lf 9371999941716876279880) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202833862863) (lf 7305586274501646270484) (lf 140202833862863) (lf 140202833862863)) (lf 123154631229464)) (node (node (lf 12819095703) (lf 1116987273641459756) (lf 12819095703) (lf 12819095703)) (node (lf 1695943) (lf 6051162634893771505672) (lf 1695943) (lf 1695943)) (node (lf 131407411765419) (lf 7305676347593705472022) (lf 131407411765419) (lf 131407411765419)) (lf 1026922978950807610))) (node (node (node (lf 188423) (lf 94562295316504) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 9371972910223507357750) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 765686710423339016) (lf 14966972619) (lf 14966972619)) (node (lf 17114710206) (lf 7305793449980110340134) (lf 17114710206) (lf 17114710206))) (node (node (lf 1695879) (lf 1053962166686400536) (lf 1695879) (lf 1695879)) (node (lf 3355738132) (lf 1026940568519524416) (lf 3355738132) (lf 3355738132)) (node (lf 14564352151) (lf 972858892767887372) (lf 14564352151) (lf 14564352151)) (node (lf 3227975) (lf 972891882009526342) (lf 3227975) (lf 3227975))) (node (node (lf 13745439023113) (lf 8855355975473992138780) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033746499) (lf 8855419056655101018196) (lf 5033746499) (lf 5033746499)) (node (lf 123709958062288) (lf 7231862348601457147924) (lf 123709958062288) (lf 123709958062288)) (lf 85766202163211)) (node (node (lf 1335331) (lf 8634031084182186917932) (lf 1335331) (lf 1335331)) (node (lf 114912455614601) (lf 6493920521460625080328) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503584177088541343790) (lf 882787997316579350) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 125351036977163)))) (node (node (node (node (lf 548875) (lf 1144024264971190279) (lf 548875) (lf 548875)) (node (lf 15369347237) (lf 7822257256844736544822) (lf 15369347237) (lf 15369347237)) (node (lf 120410282221763) (lf 7674521149379438624776) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856913457) (lf 8191120065332397817882) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155211) (lf 1144014369366392856) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 8633977048683239768122) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353743) (lf 7231979435594699227144) (lf 132506252353743) (lf 132506252353743)) (node (lf 3260685) (lf 118758665158698) (lf 3260685) (lf 3260685))) (node (node (lf 14027202705) (lf 7379472334386467536924) (lf 14027202705) (lf 14027202705)) (node (lf 16644513974) (lf 8412634141893413404744) (lf 16644513974) (lf 16644513974)) (node (lf 136904298930377) (lf 972867688861040652) (lf 136904298930377) (lf 136904298930377)) (lf 3285391)) (node (node (lf 6862900449933387776138) (lf 8634103132980131954716) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111747289283) (lf 8634103167064992415834) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369781444) (lf 7453367392674450538516) (lf 15369781444) (lf 15369781444)) (lf 954857688331354156))) (node (node (node (lf 1335443) (lf 1080987064931844192) (lf 1335443) (lf 1335443)) (node (lf 12416589991) (lf 8265042165009354391606) (lf 12416589991) (lf 12416589991)) (node (lf 43985633099788) (lf 8191047997842755108872) (lf 43985633099788) (lf 43985633099788)) (node (lf 811091) (lf 972886381498515482) (lf 811091) (lf 811091))) (node (node (lf 112710479093893) (lf 125351036977176) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040583343) (lf 9150611983537613340730) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 972886380290555912) (lf 1728595) (lf 1728595)) (node (lf 3244315) (lf 118760544862278) (lf 3244315) (lf 3244315))) (node (node (lf 7748434236364146507923) (lf 9150404801462079504412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1532077) (lf 9371927884122838220872) (lf 1532077) (lf 1532077)) (node (lf 1826911) (lf 7674737324360576057356) (lf 1826911) (lf 1826911)) (lf 9060220952)) (node (node (lf 253975) (lf 9150404810258172526636) (lf 253975) (lf 253975)) (node (lf 8412670170696942895236) (lf 9372063005305799114848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738633) (lf 118757188763668) (lf 66527500738633) (lf 66527500738633)) (lf 1008906381149601846))) (node (node (node (lf 10000343173) (lf 837755296490422296) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 9371900852629469298742) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 7453232278088559411208) (lf 7449747535) (lf 7449747535)) (node (lf 2040024) (lf 882806693040783396) (lf 2040024) (lf 2040024))) (node (node (lf 647215) (lf 1026932871938015256) (lf 647215) (lf 647215)) (node (lf 483379) (lf 1053954470104891456) (lf 483379) (lf 483379)) (node (lf 5704810516) (lf 5534689831825006821388) (lf 5704810516) (lf 5704810516)) (node (lf 3195179) (lf 7674737355146901635140) (lf 3195179) (lf 3195179))) (node (node (lf 1237015) (lf 1144000075715313692) (lf 1237015) (lf 1237015)) (node (lf 140200551833775) (lf 8634031101774372962380) (lf 140200551833775) (lf 140200551833775)) (node (lf 14967070879) (lf 8191029990041315360788) (lf 14967070879) (lf 14967070879)) (lf 131950455947288)) (node (node (lf 2080612377) (lf 8043681230626878980140) (lf 2080612377) (lf 2080612377)) (node (lf 40136939708425) (lf 7010393326728413020168) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857655943338) (lf 855785094336987158) (lf 130857655943338) (lf 130857655943338)) (lf 1116994970222805003))) (node (node (node (lf 1237127) (lf 981879282806915096) (lf 1237127) (lf 1237127)) (node (lf 26391299309604) (lf 9372026953419035902006) (lf 26391299309604) (lf 26391299309604)) (node (lf 16040845519) (lf 7231916385199915925512) (lf 16040845519) (lf 16040845519)) (node (lf 3195139) (lf 7453376409769309945894) (lf 3195139) (lf 3195139))) (node (node (lf 7600842271574581133446) (lf 1026943867054456856) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 531458844581576742) (lf 1144034160575987776) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14967005383) (lf 5682272791614206427148) (lf 14967005383) (lf 14967005383)) (node (lf 3162443) (lf 1071975471858434118) (lf 3162443) (lf 3162443))) (node (node (lf 32437673631771) (lf 8412670146501176623132) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235326147) (lf 9150593983432754987092) (lf 15235326147) (lf 15235326147)) (node (lf 1876195) (lf 738671709728833556) (lf 1876195) (lf 1876195)) (lf 954848892238331932)) (node (node (lf 11208532131) (lf 8412697176895033917484) (lf 11208532131) (lf 11208532131)) (node (lf 119310502109321) (lf 7305577260705321746440) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192090831) (lf 891795196571336726) (lf 132507192090831) (lf 132507192090831)) (lf 136348770959424)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117004867103031372) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724199971) (lf 8855274924974350483510) (lf 30239724199971) (lf 30239724199971)) (node (lf 129207314768067) (lf 8781325793804024987656) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129789796400) (lf 936849887898239002) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1155085) (lf 954865381221548056) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 8855355991966666555450) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 972881982243979272) (lf 123709085556881) (lf 123709085556881)) (node (lf 3244303) (lf 882802290967740464) (lf 3244303) (lf 3244303))) (node (node (lf 1812111379) (lf 8412490002516081475612) (lf 1812111379) (lf 1812111379)) (node (lf 34088820293658) (lf 8043735289215570313288) (lf 34088820293658) (lf 34088820293658)) (node (lf 51683154083914) (lf 7305676342096147333132) (lf 51683154083914) (lf 51683154083914)) (lf 3187075)) (node (node (lf 1286173) (lf 9150638988642703196188) (lf 1286173) (lf 1286173)) (node (lf 125907840344261) (lf 9150639022727563657306) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369535652) (lf 7453376399873705295892) (lf 15369535652) (lf 15369535652)) (lf 1026915279751708683))) (node (node (node (lf 1089541) (lf 1144037459715145824) (lf 1089541) (lf 1089541)) (node (lf 11879620745) (lf 9150485880549023481910) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082829) (lf 828752500516749320) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 1071975468905644058) (lf 1859795) (lf 1859795))) (node (node (lf 7527046286980976582794) (lf 139646432968728) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446929) (lf 9372062984415078187066) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698586323) (lf 7674755336560062316552) (lf 14698586323) (lf 14698586323)) (node (lf 3211553) (lf 118761215950928) (lf 3211553) (lf 3211553))) (node (node (lf 1946361877) (lf 7822257242551085383708) (lf 1946361877) (lf 1946361877)) (node (lf 1564735) (lf 9150593976835685220424) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 972891878117212172) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 112159246352408)) (node (node (lf 4228112411) (lf 9150422824656682041388) (lf 4228112411) (lf 4228112411)) (node (lf 12027628456416746422278) (lf 9150666049822886068324) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1621361844068098120) (lf 828747003898052630) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 1080963975187660854))) (node (node (node (lf 11074117765) (lf 981870486713761816) (lf 11074117765) (lf 11074117765)) (node (lf 102816082649251) (lf 8855419040162426601526) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989319) (lf 6494019600652427411464) (lf 6375989319) (lf 6375989319)) (node (lf 2089087) (lf 972886382169604132) (lf 2089087) (lf 2089087))) (node (node (lf 1302673) (lf 1008922871206674456) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 981901273039798336) (lf 12550856883) (lf 12550856883)) (node (lf 119311307415701) (lf 6272559594774731063308) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211569) (lf 7674755369545411149892) (lf 3211569) (lf 3211569))) (node (node (lf 10256524826167014998022) (lf 8412616103305648078876) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1144019321196298398) (lf 8412724216084984234060) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9371954918371161129118) (lf 7010456383720266088468) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 136348770959384)) (node (node (lf 6509797401) (lf 9150485875051465343020) (lf 6509797401) (lf 6509797401)) (node (lf 57729796874309) (lf 7674476113383164837896) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826572574827) (lf 118759605059606) (lf 69826572574827) (lf 69826572574827)) (lf 109960223064128))) (node (node (node (lf 9739988966106397196292) (lf 1144008871808172056) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879686315) (lf 981886979388473402) (lf 11879686315) (lf 11879686315)) (node (lf 53331750395977) (lf 8191147077034557440008) (lf 53331750395977) (lf 53331750395977)) (node (lf 3318163) (lf 8781541983078813581350) (lf 3318163) (lf 3318163))) (node (node (lf 5435957261) (lf 1144037459110920216) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 1144037459110920256) (lf 105015777091751) (lf 105015777091751)) (node (lf 118761350283414) (lf 972859992279531532) (lf 118761350283414) (lf 118761350283414)) (node (lf 3293515) (lf 118760812642378) (lf 3293515) (lf 3293515))) (node (node (lf 50031738707987) (lf 9371900838335818137628) (lf 50031738707987) (lf 50031738707987)) (node (lf 1613893) (lf 9150611997831264501844) (lf 1613893) (lf 1613893)) (node (lf 1925347) (lf 747678908983590932) (lf 1925347) (lf 1925347)) (lf 1026906486276390940)) (node (node (lf 11476983971) (lf 9371927868729675431980) (lf 11476983971) (lf 11476983971)) (node (lf 972888033719779464) (lf 8191020976244990836744) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175194287) (lf 7305649328194964455450) (lf 16175194287) (lf 16175194287)) (lf 954873077803057159)))) (node (node (node (node (lf 1335429) (lf 1026940568519524359) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 954863182198341686) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058123378647646346) (lf 6493947543058389352456) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175186128) (lf 8191210137324945391642) (lf 16175186128) (lf 16175186128))) (node (node (lf 42334217805837) (lf 1053944574500093976) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 9150539925943575281722) (lf 11879702695) (lf 11879702695)) (node (lf 132505178546321) (lf 7453367386077380771848) (lf 132505178546321) (lf 132505178546321)) (node (lf 3162391) (lf 891817192172601406) (lf 3162391) (lf 3162391))) (node (node (lf 10403094675) (lf 6863008536317934354460) (lf 10403094675) (lf 10403094675)) (node (lf 12819325099) (lf 8855392028460266979400) (lf 12819325099) (lf 12819325099)) (node (lf 122610245066955) (lf 7010555458514021908492) (lf 122610245066955) (lf 122610245066955)) (lf 136348770959367)) (node (node (lf 1946329101) (lf 9372062967922403770396) (lf 1946329101) (lf 1946329101)) (node (lf 125907571875973) (lf 9372063002007264231514) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040648871) (lf 891794097059708948) (lf 16040648871) (lf 16040648871)) (lf 1116987274916986924))) (node (node (node (lf 4630585349) (lf 1080992562489983082) (lf 4630585349) (lf 4630585349)) (node (lf 96768164659336) (lf 9150503894947532996662) (lf 96768164659336) (lf 96768164659336)) (node (lf 936861435992506508) (lf 972867688592605192) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523817079) (lf 7453250307880231714852) (lf 8523817079) (lf 8523817079))) (node (node (lf 385041) (lf 1008916274136809496) (lf 385041) (lf 385041)) (node (lf 11879702701) (lf 1008916274136809536) (lf 11879702701) (lf 11879702701)) (node (lf 1728707) (lf 972891877848776712) (lf 1728707) (lf 1728707)) (node (lf 3227941) (lf 14497022056) (lf 3227941) (lf 3227941))) (node (node (lf 117108525670547) (lf 9371783744745506291740) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823350956087) (lf 9150611991234194735176) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195679) (lf 5682272796012252938260) (lf 123710025195679) (lf 123710025195679)) (lf 119855827861528)) (node (node (lf 6375858207) (lf 981879282807078956) (lf 6375858207) (lf 6375858207)) (node (lf 13490512067) (lf 9372063014101892137072) (lf 13490512067) (lf 13490512067)) (node (lf 60480320978986) (lf 8191048005539336503318) (lf 60480320978986) (lf 60480320978986)) (lf 102258876825611))) (node (node (node (lf 13221798021) (lf 1116978477548142616) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695816810634) (lf 8855446061760190873654) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448519) (lf 7305676339897124077576) (lf 14027448519) (lf 14027448519)) (node (lf 69826907979838) (lf 855785095410728998) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 1433739) (lf 1117009263874179096) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 1080980466318344256) (lf 12550824083) (lf 12550824083)) (node (lf 117112082825364) (lf 7231790286609372577804) (lf 117112082825364) (lf 117112082825364)) (node (lf 3350935) (lf 118760409989188) (lf 3350935) (lf 3350935))) (node (node (lf 12282159251) (lf 9371846795140289593372) (lf 12282159251) (lf 12282159251)) (node (lf 4362592305) (lf 9150639015030982262860) (lf 4362592305) (lf 4362592305)) (node (lf 123710025179345) (lf 7674539170375017906196) (lf 123710025179345) (lf 123710025179345)) (lf 774704907143184412)) (node (node (lf 6510092313) (lf 8855355984270085161004) (lf 6510092313) (lf 6510092313)) (node (lf 114912455614661) (lf 8781280757807751200776) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438324271) (lf 972881983183503382) (lf 69826438324271) (lf 69826438324271)) (lf 116557561364544))) (node (node (node (lf 13490004101) (lf 918834384642424856) (lf 13490004101) (lf 13490004101)) (node (lf 97318390243469) (lf 1080966172667019322) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750363153) (lf 882806691161735176) (lf 53331750363153) (lf 53331750363153)) (node (lf 3211529) (lf 972874287944171562) (lf 3211529) (lf 3211529))) (node (node (lf 401425) (lf 1144039658134208536) (lf 401425) (lf 401425)) (node (lf 105015642841239) (lf 1144039658134208576) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368585) (lf 7010456379322219577356) (lf 14564368585) (lf 14564368585)) (node (lf 3244369) (lf 130856380121192) (lf 3244369) (lf 3244369))) (node (node (lf 85232590957989897410068490) (lf 8855419025868775440412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 9150666041026793046100) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442787) (lf 972874286467776532) (lf 15772442787) (lf 15772442787)) (lf 1116978477548142603)) (node (node (lf 15235113123) (lf 9371954890327439704108) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 6124994647185017716744) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040943823) (lf 7305658335394219212826) (lf 16040943823) (lf 16040943823)) (lf 981894679258415176))))) (node (node (node (node (node (lf 548869) (lf 1080973871060746312) (lf 548869) (lf 548869)) (node (lf 15369281699) (lf 9372026947921477763116) (lf 15369281699) (lf 15369281699)) (node (lf 99740291233317385788735498) (lf 7231799291609604079624) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9372026984762365821102) (lf 7453250302382673575962) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 221195) (lf 1053942375476805656) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 8043681238323460374586) (lf 3288719403) (lf 3288719403)) (node (lf 132505178595533) (lf 999900281473581064) (lf 132505178595533) (lf 132505178595533)) (node (lf 3178765) (lf 972886382572257322) (lf 3178765) (lf 3178765))) (node (node (lf 14026940557) (lf 1144050653250650136) (lf 14026940557) (lf 14026940557)) (node (lf 855785096552431766) (lf 1144050653250650176) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 123709622493385) (lf 693631315408535564) (lf 123709622493385) (lf 123709622493385)) (lf 3309929)) (node (node (lf 102815008776339) (lf 8855446047466539712540) (lf 102815008776339) (lf 102815008776339)) (node (lf 97926681079912863791333380) (lf 8855446081551400173658) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 55531914428452) (lf 7674701299961603538964) (lf 55531914428452) (lf 55531914428452)) (lf 94567328645164))) (node (node (node (lf 1204363) (lf 1144034161448697946) (lf 1204363) (lf 1204363)) (node (lf 11879637157) (lf 7527172402059630149686) (lf 11879637157) (lf 11879637157)) (node (lf 42336231399437) (lf 7453178234893030866952) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 882790196339834906) (lf 974947) (lf 974947))) (node (node (lf 112709673787525) (lf 116553870213144) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452267) (lf 8412724206189379584058) (lf 16040452267) (lf 16040452267)) (node (lf 8855446076609906966672) (lf 8781532959386884407304) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3326231) (lf 891820490707484740) (lf 3326231) (lf 3326231))) (node (node (lf 14161207443) (lf 8412535038512355262492) (lf 14161207443) (lf 14161207443)) (node (lf 105015911211163) (lf 8634058121173113978952) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060489179290) (lf 118759604977676) (lf 122060489179290) (lf 122060489179290)) (lf 100059182202891)) (node (node (lf 86321998758028) (lf 8264961094718503436332) (lf 86321998758028) (lf 86321998758028)) (node (lf 8412670172896167502018) (lf 9150639026026098540640) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130857051930790) (lf 8191291198819703324692) (lf 130857051930790) (lf 130857051930790)) (lf 900819990092513334))) (node (node (node (lf 4630683653) (lf 1144050654123114616) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 8634031089679745056822) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 7010510420318724866056) (lf 5436465227) (lf 5436465227)) (node (lf 8121139304) (lf 972874287541518372) (lf 8121139304) (lf 8121139304))) (node (node (lf 385031) (lf 1144024264971190296) (lf 385031) (lf 385031)) (node (lf 1080961229026328720) (lf 1144024264971190336) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5704925252) (lf 1071975467697684488) (lf 5704925252) (lf 5704925252)) (node (lf 3309863) (lf 8781560010671462629438) (lf 3309863) (lf 3309863))) (node (node (lf 116558232961156) (lf 1053928081825726492) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200551866551) (lf 9150666034429723279432) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202833862815) (lf 7453160227091591118868) (lf 140202833862815) (lf 140202833862815)) (lf 125353386082328)) (node (node (lf 14966579351) (lf 1144008871808335916) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 6272523563778688778248) (lf 1646665) (lf 1646665)) (node (lf 129207851638955) (lf 765694407004733462) (lf 129207851638955) (lf 129207851638955)) (lf 1080966174210916410))) (node (node (node (lf 319495) (lf 900814488306286616) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 8855491097756464660534) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 8781415865796572561416) (lf 16040714443) (lf 16040714443)) (node (lf 17114579134) (lf 7674728331454972461094) (lf 17114579134) (lf 17114579134))) (node (node (lf 1433759) (lf 1080983764853276696) (lf 1433759) (lf 1433759)) (node (lf 294932) (lf 1053962166686400576) (lf 294932) (lf 294932)) (node (lf 14967054535) (lf 8191020978444014092300) (lf 14967054535) (lf 14967054535)) (node (lf 3260743) (lf 936857581124190278) (lf 3260743) (lf 3260743))) (node (node (lf 1677910025) (lf 9150503880653881835548) (lf 1677910025) (lf 1677910025)) (node (lf 13356277955) (lf 9150566961834990714964) (lf 13356277955) (lf 13356277955)) (node (lf 15101264080) (lf 7453223277486374420500) (lf 15101264080) (lf 15101264080)) (lf 85771235622940)) (node (node (lf 2617548835) (lf 9150539918246993887276) (lf 2617548835) (lf 2617548835)) (node (lf 119310502125705) (lf 828743704423596040) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503584176538449985582) (lf 7674737329858134196246) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 131950455947328)))) (node (node (node (node (lf 286739) (lf 1144024265575612488) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 8043618185729653817398) (lf 15369281669) (lf 15369281669)) (node (lf 129206375243971) (lf 972859992011096072) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856716849) (lf 7453277323980437848090) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269899) (lf 102258876825624) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 8855337977568157040698) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556937) (lf 7305766411889671651336) (lf 123709085556937) (lf 123709085556937)) (node (lf 3293453) (lf 8781505959779352690736) (lf 3293453) (lf 3293453))) (node (node (lf 936845489248239752) (lf 7527046286976412385308) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1531963) (lf 8633995070778330677320) (lf 1531963) (lf 1531963)) (node (lf 1117015867454554312) (lf 7305658327697637818380) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3309935)) (node (node (lf 8043492070650799079562) (lf 8855464061865049227292) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907840311491) (lf 8855464095949909688410) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369781412) (lf 7674728321559367811092) (lf 15369781412) (lf 15369781412)) (lf 981879286095626284))) (node (node (node (lf 1597587) (lf 1080987063388209163) (lf 1597587) (lf 1597587)) (node (lf 11879637129) (lf 8412616117599299239990) (lf 11879637129) (lf 11879637129)) (node (lf 42336164282380) (lf 693629116385280008) (lf 42336164282380) (lf 42336164282380)) (node (lf 811059) (lf 972888580521803802) (lf 811059) (lf 811059))) (node (node (lf 6346382602072256233604) (lf 128649974513688) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 9150639005135377612858) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 8191246156226359771144) (lf 6107603027) (lf 6107603027)) (node (lf 3277083) (lf 108864000032838) (lf 3277083) (lf 3277083))) (node (node (lf 1220629) (lf 9371765730346996776988) (lf 1220629) (lf 1220629)) (node (lf 1532061) (lf 8412724213885960978504) (lf 1532061) (lf 1532061)) (node (lf 69825498701915) (lf 891789699013197836) (lf 69825498701915) (lf 69825498701915)) (lf 9328656408)) (node (node (lf 516127) (lf 9371765739143089799212) (lf 516127) (lf 516127)) (node (lf 8412670172895966150788) (lf 8855491123045232099428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642313) (lf 1071975468502990868) (lf 66528037642313) (lf 66528037642313)) (lf 1008906378532012043))) (node (node (node (lf 11074084997) (lf 85766202163224) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 8265123229802647207990) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 972868788104249352) (lf 5302214727) (lf 5302214727)) (node (lf 2039992) (lf 936849888569327652) (lf 2039992) (lf 2039992))) (node (node (lf 81605370723245044590002182) (lf 1080976068271767576) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 417827) (lf 1080976068271767616) (lf 417827) (lf 417827)) (node (lf 119311307530437) (lf 5682263784414951669772) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244331) (lf 972886384317087812) (lf 3244331) (lf 3244331))) (node (node (lf 30238247673875) (lf 7822320292945868685340) (lf 30238247673875) (lf 30238247673875)) (node (lf 140200551833759) (lf 8855392030659290234956) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202699612319) (lf 675621314945531924) (lf 140202699612319) (lf 140202699612319)) (lf 131950724382744)) (node (node (lf 4362330141) (lf 8265042159511796252716) (lf 4362330141) (lf 4362330141)) (node (lf 57729796874311) (lf 7231754255613330292744) (lf 57729796874311) (lf 57729796874311)) (node (lf 129207784521898) (lf 891813891356016662) (lf 129207784521898) (lf 129207784521898)) (lf 1116994971498381370))) (node (node (node (lf 1368199) (lf 1008900880973791256) (lf 1368199) (lf 1368199)) (node (lf 26391299309580) (lf 9372062982216054931510) (lf 26391299309580) (lf 26391299309580)) (node (lf 1712209) (lf 7305703361494888349704) (lf 1712209) (lf 1712209)) (node (lf 3227907) (lf 7674737338654227218470) (lf 3227907) (lf 3227907))) (node (node (lf 1187857) (lf 1053965465221333016) (lf 1187857) (lf 1187857)) (node (lf 531458844581576726) (lf 1026943867054456896) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14966907031) (lf 6272568601973985820684) (lf 14966907031) (lf 14966907031)) (node (lf 3195211) (lf 999907975907491910) (lf 3195211) (lf 3195211))) (node (node (lf 32437539397651) (lf 8634031075386093895708) (lf 32437539397651) (lf 32437539397651)) (node (lf 13624729795) (lf 9371954912317672259668) (lf 13624729795) (lf 13624729795)) (node (lf 15772459235) (lf 6494001592850987663380) (lf 15772459235) (lf 15772459235)) (lf 1008892087498440732)) (node (node (lf 11476967587) (lf 8634058105779951190060) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013001) (lf 7453151213295266594824) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507192090799) (lf 936831192845123606) (lf 132507192090799) (lf 132507192090799)) (lf 139647037456448)))) (node (node (node (node (lf 1106053) (lf 1008922873824018516) (lf 1106053) (lf 1106053)) (node (lf 10846928735012479320070) (lf 9150422830154240180278) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8043708269824413548682) (lf 6051225685288554807304) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129789599792) (lf 118759605092378) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 24740957921293) (lf 981886979388424216) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449468967) (lf 8043735281518988918842) (lf 7449468967) (lf 7449468967)) (node (lf 132505178579089) (lf 8191210127429340741640) (lf 132505178579089) (lf 132505178579089)) (node (lf 3260687) (lf 972886382974910512) (lf 3260687) (lf 3260687))) (node (node (lf 1812127763) (lf 8633850931400998748188) (lf 1812127763) (lf 1812127763)) (node (lf 34088820228122) (lf 8265096218100487585864) (lf 34088820228122) (lf 34088820228122)) (node (lf 51683154083866) (lf 7453250294686092181516) (lf 51683154083866) (lf 51683154083866)) (lf 3219847)) (node (node (lf 1946378261) (lf 9371999917527620468764) (lf 1946378261) (lf 1946378261)) (node (lf 112713432342661) (lf 9371999951612480929882) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040878279) (lf 7674737328758622568468) (lf 16040878279) (lf 16040878279)) (lf 1026915282369413164))) (node (node (node (lf 872488965) (lf 1144037459110920203) (lf 872488965) (lf 872488965)) (node (lf 12416491657) (lf 9371846809433940754486) (lf 12416491657) (lf 12416491657)) (node (lf 112713566560397) (lf 7010501413119470108680) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 7305658340891777351716) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980775231620) (lf 918844280247222296) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11215908654132681342992) (lf 918844280247222336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 972888579313844232) (lf 14295916739) (lf 14295916739)) (node (lf 3244321) (lf 999913478834339920) (lf 3244321) (lf 3244321))) (node (node (lf 46731190542357) (lf 8043618171436002656284) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356244535) (lf 9371954905720602493000) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357382577569822) (lf 999917873928060940) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 112159514787864)) (node (node (lf 6375596059) (lf 900814488306450476) (lf 6375596059) (lf 6375596059)) (node (lf 1468213065706651654) (lf 9372063007504822370404) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 1925227) (lf 7010456384819777716246) (lf 1925227) (lf 1925227)) (lf 1080963973643681803))) (node (node (node (lf 13221601413) (lf 1008892084880637976) (lf 13221601413) (lf 13221601413)) (node (lf 129205167022243) (lf 9150566945342316298294) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731143) (lf 828755799051681800) (lf 7449731143) (lf 7449731143)) (node (lf 69826438225983) (lf 118758262505508) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433745) (lf 1026937269984591896) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 1008922871206674496) (lf 12282388643) (lf 12282388643)) (node (lf 118761551708356) (lf 6493920523659648335884) (lf 118761551708356) (lf 118761551708356)) (node (lf 3244337) (lf 909834883848290372) (lf 3244337) (lf 3244337))) (node (node (lf 10256632915856673923078) (lf 8633977032190565351452) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1144019321196232862) (lf 8634085144969901506636) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1843297) (lf 7231817312605183361044) (lf 1843297) (lf 1843297)) (lf 139647037456408)) (node (node (lf 6510092317) (lf 9371846803936382615596) (lf 6510092317) (lf 6510092317)) (node (lf 44535120437257) (lf 972854494452875272) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929871) (lf 999900282413105174) (lf 62129856929871) (lf 62129856929871)) (lf 109960491499584))) (node (node (node (lf 79791760533807327459983364) (lf 837769590141796376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 1008908577555349562) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418185) (lf 792708308187611144) (lf 62127843418185) (lf 62127843418185)) (node (lf 3326211) (lf 118758396723238) (lf 3326211) (lf 3326211))) (node (node (lf 139273) (lf 1053967664244621336) (lf 139273) (lf 139273)) (node (lf 105015777091735) (lf 1053967664244621376) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060287819926) (lf 675616916899020812) (lf 122060287819926) (lf 122060287819926)) (node (lf 3342667) (lf 118761215295568) (lf 3342667) (lf 3342667))) (node (node (lf 85231410240267290920763402) (lf 8265123215508996046876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 42336097181763) (lf 9371972926716181774420) (lf 42336097181763) (lf 42336097181763)) (node (lf 1859779) (lf 7674611227969055965204) (lf 1859779) (lf 1859779)) (lf 1053928081825431563)) (node (node (lf 12013854883) (lf 8412724198492798189612) (lf 12013854883) (lf 12013854883)) (node (lf 972891882211819656) (lf 666607518621007880) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140203907735759) (lf 7453223280784909303834) (lf 140203907735759) (lf 140203907735759)) (lf 954873081225707592)))) (node (node (node (node (lf 1597573) (lf 1026940570868416602) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 981884780365217846) (lf 1368227) (lf 1368227)) (node (lf 8634058124478159274122) (lf 828747002958528520) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175186096) (lf 8781505947684724785178) (lf 16175186096) (lf 16175186096))) (node (node (lf 80999653353768227677749252) (lf 1080966172666970136) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 9371900854828492554298) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353681) (lf 7674728314962298044424) (lf 132506252353681) (lf 132506252353681)) (node (lf 3211543) (lf 909831590682116158) (lf 3211543) (lf 3211543))) (node (node (lf 12013707411) (lf 7379517370382741323804) (lf 12013707411) (lf 12013707411)) (node (lf 12819325083) (lf 9150539933640156676168) (lf 12819325083) (lf 12819325083)) (node (lf 122610245066907) (lf 972874285930905612) (lf 122610245066907) (lf 122610245066907)) (lf 85770966892568)) (node (node (lf 15944663597068) (lf 7379517379178834346028) (lf 15944663597068) (lf 15944663597068)) (node (lf 125908377247941) (lf 8634103170363527299168) (lf 125908377247941) (lf 125908377247941)) (node (lf 15973761222) (lf 7674755343157132083220) (lf 15973761222) (lf 15973761222)) (lf 837769590141796363))) (node (node (node (lf 1409392645) (lf 1080992562758418538) (lf 1409392645) (lf 1409392645)) (node (lf 101166211170440) (lf 9371864823832450269238) (lf 101166211170440) (lf 101166211170440)) (node (lf 114362968260748) (lf 8191093033839028895752) (lf 114362968260748) (lf 114362968260748)) (node (lf 8121147447) (lf 972870989006585892) (lf 8121147447) (lf 8121147447))) (node (node (lf 647185) (lf 1026930672914726936) (lf 647185) (lf 647185)) (node (lf 16174686383) (lf 1026930672914726976) (lf 16174686383) (lf 16174686383)) (node (lf 1728659) (lf 8191291192222633558024) (lf 1728659) (lf 1728659)) (node (lf 3162407) (lf 7305793463174249873470) (lf 3162407) (lf 3162407))) (node (node (lf 117108525670533) (lf 900805692213428252) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956063) (lf 9371972920119112007752) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321423) (lf 6272568606372032331796) (lf 15101321423) (lf 15101321423)) (lf 119856096296984)) (node (node (lf 10671579287) (lf 1008900880973955116) (lf 10671579287) (lf 10671579287)) (node (lf 13893181639) (lf 5460866824533992112136) (lf 13893181639) (lf 13893181639)) (node (lf 58830449360938) (lf 828752501456273430) (lf 58830449360938) (lf 58830449360938)) (lf 900822189115768890))) (node (node (node (lf 7231862348606289805445) (lf 1144000075715018776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633913990596238000266) (lf 9150593966940080570422) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966989007) (lf 7453250292487068925960) (lf 14966989007) (lf 14966989007)) (node (lf 69826371108926) (lf 909828290939273254) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 1695883) (lf 1144030862041055256) (lf 1695883) (lf 1695883)) (node (lf 837769598262853778) (lf 1117009263874179136) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 118761551593620) (lf 7305577262904345001996) (lf 118761551593620) (lf 118761551593620)) (node (lf 3227973) (lf 1071975471724216388) (lf 3227973) (lf 3227973))) (node (node (lf 12282224791) (lf 8265060165114212745244) (lf 12282224791) (lf 12282224791)) (node (lf 4362584112) (lf 9150666036628746534988) (lf 4362584112) (lf 4362584112)) (node (lf 123709958062288) (lf 972862191839690772) (lf 123709958062288) (lf 123709958062288)) (lf 819740897712504843)) (node (node (lf 10625612833327407104016) (lf 9150503889449974857772) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 119310502125765) (lf 5534689829625983565832) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503584177088541573166) (lf 8191210135125922136086) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 119855827861568))) (node (node (node (lf 13490069641) (lf 954863182198259736) (lf 13490069641) (lf 13490069641)) (node (lf 11879686285) (lf 1116994970222854202) (lf 11879686285) (lf 11879686285)) (node (lf 101553310987325458780586000) (lf 891813890416492552) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227913) (lf 118759605223466) (lf 3227913) (lf 3227913))) (node (node (lf 663569) (lf 1117021358502264856) (lf 663569) (lf 663569)) (node (lf 105015642742935) (lf 1117021358502264896) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 7231817308207136849932) (lf 16711885013) (lf 16711885013)) (lf 3342673)) (node (node (lf 87421711769747) (lf 9150566931048665137180) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042054213) (lf 9372026969911710318676) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 792714905257377812) (lf 1876069) (lf 1876069)) (lf 1116978478823964700)) (node (node (lf 8338730055520019054755) (lf 9150611975841031946284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 6272568599774962565128) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203773485263) (lf 972868789312208922) (lf 140203773485263) (lf 140203773485263)) (lf 1008916276754251848))))))
set_option maxRecDepth 524288 in
private def p29169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c200440581161012050c0850141029604280a48e1b11e4215425181120942203c08b080d19be389866e8d7b1c4c35e470b8e2a3f72384c7150e151bb638a86ec8dbb1b7438847078dba1c2237fc6dd0dfd1c0e381870e8e031c0c38346bb8e1a1c0235cc70d0d7119b638b866c8cef1c5c35d40158cee0052339c673002919be33780148cdb19b400a4f5d80ce3d727bec11700ca3df2812c1ab20493cfe0488f3e9e77024479d4f3d81223cf2799c0591e6509e60488278882f024c20b40b7811a02da059c08d016510660498418883b024c20e42618122098212cc09104b1096e048825a84bb024412e4f0f81223c3a12fc09104bd05860368160810301ac04040b1811a02c2057c08d015d02d604680b49e17023c785418f811e063a0c6c08f031940a61568fb6a04f2fbc0cd8bd29ed701b47b55025810e04540cb8176a04715ec01950218a0a193280fc199032e33827c7c0fd0516407a366cf8f0d993f360da806705d63f3280fc35d056d1a7638a869d1fc540762aa8e5f897614a236dc7030db5374672f82eb1ba11bde36e86f6a037124421d46a98e2a1aa280cc11302c6054a80bc02f075d40561e084f49ef30f3c7bc4faf9f5e0942788c0911e213c5e0288f168433019c10c469780d64052067c697019d40562808080a027019c1758f88a023043422e80eca01f043422f80ec9f433e84051500d857e03b2805c4990c4940261b28f78a00f022433850058dc219ea801c6ab0dc5400629684f89fc30d947f04f899f12033a7aec28f1eb93ffe0868ffa9ffb1b8c377c7170ddd3fee048829b01d9106e049841a8d23018c06786910e2a19ec03c80051ec13fe60cc87209f0b186c2b346e587b61fca34ac0cf0d221a5438a87130cf61b947c280769fef0bfc1ad441f8126107a7fac06f053a03b27f9c4930c493fbe0da80871fdd3fc617582169fdf045c7f6c2eb0ce13fae07c844f1fbd0ed6223806306ca0ed27f4c063076b0f441da469b8d36033a7f3c6570a6d3f9606786910e2a19ec03c4fe380c6059c0aa4fe18b72101a7efc3d31f3b018c7ce4fa982ce3ea27eec691019d3d867b082189fb701640a04fd780c63f5a7ecc67f0dad01ee031807a9faf00ec03a4fd582ce03dc14482169f23018c01e83d900ed3da61ae82ba8d8f1564241421780c63e4438186c7042e003c0028f689f23018c34186a51f213e267c4821a9fa73e2c3564f73802a033c7b9866c8da31c0c3684fd181d612a236fc7130dbd1bae36e86ea9f433e8406746938d26033a7bac311019e3dd40bb4fcf854218727e6c11702a50936188824c9f9707047e4c29f06ad3f1e044824c9f8b0ce41af4fa980c603dc0d681df02a63e2c35b468f8da21c0c347427d811a041413e8fa88ceb19d437f4fc3895e132234cc699019d3f060b182e29f7f0b341714fbd8926188a7ddc1c106b53ee6169834106293ede23080ec9f6b11b42aa46bf82061afa7d9c06d038a0bdc0b04fb1859a0b827d7c0cf1ee61b32365c7150d953eb62ae84f48d871c4c3614fab8d6e19fe389867e8d43059c0ef467180ca033c34a86710d420562344c7170d113d667ac82b89f5301540574f958112019c0f58f95049e1b047d3c7170d993e267c486c29f4b019c7ca4fa38356066406780a11f431a4438a86869f3703cc13582b88d7f023402580ae8cf31bac33ac0cf0cf21a6a335c6bf0d8e19ac33a867b0dd23e6a7cfc695019d3e7606786910d2a19ac338867b0dca3e6e7c280789f331c4c3724f978d8e1c0c3744f9583d608627c9c36507753e4603a800302a53e3e38b86d49f1b024c22d80ec9f0f3e1c0674f8b8e261a827c4c7130d293e1e34b8f2502a51b6633a86d89f0b001c1da4f838e2a1a727b7c0651edd3e06032803b01ee059c7abc075019e3d5c33d46af8e1a1aba7bfc3dd07553df60d981529ef71c5435f46ab8e2e1aaa370c7150dc13de606786950ce21b941d94f77819e3dd63558f738e2e1a4a7b8c6af0e1a1bca0c8c08f03213dbe08b8f6d819e1a5433886a102a93dae08d81608d471a8c38686c49ed3054c03a8f678d3a1c5433d4f5f81223d7a791c0931e453d9633a86c69ec715ac2dd4f618d8e033c33a86989ebf0a9412e4193811e064a7aec1eb042d064e09181929eb70adc7acc0cf0da63d5e38a86909eab13540a34f5388de10ea7a8c08f03250d5631e864686a70d5407383529e9f17c433241f98726135a0fbc1f703f218ea285c50b0c993d3605484429e9718f432e4f4983e200ca7a3c6410cb93d16237861c9e8704ac7a0c1290c753cfe0fe82a704b53cf615282589e770a8c12d44ab873e10ea250c4a101b212aa79cc641067a0bb279bc01b005e0ea213cc1ef04f2096279ac4ef09da04b2799c11f02813c661b78f189e63024c231836f083d3cbe08d81409e5b32f41e78cac9e570ae4794c6bf0e2a1b4a793c6e71e4b1c3435141f381be039401941f183e207cc31d4f2388ca107a790c61d0c4a0a8478fc46d01d93c764e2832d14fd3c6e22f84a89e33024c23184169e2b024c1b48f149e2f01ac08583eb01013c56219845b082d3c4e1ff85149e230a9c12e4f0f83ea096228dc3ff0a353c36244849b01d93c2e095818e9e1318fc3244f07896e12e40194f058c9218ac1704f0385621862780c2d3066e0c4a77fc2b104d92d6623b847b16b1) (ReplayFast.packedGroup 6 0x18d427c519d8126023c293519b86ca3dca8ccc4790ab5465e1bd84c6a32b123c2b351938702160a8c8c5e90c3d463e19a908e99db33e48ba831119d946361068282a3170b2c8c4c13505c5461e16582e2a30b13ec87d4e4388a61794381869899db02340478ced22e9347613482651a39342668482671c85460e049808d092610fa8c0c56b0b09354e049808f0a76149a67ccd530332354c0468091032e33523b6c093011e33e239dc76d026a04ec39d476d8e4204e43b6517f895e45f609c84c899f312d42944ced99f20bac69e819d19d9354606d802702c133e6046808f1aa2067467c517b848e0c626a9c08d0122023c67d819d1aa542f622790bca2f315b431d5177812602448435175811a023c67ed16719f945ce2578516a2e30b3418a516f873e08428b6c093011e397a8b5c3391e9545a62a0856099fb35540ce8cfca2cf065c0cc8cdaa2cb3d9c0a940b380ae02ca8b1c247062545860fd81fd0c75457e04482870d31457688983310161456e227836507763ff4203515988a60d941dd5157a1b6107a8aac08b08a21c2a8a9c295037a3e7a8a8c1c1064e06328a7c5251e29453614d8273229707bc12c5149809e020289fc06d227d451e2b58586a28b18fc3225143884a108c66e514185620d7a89fc07109ed44f62358662a27711241e89005a00a0ee289cc4e70b2e198a89bc4e70b3d1a3e133868ea26b01640a3468f813e1a3c7e351338366045c0bb51318a061932897d03d0d1544b604882a501d944ae0898117199d44a60948f509edb01947b65033836640cc3568176a24f0174019512583d209a47e351238aee18ea366c287056e1b347e3424f850e07a4132824ea243115c1d9511f8c1e0aea6a6cd4b1a9a139c6a2511d83820c9c1528350a2370c9c79e511989f614041d4414b823a06320a2c14b0036051288bc5d50cb544561ca858c894f12d426b43b1820e129a1d3c3a7003e0ec2889c107016544461b483a8a21f0b2c170510d896a1362885c4112139442631684c6a20f12d426e431786720c5a86ac08501124352882c39f09b9136e25984daa20712642b3510185960cf417750ff8c6a163c2c6805d06d60ea287ec207006543ee25984d8a1f30e7c2c950f78ade172287ac4110a4543ce1ba84d6a1e3061429250ef8ae600ca876c52f0a3143ae31e8648a1d30a941ab50e7899218a432450e58c4e160a871c13f09b943862b985710065437e25a8522a1bb061486dc4bb0a4943662fc80eca1af13ec2b050d5856209ba869c13b033d434624a8562a19f094c2e550cd8ade163a865c54b0ccd43262f5861ca18f0b3418c50c583de096a861c08b011243062b585be9f770a941938fbaa17f019c3748f991eca3e7c00582189c3b022c229870a9bbf015c0584dbd8836107c1b484429b6f36dc0d98dde9b6f36f46db81bb1c3936f60dc81b5037a36f26efc1b7036a377a85ec36507a642ee1d99005a00a01e2793c0651f263c9c0ac50b9833a027a1a1c28b06ba0d0a85bc03d01f20f6403c50b58aea1722859c28b06ba1a6436d8342a16300f41e690af8766401403b4e93879a3a4a849c0f7212542b602580b08a931524855c4bb0a4542a60df81230319429e06c80d7214b15d430350a38c161782834c09f20d20782850c63b03e200cc2b88210a13f06e41758152a13b12ec29c8522a1370cbc057505f8c36417c30350238afa408a84cc5970c7541ae0db906aa12f15042af4f7581120a447ba4faf81120a441888fae9d3f0bac0898f5d0d46054a6e8cdd11d3d42061759080a12b12cc26b509381e22f4a848c5f70cc5423e2a08666a11b071c0b0508b8bfe198a844c56f0b19421e2f585cca10b186c1635083865e0d5a840c0671f2a41fe3528f651eb941f607584a2a0f714440be507983920d4283bc311036a05da83ac29f0392403a78fc1c91e3d41ce30390718aea173a837c4fd096607e2836c5ed01d941ae22a8f60a05307140369028a0d31a2435a50678432004c1d9506585fa18ea831c2890c1a178278fc2ad1e3d41862b785cea0bf15d42d14fab9f56078282ec2cd0625416e1748350a0b31174251505786ce0ea282ac03107553cae144860d1e560862829c6c90dd60eda828c1a5015d413e0aa8fd302f141360f88210a09719fc03c504986a20ab4331504786c20eca822c1b3022e0552821c4910c49410633082ad06b140fe1878350a07b19fc03a503b86ce0eaa81cc107087202ca81bc367075940d633d8f830e2940ce7c58154a0630db41b5863a9efb01d47b38f7ca05f0d441a982ad205b1504331502b8d8a3c940ac501982363f6a367c6cf20231b0c7ae4fef82ce3df27f5c21b1f2e0eca7f4c11702b13e860428fa09ec3019c7b04f8980ce3e227d1c0f11f453f9e0458fea8cd701a43354f81835a3e02126c08904991b1e22586c69ed30a2c7b44fe181163f827eec4591fcd3f5614a8fee9f2711447c94f95835a406238bc07120211c560d68fe28e2706b47ea471188923fa2387c28f1f2901e6031807880eb018c03a407780c601da0bbc08702ed028e04280a2849f02241274179810e05e20bec08702f90ede03483b6813f021404f44038116100a1d9c06907650eee03483ba877301a41dc417b810e05ea10ec0670439086e033821a82b301940ac415580ca05520abc06502ad054e03281528803)) (q (ReplayFast.packedGroup 6 0x1ac8f78f2d198147be035847d078e1cb48f6d1df23d7327c1e58cc0a3d3021c7d151dd852a3fc26a2cd4508fa0f1c8ee91e323ca0f1c07280d3079a3b7477b8efb0952128c21084331ffa3bd28f1d1dd078e1cb407280d300da477c8f583cd23c647a476d51eb8e5a01c407280d300da3b9c6f691e9895246ec0b391e78ea20d543ab51dd80e20f1c396806d07b20f4c8f291df23ba37828f2c0e501a601c47748ee5095246ec8e051e39be2477c6f24d4588fa0f1c07280d31a8a0f341e98da91b62364c8f0c4a9094610cc2108da31ffb0d9422780e501c246ec2aa85111ffa0eea6a2c72d00e201b46a28d9d23bb413c0b387510b5a1d1a757cead07a63af2754cea907b20f347574ea99d4e0f4c75451d1801a0eea680c037225e0282421c19d032e340223ec84307ae11f41e3872d00e201b48ee91e123a2477c0b38de0a3c3477442183db08fa01c403691e102ca37b28f0c47d10860f6c0388d9ca3bb210c1ed872d220b192c3a84eef8966441264cc63d0cb1210e1e3872d00e211f40358cad0a1e01b4604847519620f5464d91df17da058c3a887350b5a0e7c3a346798cf20eea23ec47b08fa0f3c396864b10851e860f38b5a88fb11c423a847d0e5a3bbc03583cf07a233141e48ca5078e47548ef8bf7022601bc629846f01ca038430e81ad02c61e848ee82950aaa198464c51dd879e0f44035872d078e33141e48ca523be2fdc8ea91dd1ddd477e26a850ea3bb06b428881130f6a0554617869f0a421bbc8ee8cba9ffb3ff420051dd86ca10027b7c1b31edd470e07080212386063a8e9c0e301c20d622c4c2030b11005600a86eb07751e8638c8f6c8e5b19343d0872d0a0a13fc8e48021002e474c8ea8163028e47628edc07100d631fc1e78c88a3b301c40358bf7079e2fb28ebc30b0c9d42ee009800521754756038806d00d6304c1e78c08a3a701c403683db07a2473e0b38dec8e5b1cb43d091d32376473a396c72d0c9d474e8108730a0cb01b4035906482a305440a78f729ddf01c403591d31dde0f6c65751d387a20f3c66451d180e201b41e881671bd1473e3a0847b0e9942c61b090b08f431e8432651c181ca0384038806d238215528e6c07100da12cc27a50a58b4642942d251c1897613d2832cd4117ce01b40358d4d82c6300a6a0c16702d235023d0c7a10a0a13fc3ec906500da35348e450658fb201c40358025002e41945fb8bed23920f2c7a38beaa05740ac10e506580e201b40358025002e47240b18c0918260f2c6038f47a09e0eb25f1cc0d02c62fc23ecc021002e051a3d0c64f0f421cb63ab830b0e5a1c943d6c33d1e8d1e86832864f06161e848e0807100de01ac01080170b4a13fc0a387d902722fd45f1866100da01ac0108017028e1f6409c8bdf05d62fa23d0c7ad03ba1e828e5c2af047947068e0902123931ffc39881dd0fa94706010801709fe051c8e04d4d82ce05a46a783d31a99470e1978f50a3830f1c07280d300da46ec2549065237f059c0b48d48a37701c403785f10b49465e1e98deea1a3413c3a34817a37246ea3ecc739102e07743ec50658ab61d02827c07100de412e2b685a29fef1a0437383d10766001c03b4fe98b8a171c2cf4343835e0d0a5bccf6702ad2d6e1448f608cd719ac10c4a9b84c20cb412d4a9583ce299e14b82189477135c0a349f188fe412c37e404b8096040c04045d18aea17424bec5fd0aea167a41fc2a91fed1ac61b484168d1b04540cd81788a3f147c7a8409f8622099c04f81770006003c347409f8d621abc368868d049a001404f483d8a2605f2347c2870d1d20860d98fe8903301940dd8698902712f41b9863a8f8f06e40ac47b58366045c0cb8163209d1c3e04585b903d63d8410c870f0d920acc36e85e08f330e9402c8592829706840a547798c7e423c8168541055a1de48e287b50f961f1c50a8a9b0c060d3c0768799151e204c8688a94902718a48cb47b58c7e423c8168541068e0ab43dc834b0f6a180c076881321a228ea409d02d14ce174c31391c3237d1e66280855f227e3c323bcd08f0c7e40b43bc8a67069e423c81682ad0c0617ec41e883f01da150431491c50ac2158c5bc8501092a2d048cb8b5a8ef3423c19a863f0c56458c3bc89ab144622240e991c08ef340b42a0877908c2158a3bcd1c5211e16dc8e4902d0ba6150431490650ef2023441088192386204c2208375098d1de68478541205a0ab48e4834f0c560cd48b185d30ef227c481685d3238a25f4198879893e327c48e189dc92fb2d948e18b4e8f3340b42e9897d0c521e6409bc137099125f647391c3119d1e664be91c312c91de62b1849501da1f9c3cc83310ef2074c3a65065883e3cc42bb84bd20ca13e28e4d08f066a150431590db02d60c52533c5fb14cd471e23385c106e610628e2c4fb22d1470e31383ff0b754706198892aa37f40b42e98a550bf6427453383f90b7546f68de8859027225b28dec1350276235a8ddc71f02761ce28dcc13502721daa8dbc5f10cc546d6259863aa3670dfc265862d0b0d46c61bf91af8ad6160a8d6c37d0b5a160a8d5d1a70c5a16ea262c62d098a161a8d4c56d0b1944462c7858d00ba4442218c09d0861469e2978514a34b0e2c1ce8032a02f006c80b40b780ae02da838c093012241c28d1c3c10b45468619a866485a70b4c1a09162a33f) (ReplayFast.packedGroup 6 0x1084254806f00d60184010801707962fdc62991f50c3631dc1448d9d02822f6c0d0808500863e8c617467589a23894038806b0ce9330e71284d100e201ac6d88cc3193536c66658ca507923302661ccab07aa32c21bbc4d11c4a01c403583770ceb31f463f4377998613447128d9300e201ac33a8c9b17da01c4035837717a2367654a905086ef01ac038806d1812038c0308023010a03c402187d9152a3abc2848195065e06841868259184a0ba462e8117051e07ac10e86c10d1219b41bb80a09b1701c403785a28ceb052c6c98e2509a219d46614ccb879e332a5f5c3c919492f3e1e58c128ceb11540d88d8b00d60f2c5f58eaf0fb23bac0d2850901120a3c5e7830d01e219d26c5c06b1b622fda661c4d11c4a01c4037806b189631241e58c5289a3362c01e83d91986052c26881b11b393abe01080170281367607b855700e201b401080171b3a37b40a081951d2d13461e38d8b07b2330c6c9814b00e2367429684d109fe1f62268c07100da143c26884f89d4f0bac3894e9782ce3a567d580749d2719ec03a4e8784d6028a732cecd07b63b426c5c0711c4a330c7538d8b00da37840b380711da201bc732806d1bc2038c0708021002e39ac3a8830b02821c941758ebf065e0d42735c5ad23521d1a661ccc307a60f34712806d02ce3792661c14b1c4a0f341e883d31d0606ec22a8e871db61c64038806f00c239ac66191cb1d293a1e71283cd07a20f4c07280d3078e364c74384a91db53a1e28191049d0701b46f2467585d23e22240c675090139a6038806d233d38961e38d9302963894267807100da4002712c025002e3d1a6f1c63909f1364e0a58d458a5a44fa661c0f9051230f63858f6d0cf6000c03a470f879a0f4c76e42759e5a364c8ec414b987a35147678ffd04ea0f441e9870f1dee0f4c038814b1d5d2a560108017239d052e07180e101a601bc03682331cae39dc6f8803b01ee059c0d680750cf61a047bd86b903c2052c163861b152a3bf20a5c32d04fe052c69c81991c651c3e6618ecf0ace330c7678ffd04ea0f3407180e100de01b42b0870f1bc639a474980f702ce06b438982891fe20ba476091d306a2198418f831d1dbe38947418457010e39c60f58f608e1f330c7678ffd04ea15841e980e301c201bc0368e771be23a6407b8167035a1c4c1448ff105d23b248e983510a76198418e8f151dfa3a3477a84570e1d395614791249bd3080c1734d9387a60f4477b42759d9e3ff40388d931d9e3ff477480e100e201bc0368ead1bd239c407b8167035a09d474b82890e263fc41748ec52082169213ac0710466395401d807100de39c407180d300ea19ec7bd8275058e186c54a8eec84eb09d47438fa5851e3e92774c0711dd147660388d929ffb3b3c7fe8f2d80e201ac7968cc49ffb3b3c7fe91d8a3db30948f2c32d0319478e03791f08dab19dc36a51d980e201ac65691d91dc9477e7cc83baa3b30f1c0128017209e0eaa8e5c61b0b493ff6767807100d63ff47728caca0a3034c00b9050a2df0d446474ffd9a8a3ff4010801700461f648b781409ffb35146618ecf0926038c0698021002e3ff48e582c7239f0cc40a051cb80d631ca7fec06f00d6472a775c0e300d6008400b80230fb2050426a8331065e096462d4ecf9a8a330c6d8c4fb0fb1330e6618db1187a3514767872d10620f1c07280d300e201bc03585a523be476465283c9198247ec2544c7d99120f2c63e4ecf87a2478a661d1cd1b6201ac7678cc31dcb32841e58cc4998730f4396883100d63b3c6618db1078e01c4012801707523b94796864a9dcb108403580e501a612a42198ffd196d3b3e61e872d106236c41e9864a9b6301c40358db11dca473c6568ecf07b23baa8e7c72d078e143a772cd451dca47948e783db23c5473e8f28c3d0e8201c403691cea3cb30f4396883100e201ac8ec8cb09dcb42546d8cd451dca11bc396807100d636c48efc3c723bd3b9639683c71dca143c1e391e49dcb30f46a2872d10623b9403884d5073e20a42d68eeaa3c318ac1714ee5878e039406984a3004a005c1d484d500e201ac6d8ccad1b273b941ed8eea9a8b01c40358d4517da364c6cb83db1b39364e6a28c3d1b25366e25984dc9b2701c46cd8d9d1b32157439691d9106135161e380e501a635141e883cd07a636b46d48d931b6215748f051eba06a3f5a6a2cd4522621cb26a2c06b1a8a2fd28ecc5ad209e20a26a2c06b17e647642ae8d44a3b301ac5f991eb1a8b47645f84c3d80d6155c23e8d450e5a30f45f88bf517e647ae1e380e501a6128c21084a900d6143c25984dd08662fbc03580711ffa2fb261ec5571a8a11f41e380e501a601c4037806b187a32ac25491fb0b49329e037807100d6312c0368c0901c6008400b802302820c34197833103420ba412c8c2518ba41fc4104c3da3de351423e91f9078e1cb407280d300d630f425491ed197930f61e3872d00d630f48ef8ca723f647aa665c3cb193d329e66583cb194d47ee037806b0042005c011861b02820cc411e904f042130f61e380e501a601ac0108017004632f461e8cc5094644d41e58141194245be198916ea3f3174c8fa50d18ea2192c2d690d0a3df08046a283c701ca034c037806b23de12a48fa861b047947de2b6858ea3eb01bc03885a4a3e718d427a51f180d608f28f7c47d00e2))) (q (q (ReplayFast.packedGroup 6 0x9dc023804302ca0f4c097806f00c21c3c73b847d06ee3bd410a8d38808f010c0898277025e0f1c03586b5035a10dc224844f197a055465b91cd0d3e11f439c868919420dec0238735014210d45eb44378d6a01ac021812f00de313c0f082770e320ba41758c95086e33141e58ca106ee2f5c0ce871f0e36069a21bc06b197a10dc2b387408e4b03f47b647198e3206b4035811300c21c943c88f8701fe03c465e876f17ad1e46037806b189e0a2414b8c73198e09d430d8cc50e9a0c2c2d787508edf0ddc77246b582c6010a0f0c043025e419403581e10d6a476c64146b580d6078413b8c7d008601ac03681e1180601bc622827700c20ddc5e586b5084210cc6408215889e0d9401f8085022606b405080f10d161a1c7c5866f0e1608540a946b5808604bc1e380e501a6009400b84a3230a0ea21bbc0d3002e10e48ae41e181ee010c01c807500e23aa433d8f830cfa010c01c8277025e0f1c037806d00c21c6435a81e11baa398423e8f95035a044c758844f06ca0dda35ac04300da19ec7c1827707a2374c339c1ad022605521bbc6730cd90786021806d078e19f4344803901ca034c0f084a3084210e41bb80a119e1078634086b9008601b42ab855d06ee375c0d881e1033a065c67884d11b690dde1bb80428ce70854385447d804a005c2198f15221a0ea2238ce6507ae0f6477344378aae11c21bbc113206909de1bb8277008601c4069806f00da005c23e85630ce61dbc0ca81970f220f5c35a88431bfa388405880af086e09ec1408e291c0a37d404584471b720a3c7c0479180e234b42688e2a8edf09dc021816908fa0ddc2b1855701ee00e4038806d0d6a01d434086b903c206b40d58db88d6b14e48e1467386ee11f42b1856704ee010c0b4812f078e03840128021002e02540ce871f065e069c7a8853b0a4210fc33983d707b61ad41d4850923cd1ad60ce816901ee01c476584251a0119ce038806d0d6a379a23ec37708fa09dc021816901ee00e407180e100e201bc036806100ea19ec7c186a90ce639bc6f38e2b1f2a065c8998fcd05d20c3c1a88ec28ce709dc02181690ce511f613b807109a211f469683db1a5d1c6e07180e1063e0d42339c4710e8111f6021819d09a211f40d6827702d203dc01c80e100e201bc010867308e239bc35a818d06460c7c7428ec3051e3fc235ac06f00e239bc0d6816901ee038c0708023065e0cc412c8e85051e3fc410b905b1d8519ce0d680f71d2d11f6021807100da373c6f38cf308e211f2268c0e101a6008400b81a323ca02ba23ec0e300e201b4011819d0ede0cbc19882590f22371413382691b9208cc6e04377878e039407180e101a601c40368377035a06ac0d781b11b72376c6f591c3063e0d5c29d91bb095111ce89780a086ef11cc1e380e501a60ddc251842104ee010c0b480f7007201c403680750cf619f47c1868901421344679447381ca034c1e383770952128c13b804302d203dc01c807101c601b400b8023087210d403a867b0cfa3e0c23982812136096423e8de109a3044c38a447d807201c4037806d00c20f647398ded1dc63a2408986b488e703dc03880e301a6018400b802323c60b0c30d909b04b211cc23e84d11c3a3b2c1ec8ee289a33b4c1ec8ef088fb0a5c1478e8a88e701c4037806d1b8639b472d8e371cea022c14984531f010dde13b804302d203dc01c8377207a1ada1bbc55704ee010c0b480f701c201c4037806d004207840ca819d06ee343c4218cf3031a0c7c1918d291d3e34521bbc19501a6005c0588439086a034c0ca8017015e065c0b480f700720384038806f00da0184010827b05020cb40c68e291bea38147108dfd1b720d8c7eb81130cea19f213bc07100d6010c07180d3002e09dc2398cab06ee03c407e8bd118de09fc8ae8493058d0dde2ab806b00e201b4604816306ed11ce2ab806b00e201b4604816301fe0dda13bc06b00e201b46048043035a044c0b181551f161adc35286d91e4a1a7c1e384d1195603fc23881e1032a067413b8bd088e3156423e427781fe01ac038806d181206b4089816302aa1a9436c8f2500de312c0698061002e02bc131847118ba19cc13b847b08e631bc38d8289019d11c607f806b00e201b460481ad0226058c0aa8f8b0d6e1a7c7d3806f189603840108089051e07ac7b68fc708e20c3c0f0818d032e3092268c06b00e2039406984a30952182426887d9007e011c5e8843919351f66210868900d601c40368c09022601bc625806101422f4421c8c9b086a19cc6548c5d0d6b0d8c33a467381a6005c057826300de01c40358c4b04ee31bc14480fd057102860ce80a089a31084344806b00e201b4604811300de312c0718061002e008c0ca833109a22f4421c8435193632a402383630cea022c3398c5d03ce096c61c9089042119d604481eb0cd9134601f80a181e202821bbc06b00e201b460481ad022601bc62580e301c201841bb81e10d6e1ad47c586ab1f2a427c1748c8f06a20c3c18f902518490dde038806b033a2f4407080d300e201ac0108017032a065c8f680ae829718d426e404380e201ac0a58d931c4a13441bb8cc30cea010c5f687d909fe329a021c3c701ca034c254807100de01b403584550086312460381bb17b6472c6364bdb851203f485f83bb001a004c5ad4043878e115407280d30946) (ReplayFast.packedGroup 6 0x37924b0c2af0c411346197832d1f5613444b1891712c23c3c4c6496184060e04487d1090b0d1346787832d065e3eac2688edd07f2243c7f08993128a3bf420c837106e63b7c2cf8927122b174c743490f9dba0fe44b08efd1ec610642e983730b3d13461fc890f122a13447a24f27865e3c9a7fbc203221d3fc672d841908b6119c7ee4fe18702430421782690e313f768fb85a5044e18827e6c20123ed3ebe0b585249f5704ec68e4fa38b3e18741b98eec9e1f396c7874f459ec6174c7a2842a9f43193c7cac22d0c3d3e4e24c861c9bcb0abc6f24eeb855e3baa697cd2f04b53dd604e842e9ee30b2c77d4f698ba60abc30f4f478ba6198a79fc2230b453cee10085949e5b0b8c31884ca9e4f1924314863d0c963c14263858113253c3e20c8efd88b6119c30e4efb84020b8277bce5b08313bc6261818b0a493bb622d84189dd711bc3124ee9868e199a772c13b21cd3b8e2d683549dbf0b548914edd86de118c20c4ed387e201441fb4ecf928a0dfc49f4ecb83ae074c4764ec581263c1c26b84d906d23b0e09e80329d83107c22d844297fb024c019814117f936c66d889449d7f00bc20f4eaf8b5216ac5a14ea98742438a74fc3931d3e047426e4809802e20223eac0170fa9201600b88049d3f0e4c0a084dc9d2f07041ab4e95805e007c0a34e8b85960b92741c0251d053a2625e80328abf124c2af4e878c820cf432d4e8584461692741c0e5083d39d61b9841e9ce704ec7df4e5b86e6396a697c29b1a5d39be0fe81ef0b1d39b631a84f09cd70e548d44e65837e048c0c74e5b86d2163271bc4670c0d38ae2d4864a9c5347843224e2588ce3886409841e9c3b12fc08d84f89c0b37d45934dfd827604e442f4df5895e469a6f9c03305ba37be25f863a9bdb12fc0ae84f89bd704ec09c884e9bcf0ce45564de588de188a6f0c13b230d376e248839507e5375e31782e29b9f08041734dc9827204ec42b4dc58ad216fa6e1c13b05cd370610685949b7311ec30c4db5841a163a6d8c1d51159367615386209b2704ec2664d45878216923fbc0170fed34be153861e9a5b075c5814d2988b23e8268ec4c91a2b18c417149f181f627c204fc28b013d343e0da8f749a1306d47d7427788ce09da680c0fb1fed1a3e079868e99ef34746844cf38202447a678c06722a5332e07d913a998f06ec7934cc388ae428a3b7c6370edd1bb623786ec997b0104743467580ce19d265bc3d31995329e2ea91aa907b06dc41e4c7d822e40ca126c29104991b1e07f86c698ef03f47b44c6d889e3f82629c1bd1fb9313e0348f928143070c050483f838a20fa624c1c92081147e0e1851e84f30a9413c4c4589fe473260ac5c31e7d300e1518f0e97fb0da426e4bfb8756135a5e7c0870112431a3ecc18508e51e4689b864c8d2b1a54000800d215d1dbe195832d1e7d1d0631b85a28e7b059c8ee47399ece01da39ac2651f1d19ae85d866a8e4b11b40e486610aa91c7e2a590da8e330e048a346ed87a211c235ec56d0b3d1a3627783048a3f04ac28f4687820642b2268c90f122a0e044884473896a14921c3c63b20620dde2bc803284ef17148ab427583ea3cea0f0c04907aa16041c340a188ca14842aa406182463eca023c57b081e1722021c11b05e6058201fcfd302f900e602b80ae8047021c08b81b31ee5005e0368277008e005c01183d31be1008e036806b181d005e023827700da01ac00b83cd179d005e00b806d00d6011c13b8043078e039407180d300de0184011803917fa1c7c60381e1181a128c1bb842108662f04605803f033a113c1b280a10d0e1aa43768401080614442db91c317f204540d58fa302ee0a3c187826117fd078602391d4807301b41e883d31bde0f4c74183c700da0ddc07280d3094610841e9803901ee05a42398cf6802f011c13b80430d7a005c1e9855d00da07840d88df283c30f4c1e6806d03c23794036837719ed07860b480f70072155c0ce8e94802f1af42ae806d00d6011c13b8043182206c400b827503c22f0200bc45500da01ac069801706ee45742688c07084210d45fc8361181604540cb851308023dc40bc41e180da01ac02386bd04ee157460881b10aae010c0708021007e03c40ce8c130796301c0f0826306620cb485c90692372063434384cf17f21aa48a7868d0a26302a0f0c06b008e01b40378bfd04ee115407180d303c22fec0f387a11ec2300414b82c70c3630520f0c06b008e01b40378bfd04ee11540f0823317b6300235ec06d008e01ac38c91d518191a2e34586bd04091c7e071806d00d6008c0448085010e2ffc5e08bf904f60c8c12c471984ee011c03683d1232d011e02181630e32011c02183c70e3e1c94287872d1b1614b47344725825e366a38fc0470e3e140c3a8471f8e3239ac32547198086058c86887190aae010c0b18375008e01c4036872d0a5a13fc27c8739095a131a38cc04302c61d041e38025002e3d1c38c80428e371b0410c4719825e4612387c5e90b4909e618e82788d6b06b43924275810e021404480e301c201ac010802304ea2f0c5e3832304b20cc40c64275810e022c069806b002e13448ae8435184d08567e386d122bd011e10a8043008e059413b83cd025e351413a91850a721ce439e847d895e131a21bc19d032e341213ac27707a63bea10ac3c701ca034c13a84a30842)) (q (ReplayFast.packedGroup 6 0x37d421991a913fa2d545d481d715fe2ff657b8ac19dc62b025d4d0eb13292d5658081d7132d27f65d490eb174d27de2b9858c934f3a0c1978efd083e00c4017801f06e22ff2172c09505ca246e27f864c883b13fc27842e5934e0b9419789a71236025420e803106e2007c0178e8317f9246e197891a931b15e431d491b812a269c48d832d07f23d8c2e9898d096e400420f498d87f23d8c2e9898d086618724c6c4dd131a116c4e3841e931b27f4221491b9236269c4c68ba315f6075c4c849c7805e007c0a0496f9e12299248dc9c712de0cbc196891a938f269c4b7832f131a27da4b7c9a712de10741b48371206602524b7c9a705ca02545aa89c707f225ba4e3c32d21d6271a4fec0531f4602ba4e3c9fd03ae271c7fe906f0b5a2b1a819c4dd204b04bc7e74b55934e0fe45aa86630ba616ec313864896ab0b944c690eb16aa2bf25b8c573040e163a4d3c9a7012a38145b84fcfa3c21922702c39f23512dc678789a695a715cc104858e934f02543ec832d134e2dc47028eeb204a3bac7e78eeb03ae27ec10184b515a5381604a87d9096a3bc44d380251c0a40964c4894b201b077442e4e05812a12d43ec8ef1004a269c7028fcf95e63a7e0ea88b29c0b025425a87d91de200944d381d703a623ca5b8c0950fb212d477889a71c0a3bac57d87d916e22642702cafb132200945b8c1d717452b4e8a38b7105cd269e1968095134e381404a87d915a5381625a87d90a4a37d47028e9f07f23d8c2e986631f9e3ff42d690eb158d3f3e4e38ee3136d3a7e8db90eb15f938161fc8e051ec6174c33190eb1e0a192c10185ad13ad381677591b721d62d560eb8ba4934f02543ec832d134e2b4e4fb891ba1d63c1410191b7123527de87591b71325269e19683f9012a12d4292816b0fb23bc401289a713ee15ac7b185d316aa198c27e90eb15a646b456349f795962ecc4e049a7812a27dc0eb8f051e1227f41018ee9134d2d5626b910d00b605024fed0eb1e0a080c4fe49f7896a14940b583f903ae2d545d989f69beb0e4c74f849109ba014c22140259bea10640188025003e2ff26fac45b0ac52ece04e842f033e2dc61ba812f09b9279625a814980ba016426e4095812a26340a48bb3012a2dc419689e504063bf420f837106e625ec8878a469acb0cf41af4bb3812a26341978149012a3cc41fc8efd083e0dcc172859f0ba63d8c56c8b6903ae25b24bdc2d50c75177616a832a86370c6c31d4149a36e025417280950bba05241fc8bb3065e26146fa897a97670cbc4cb4b9f87020dfc58749798702131a2eec149012a0cb44c682e507f23f3c19785dd1306264c6fa8978966301741d64a0384063c124f7c13921cd052604a898d02910b9677e85630926106a0a4c195201a0fe404a832d0276280c77e841f083600c4017801f06d208440a482e5092612445cf89ef040635941bf8e0516610b9609d83f90ac62e7c4f7820305ca18c42644b9f95ee075c5cf49ef93de37d44fc4a03976637a4501500d812a04ec79883f91dfa107c1b9859f0ba6375c2dd5001890e18727fec20323013f8631b859e9f9f3bf420d498d9cb63bf420f496f9e8e3d8a3b5c7010dd1176e1a58666812b0254268c71f063e199a0f8c2c50c4902562688ef1065a176c04a896f065e1dac20680931e763f3c0f8496f812a176c268840b01260fe4197896f12da3f8424b832f0ed6436c0c480ed057e245e2fa861e83e33cec312827d08860e8c01984bb03e1025604a85db01260cb42688ef1122e1fdc2068f3b131a3f3e219858d0c6a18dc10790a0931b1fdc79d81950c4a09f44c684429e7716542c783a321dd02562688eeb0bb60cb41fc80951e762b6c56c89bb04063d8c2e9861f055e3eae138819d05cd3cee79d8fab0406443c0eb91d714853eae0eb8b689e77075c4f14095865a13442ed8f3b1f5626ec56f83f915b62b6410191810b5a2ae42488ad904063d8c8a385d306ea02543104faba1d6075c5b64f3b96de075c5704ecf9f9e18922edcecf0bb5245e19789169e4f08042c74ecf8976436c19091789bb704ec26484cd0c620dd479d82e4922f0e5424884430b1a1afc31b8ddb00e2245a4c6c3a321f9255e2b68f3e922f0e54221858d0b2a18d402a90a08bb713447758fab09a20cb42ed8957131a0cbc48b498d865e255c1fc890b04063d8c2e98b4d1d9e451a4abc32f1289176e7d584d1065a176c4c690dd122f245c101890f06ea0dfc4ab84912086025622182af012a09c24c6c32f1319176e7938fab09a20cb42ed832f07f217762ee8203228e3f841bf849105ce243609c88508bbb3d8c2e9890d06fe133409c88488bb743744c1899113261dcc8eb89270596190419e8e8705de0b8c1af81dd0bba176c7f8c1130d6924365a6890c9e4f3eac7934fe18ad618742e985ba9f4704143104f458406370a775c4930ac53b7e31c832a9bcb0b148064b4d892218724b1c4930c3913468db84d08a1b143432644d1865e13444b189751dba2d347f8896c969b0fe44b78edd1ec6174c2d28213044625045a8892292c73c3c19684d112c627945a6809d07f22dc410182711dd610b24b1cf0f09a20cb41fc896307f237947b185d31dba3e8a6f2cedd15b23bf420c837106e63b7c2cf8915148925862e9896096a30b2c79c496396a227a45bb809d04063d8c21682710ba6) (ReplayFast.packedGroup 6 0x487a072c38723520e442b6842501662dc407289011c8b362c90d490181a248aa072d1a9070e135426780b3072215b42128b710c4a48ac072911301a200cc7a081a6884b0e9469b40b3870e0cbc16282bf1c8a46a48fb856d07220e940598207046a089c1198901084a3e142d04425a4b618246c590fb0b42486c76281a10c3617cc06d901d06ae3a8c75d81bd084924068d4838709aa47dc1198227046a0b14059856d1c8a0afc19785a309d6069c4808e97060d49862ae81a721be023c8e18032a45f08b41844e45858a0e1c197856f0b1a163c1c883a5016608041038e45245e498400b8fb10f7d49863b6921b1a3213540c181a6870f0e1c8d44901834e495c48052538a5a1582480c1a717ce05ac92990eb114624049288874a1ff0ce443b4387870e47dc2b682230b46083c82b43879e6e43fc19791f7041e081c92783a905be00ac1c3525f85be40c2927c809002e3c243d3524d8bd217d4130524180b6051a86dd241160d039606980e509453536123826c9a8314e486d4be79a8235345f3524b84ca0d7a73ec391096e137273cc5e90b95391e132905c9c8b48bc925924903de493271fc56f0bd2172c71ecc030b41347e6858e4504ce38f2689ccf71cf2344c1358e3a9a33024c9274d0d9a1a39f468f82691c8d3436686826504d63462686cd0d04ce38fa92ec339062949669149258a40f060c903525b8536097292cc4bb0c7542e614d82a10b953ac62b791f70bd245342e54e6181aa42e2693c05d0b1912060f7825e884b321470b8e611a4e3ac473f8ebb1d6a03fc0318087051e11442ac84250901495e0df812302c149560e08f50a4a7228447f887324a3091c8634731981e1cc2927c369006547a621291e8a49b03ac12c4c0f981e2fcc0b38d4aa49715bc2e585cf0bda492672d8416981f058c0b48c0e86e30dc420b52478926444a922ccc51d3237c43898e76a48719048805241956a0cdc537523f839215540758356a45f15bc87b85cf03de48ba91ec4bf025907ce29185250832060c0f9523b830214927f8c08b08a63fc2915c6252456187a91cc03b19954886914863a942f285c91052378672282a91ac33924670b348b1523181ae03541ab522f8b9e17bc12c522985ae48a281cc05720710bce179863a98fb0c4463e522d8a86158a915c461094548a616c8032a44f117c25152259d1a3b241888e32a44718a4263522194fe0d04512521f82fe03b290ec4bf05b218ea90dcf07006604f426c52198e4a15540e38308a42f13c490ac6390601484e19b88a28d2b01a434a521194e60d0450e4a17867a0ce450b520f86720c4a906caeb0a5e2bca905c11f024218ea904c56f1b69481e26185249b7b057c27c4409887e36f42048f22a40b13d484684f0a40718f431f8a6ca403035c06a8358a3ff0a7c1ac43f18a020fc28fec347211d47be1c091eea3f715048db51958a0246528f8c54123e143c629d90f0a1bb14e486e51f5840628128f8c5030ac147be1bf8b12892b0e0424a51ed8692479e2fc8664892b0dfc5854485892a121407651e58406451a8f1c3c30b3d478631d83778aee0dda80dc393203540062bc9000a3b70e3426e51d98966475610191d385ce0b84097862f226e13728e7c4fd21f50ef61118577077a168a503cff7140d0fc61e083f0a39b3c1423e85810c95472e2f891b70c3e41d430e4215850e08528dcc2c5093a18825bed14116f92c461c0837f162146b68d082e2a357175474351a7827246ca8d0c12f232f13fc87d515d8c52145a8a9c3c11d09453e09c8d1ca27704e4173513786ea161a897c5d50ad616f2402c2b122820cd44028664a23f080c170510987fe10aa882c37f08f943f609c9186a1df080c38c50e3870246ba868c4f309ea11a42aa50bb8272133285cc0e909451e462b68790a15b174c2968662a147077443650a18ba6468284dc5d320c93d4e1fc8f528837119420d5069897a18ea832c2b10c2d3d1e1ff851b0a3218b42968f470b75416e1588614a0a304e4171504188ca106281ec56d1f4540d62fb848b0c3940ce1e083f6a003087c2d14fa38782167a787c56d23453bf629691b69dc704e44624ec1803a00c41d44e8380a208f269bc20f0b2934d62a590dc994f190432d4bfd802e1cc25d9c41b175f1194233866285bb0b6c16e8032975311ec7814b579d8211025aac441020e12a2580c12f05c52b361b4841895830b6c2b9863a93f30ffc65349c38452193a4d3c2230ada16824cbc62f05c12616158847b0b5e1862402c5d30c291f662b68590883b12cc20e40b7816e16a42d78b38816f2ebc2d68b40812b058427c4025812a269c04a80b7096a3bc43ec8eeb004902de05b891b012902de8db80b685cb075c5d340b7865a025417287d9096a14940b5880507f2261405b899503ae2bfa05bc3f9012a0b9425a87d90a4a05ac4028f0f130a27e41b480b70832116c4e190eb132d270e0eb8acd13862c045fe809d09fa34d42ac8d3693f3135c5aa8ba909fa2b024c2cb57130a2ecc4fc4df588b63bda4fec39f0b1920161728095096a1f642928df5100a1034778809313fa0e8401982db096a2632560cac103ae2bda560c1d7158127f604a87d91de212d44fe84dd0886014c0a049fd85ca025425a87d90a4a37d4402840b0312024c24b80ed13fa17e433149fd812a12d429282e50fb2)))) (q (q (q (ReplayFast.packedGroup 6 0x3e5e7cb83baa563079c14482189bbf2c5c09d8952887310e46ef52af8276256a956c0250a454aae2a89090a53f080c47d529d827225ca2fcc5f90c3d4a4e1008fb0a4b319041a0865a9c9315d42e548ef8bd6187453d861e915715d42fd85ca8e8b4964476874511e222ac71588f291571d14478925911da4a4c45588ef24b223b494f8ffd065a21ba455d29f253a22ac3a288f124b223b42ba85fb10624a244378229045a0ac41018e48a53f475c94f88ef0aea17ec94692890cca4aa61109078a53f475c326874511e24964476929f0ba6199433181c906a20aa4953c4e70b494a7e8d78f630c260dd421183f908de4a7a951c33706bd4a76951929c9c830ac472052a5a41600ca951d25911da1d1471588f0a54304bc7df529f8876232a94ec64f11e54a6e8b0825aa53315d494bc3c125214a4e2d485ab11e6408445e52918bf6167a82ac01d20a91d163ff87451cfd4966948856d0b1a0e7c46a91f704020e8c1c7837524b223cc8eb910f110549663a287ff1e1211f4441925911c14a46948929311e63c2444152918ada4a4494ac22323454a4e81092918ffe1d1473f88f1119615b445e84771b6a21bc94885af11e61e442e9906511554a4694888cb0ffe1d1473f88f1117a11dc30c52918ada1ffc3a28e7f11e222ac1588db510dd1e463c88662a51f0e7c26b5113a22600ca946c5fb0cc54a2e2a98666a51317ec2d0528789760dc2684c3af0a0e0eaa167c2cf05c50ade15b8fd694f7198c83a866483b30c4422985b91a1229ec0ec889ca50b461427d921780b6135a90ac46d1ba939e62ba8e78a11b04740908524947717a485a404f8216013c08d8f17010208ac11b83ef242e423490a8a3aa42f042c027808107ca0fbc11b822b242d3fae14a8feaa42f046c036921702c2036c941d00124d200ca940c5c504b549fe22b866a8f1309a42138788a4fb0a9c130515d8a5e457432c527b8a12193267fc197033a33fa6accd5919bd49e667281991abd355e0cc8d569ab306646ac4d6199d206646b052779072080c3ce52758eea1e5c1348cf88d170104135868b1979375615686069b9732140b38dd498e7372c0b38c72a4e7458412c4c878a26321a657ccaf0a2632a2938d1b710b5063e288818e9fb3458479e42b79fb20ada937cc2b02ce36ea936c0d501d21292566c45b159949ae04e88729e5f006c7974d3d9a7a059c5f0525f89f6159a67dc089010e33ea366c1e904ca1b32797c02f07552bd6018802f24bd27860b18cd893bb022414382651eb5276e0268f2e93b301340a349a1a17e0ecc4c5c00d129b004c7b0471b8e362bd445a81d512991c6e38d898b03a623d238dc1dd03ae217a33ac6750e3521a620885288f1714ec2924789934221a44ef89c90b5e27743c587891cfe43ac4f049a190d2277c4ec89dd078216a44d089daa37301fc1fb49d98f161e244ec89e110d243ac4ef49d9a36e17c42a991b924d526e602e8210934315b42d182231e122682434c9b910d244c40ee89d8a4d70f042a885a5044203b2934c5770786168a933c2450b994996331854b24c7119420b52618aea1682927c4bf09e942ae02e8d18876310d41d84d1f8a9642aa063c24504d2347a052c365089e01a404581b30d361a4c37b8fa70d1210047e381710149005606680c7018600527f2c0631fc9078621181e0a48f113c1b283b2a47f097412c81fd0b91489e1f7810b0aba489a058c10708b610d4058801f082d48b62b785caa45717ac30f521f8bd6172a867c211047920d607c8078906315d48674119866e45c2089c11902261322416c3cd1db520a609d82e28fff1ffc4188d8b209e39a4414852d106a38ac41647ff8e5a14b400b87ff0a0a44fa859c5eb21ed20d6038806f0b4a46ec2e98c99106942be1cc91a899e70a34679467382c619ca65ec0f31979054603281509c87022c7214f8780ca3e1a0d7c1af21653406362868100ea001410c401182ce34041e88f250e2a004400190aea1b3021c7b750d1892617a420c4f85809e3d227a0c663055a199a767c20d23ed3b1630286649cff472c7a74e3f8b1a2dc48d24e178a8e158a2fbc5f721b11efe29d85628307015c02d81a681670cc40598183065e124c30e85d31c2e1f544048017101e1efc31e83390cb5385e0598183092618941628ecf2306385c29f85629c2f48b4076418381660e1c5b8832f03060e7c0f985950b1a18d431b84dd027a1cc4019806d01c2038c1ab91c3249d1cc604680930881060e05983870a1e060c010806b00da051c00b87308307060c8d44c7d811e024c29441838ada060a607c15d23e5060e60780b316e20e1c1c78ec50986060c294840b08663b3c90380270a9a3e12607c32f16e238fc12f8f410b1e02cc1c3838f1d8a143c0ca84bf181e049431d4c0f897e009c27990d1247e03548a4863b241648a4607830d1c2e39fc6ea8c7d1d45470e18182290611444e9148dee9f0b07c40764f4196e202cc1c3838f1d8a04ac091817f0a1e434271fc32f1c7d3b1601992411d77023c04681a69c8b023c04980db203a4672480c3c50be6167a1c3c3a31a6d02ce19880b283e715c41c8858c81cb03cc04f40b396e20cbc1c380b3084a46a48fb856d1c7e0e4410080e50c3e18942f985f5093e491c77b81f31c8a3c147d887ce83e7133c26a855d03e6069c930808f2386) (ReplayFast.packedGroup 6 0x2fd220ec09319720d9422783ba813306e4049802b0032024404784550132309c62f831105221a3c1dd83b906c20f1c64e841d07591a3e049809118be02345e9845500d2020c3718f991f4e3e7c89280f3187608cc6384099811a023c62786e30d561a3c04c8bc30622045c41e468f989e1b9c35d8f2508aa06e4048808f1836045c2898821189a0d0429b4099989e3e6422a81b900d2037c06e8083011e0a4404c8f9f01e603d460e8c29045a417c2d24679812602340418091011e2f346488c2118b219e46028099192d19e60498c91011a2f34015801902a2143493d864d075a157465b8c8d087a0c0621387f282a3024c06f80db011e407204cc1b3022e0d942278513198e313c8ad86e30dce1aac3778f25107a05e420081550492092c04c809b02a1031e18581d0804700543cb80930122023c42380230bba1f3c11187ed0672324462c8c47089e0d947cb8fa480470c3400a884703a21eec3f6833d18f500563cb80150046031a0e8c2230b4618dc18040c78fda1d54847809f83ba20ca011c6670c9e19347a780dd01b603440468027003200a4185816100460cbc1968141058e08440e880c7013e33dc8ba875c813f193433381d1018e024c0478291013e309c5fc81b90cf1027e326866703a2031c1488093011a06d433c8bd318e2409c04f467983a201a404186788047036c013830b02c2024c0418091011e1a3c116823317aa1ee460d8c5f18b2008c6218c31036a113c0f382951ec11ee6049808d011e1ee45e68c91184230146238c3706ca045c33ac28f03d6010433a47b98126023c1888c19184e2fe4227836505d61ecc3dc85ab1fd52f563e287cb0b5640843e0468f80d2024c041808f03a2031c3478c6b18e2307414881b50cf3113c1b286788d1f074406380db004e05840468019011e2f745ea850b028e069c39d8bdf17c22efc5f481b30d1d2f5640387c10f561f5c308833717aa15746494bdd805600641e383cf17aa49ec2ae83ad196d2f5606f80d1011a023c2548c9317aa30a40da868f8332027a063c06901a2024c0418091011e306c62f8c5918aa113c1b281b505163e7c7cc83b3078e0f3c630855d1e3500565e880150c9e2104049809118ae320406385b91915031e00a80931902023c60f864f0cc246746438822802b1e5c063868f0caa01a406e80db0122023c5ee801506160d44600830f045208b46378661182e306c62a8c6703560a3463a4c1783d2305c6208c3303560a4c63ac60d1c8531be007808f189a07a460b8c4b187d3136048808f1836318c625cc4f200620f25eecc01045a074604680f101fa2f22011c08d012203c45e340158d1e0d94227806901b602340138091011e074460d8bc71896005433085a518ce08a4618822d0082058462a8bff051a008a00ac0910d1e07440478c1b189602345e38365089e01a406d8027236e2f741148c310082058400a8bfe98970ba417a82f70b4a2ffc3308117198e318a0e8c68f06ca113c0e88c018b4a17c45eec0dd01b6034400c802906160d4419682c7219d074603480dd01b602340138091011e0bd41148351045a058414181d1183a2f246198c010082005608b80150045074604681d104ce09945e241d1861e1c8c3c381d104291a3e06e80db012602340488bd318be2f7462582f5045230ec116804103d209a41a8828318e20c3c391878703a61a3a625c0910126317c0478c27010631342d2828f03d619848358cb897bb024c0469092818f2f443cb8839108215ac06385d30be221142d585bb17a221040638661233a208c046844f06ca0ecc37186e90d123d945ee8fa507fe312c2898bd918a208a41168c3f197a31d2625c08d011e30645e18229045a305c65e8c1c97bb024c048808f1836318c28992bc818f023404885a5045208b4141879d018e2f742dc8c09978e30c41358c5497bb2f7463c826b1881031e049808d01222f4c0638c5e97a315d494847978f2e31fc0478c250122317406e80d1195e2f4460486610be2323c42283110f9e0cb43f682c70f3a0ac46374bd1995e312c5e84c398622323a5e8c08d01222f4431b85a3045208b461c828324ed2f4631d857517a22102625c0dd01b618d431c8c090b46312c3308ca89897023c612809118ba323c1958c4a99530bd41ac4c4b86221f3a604c09118ba024c6548cb30b3e16e42ba884097db024c0468d5310460ffc40a848f087d2f460488c5d012632a42dc8cb31072037c06e92bf20e6460c68488152586202c1be8c9a8f2f193c0488c5d011a0c2c5e8822d04521e5c6378283187209943914bd1811e30940488c5d01ba036c00c8029189607ac7d286c11f4e2f4461c821104c60cb4126916e97a3024462e81eb011e30940468bd101ba036c1348e55049a0c3c8b7479781b6009c18581611812024462e808d045a08a46378283187209943cb85811936009c00c816317da3d5465652c38056006440a83af07fe4b063b688229a1300ac00c849923060fdc68483f2a57f037c06d8093011e4074657c08f184a024c65752bd904612ec2954caf8a4e32bc41152bb89220e54221859504fa410a95cc031005e0b7a926c223058608f402582830c4a187c085924d003a02020a5c39f029643e295bc09101264182104c573041243e295ac54b0cc50b46168813305c5425e2809096a56710d4083845b0949)) (q (ReplayFast.packedGroup 6 0x20e42b68db50f3a1fb416382b1080217468478335228110063f688410f76211406f80dd01b6211c30383590baa0cf4747414f9d0e1fb2039c0930122174200ac015029e1fb400a814f011a02440398401065a0b0c3474401880200540a78223209649dc7d887550f9e0cbc0e9877e80e7100400a807301ba034433c82c7003200a4111904b219d19e600a814f065a1f3c166875502d20b8a33ac08d01220d7c7d882af04020a0a238c2471e01100600a814f00e61d542008019004e050406d8161061a2f9a200c015029e1eec3aa80db004e058406e87ed061a0cbc3e78351066e059c6e6430182ca3602124c07302d234f20b7c027011a0064047816e82f31cbc0138019011e05043b381351a79053e04680270032023c0a7816f834e246c0a3416d87a611c20a7c14f12361cea0a7c64d0032009c0a0808d011e053c04d83d302da1414399416d87a6074c28287d6829f475c8c3876081e703cc188814e81e7024467c80f31a7d053e04691671a8603ce0b38720814b113c8cd402382da05bc7b940158046255c00a4023802a008c8fb82272095026e4218d588047005404d904b0046053c3f687870c9e08a4079409b802a15b404d833501ba036c1ac859f0b4617c401180a50462193c42291410f39029600a809b01ba036c1ac856d0b3e17c4011848f014903ce0468091181203cc5e28265179103ce13382691865029604680910f7621143ce82b118aa2f24134910e8137005495b8093011a020c048808f060219e438e87bb10821fb42008d510f9e19d419b8c2118b22f346488c6b180a0924123824b01e6113c1b281b3022e02940678f7307fe1abc04d817888034adc0468091065a10043ce91f70452315c5e5826718d119e624780148ceb02440478c5d18723092247c56d0b46270c8fb441d8452412a180d04b029f08ac8fb4023811a02448c64015802a008c06d802702c20c043aa87bb01260234048808f091e107411a822f04721d046e8832b0fda1f3c19b8f011d3a37346918e5d1c960d940a78674883b0c04247841d108a02340488679065a1a3e14192930f9d19e63ce801900520c341088678891f037406d835901b6009c0b0801901a2020406e848f0d1e0d4419682c68d1f034400c808101b6009c0b0848f108a1a3c2d285a30cc2467a347c08d012208c411582830f3a19e693b8e410fd9142e06e80db06a1123e8db85f10b3e169431a822f2086188491384f4883b02443dd808d1e9e1fb4423833d083a08bc11582831a261e7220ec9150b4910062d2808f0ede168a1d7c08d011e069c3d9877519da1f12180c01901a24084040424d811a023c0d380931ace36342c0927519c105ee0469143009d03d63c7872322fe1e32063ccd10b023372027c093011a10f40488d691aee338c3c48d8e8047475c00a80c7009e088c011404f812239e4027409f8fda027c3aa404f802a031c4238091011e21043f680f50bba1f3c19c808f012217743e7808d003200a40bd82370456084411a8307066218943bf804f19f905ee046809102f60746161828282f702443ce9277048e38ea07ac83901ba036c049808d003200a41ab90830efe0cb43ce9277042203d440a843f1e2e1cc207ac093011a0274685871907fe4b0440d40c7a3ae031c07a8f4f108903d6063809923ae1f3c046809117a207444208239046e0a0c93b87ed0f3a091c1588e38818f475c41c8093011a023c11185a50b4617c43308635108a14ac2d58823101613c427e83ef07da206c23e843d0702205204cc091011e0d1c2ee4097812602442e7402381be0374852401581ea026404b814d233e168c011801501ba036c06340f5802a008c06e80db0126023c29486350b46031e1118358812f025c8b6809981ea00543cb80df01b600ac00c8555083a054404c85010aba0eb465b880a813320e4063809882a312cc27d84f481eb008c00a80dd01b6023404784e922da10745eb8c2b0332420c3bf40c7a30621142d5880b091e0fda04cc81b107200ac00c83af102a0e046504097804600540498091011e025c60d8c5f17fe318c28980c6812f025c00a802301ba036c04c835901260bdc6404099802a008c3cb8099018f037406d83590126023c17b82ff0b4618d4295864f104502661b2844f01ba036c04783bb0dd23d941ac82e905fe3d7460c851318a1025e3cb8c110126302c1b2808f17f21154289808d1782026420384010842109c04b92c3180d026622a91df0de1025e0498c0b011a2f0401580190842109c60383ab0a160eba011c0150f2e01a4049808d010600ac00c8091011e008c0638d510cf205446db809917f22f045ff8c111816144c148845506ca03d4606809708021084213864d180e0fa41d540978522144c18886f50de61bdc36886af0d3620f40bd8097001e093207ac06901ea3de20a8c0c71aa219e406f80db0126023c20e876d0d1e054480e80910126317c0468bc700560064286864d075a15741808c5a82a310743b68093011a00ac00c808f06222f0c61381510a1a19341d6855d18460c0621e8cb706011a3e20e80df01b6024c047901d0eda024c01580190122023c286864d075a14a42ae8639196e0cac3e0441d81be036c89885548133031c3278d510cf202340138091011e02645ec8c2d18c60c44148841d0dc63e9c3559125226630fc0ca819b1fb6) (ReplayFast.packedGroup 6 0x99481f8fc697930f8c6724bc799b208a46684bc589ce33925e1c5b704c12f063b18cd0959b003c10c4a9f80d6042407649c387a2338c2ae8ce492af0c3c0ca818c91df0a241478cd71ffe3352423d031224d1e360d6878c908b0f3c674484381f601e240dccd70fe708e466c47cb8202184424147c5801a33a23e0c26505711dae17c8cd88b67337406383cb22421dac2d947bb8b72456a3dcc2f519b11ece0448e708f2f335488e8cce8f1b13a466647678f1a1d9a3c7c01314cd1e36080829707a249fa3c4ccdd0f0f10cc566477b802a33a23b0c43319b916d67d286c90dba16d42db85b919c21d8479845b5866a183414490630bbe116432a8ce703921dec0f58cd5054a16d410d82e906b11dee3068289043216d636487071e9616d212ec60d05121dec0448087001633546678f2b04320c9c15282630d92097436e85b70bc11dee1448f610f4207ac668827984f233523b0c1ab03621d823b4c46300e21834144912d19aa07ac7d28f2b0d923dec13286dd0cf633442f085b71dba10cc66e90b70ecf2efc3b1c23719b11d866738521199d1c06666844789de339a19fc08b088e1a42006c76119e60f3c146860f02021124034800d07661ba47cc87010e061bf42d985b51986179424190c3067e3e7a006c60f051a04041e7844900d200341dc86e91f321c0438186fd1f3e16d42f28483067f0cfc2998f4a8ec30f3c22486d71f320ee23a7c74f0ebb08a466c474fa47233423a5c4e919c91d2633083588e7f112422b8ce319d63c7c33091c7092e429a39bc1ab24ae333a397c4eb19c91cb600a860b0c1a338c66b829f0e2d1c8e1b0845707751c864108fd32265159628084990ac91c766f38afa8e33138c31d47058cf2484c45a46798cf2223237aca1721b51a8607b86a08de72b7c09d894a8de337f446f415f82be13ca214c429026a04e4488442990d604ec42444278852367c2138ce2885310a42118ce08a8b151484846e586d20eb2368c5e924c119e687f88788cbf193432f84e70e1d19d65c181dd11c5197e32785e91f2910be094818c88030cf491b43af949a2a7c19b8ae0863717bc30f4267962e22e40ee8ab8849b0424028808084930f445f54179a2220e9a0a1c64d22ee17ac47786630c3a14b42ae872c812f025c31a8c7c81e70e643ec40df8ba6269a04cc43724f1005604c80150126009c00c80df0eda05e40ca8141028603cc12480f520361d242d6873281e705e409a80f28493024439f873707fe39e43a5414381260234047901f028606746814179802a05e40bdcfcd1e0905e604c808d011e05e40bd81a683a3141c881417b825e03ca0bcc015011a02443ba8a031e0a1d7410081d081bf037c00a414381260234047901f1ab5026600a809901bf00640138147011a023c0d3873b1f9d026600a80df0b5e050c04c808d011e3f3c0bc8135086e13f43994179a15e1da20b7c1351f9d050e00a80df0b521d247e7808d011e04bc09a81a70ee903d61cf87308133023404781a7025e0cbc17182cd05ce3f3404c40df81e60234047812f034e037a079cfcf0029037e3a781350ef5027e1e08956813300543e285a90f95005600a8099013d013e06f8e44802b05bc48d91d70032009c0a1840101a2020400a809901260234014808f009e03cc304864d09c6139c295873b0cbe187c2ce8597047a18ec16f832d01ea08442bf85b10e0a3dec7d28d6f04ce334a079c0db004e058406880df09520064013814301a20204046808f0e7603cc0bc8ce31aba46fc7fc417987b61f5c39981d30ed103ce046808f17c22efc5f28bf1033218443bd404f802a037406d804f06b20d44326913909c60c6a027c0990032009c0a1840101a2020439d865f01b60584015801501e61934161864f09ce08cc33a91f7075a0934398905902f61b9402740f381320064013814308020344040873b0cbe036c0b0802b002a03740468029058e0cb416f864f045a08cc32684e309ce18ec33386750ada03cc1d680c7075d03ce06e80db06ae023c38d80f31aaa05e412483390e5503ce079842e8ceb024c046808f17de2f845df8bdf17ea2fa422880f10332019408b8d0e8cbf33e4390876703ba1dc2217c1990ec510061e08014813344c404784010132197c3ce86750cf2460c40a80911cf221041ff842f1f26202a33cd183102a024473c88410f9e091c33c882307fe47ec3e787ed01ba036c0498091108e0d5c19c8e808d1f05048c24679811e350233ac0990be2211c3f6865f0f3a460c40a80911cf2210400a80dd01b6024c04783c11a82202c41183ff085e1f3c1ab8339048e3a02217c32f0efe027421683d5085d197e04c91fb108e1fb432f832d0f9d197e19c8674829f0b0c30f4099908a037c06e80db01a2023404787ed20e2210432f8099108e181c1ab90830baa0cb43bf879d058e0ac469081991c2502660a7907110821fb442280dd01a2024c04880990f9e1a3c33c801507821b4400a468f829e02643e7865f066a00548388841108a1a3c5f686d1901616ac81688390b2e36d2347d2330f39197e0a790710fda024404785dd0f9e423c32f46798f3a0b1c15882471cf5197e420884501be0374049808f108e181c2ea83391d8e387c2ea808f0cbe144c200cd411045053e3dd840100e6174c2fd814f108d1006422801501ba03441e0880b0b56))) (q (q (ReplayFast.packedGroup 6 0x334402881e719ba3d8414b8ceb19d2078406d43698022337c1b483e58e5e33321b4c28b19a6031c67180ff06c206a414a901286c3031c67180ff0516334c04380c3199e06fc0e08ccd0f1a336a1a2c0c719c603fc1458cd3068a021c0008009199e06fc0e08ccd19b6059c39c909e868b031c67180ff0516334c0d4873d0d22339c14a82890ab2336c299807b0d021ae41af81e284e70f9c67241e18022337c1b7828b19a60a541478cdb19aa07040e4827681b7031c671828b19a6019c0d480e719c2109c1b1847f0dfa1bec37c86df0dde1c2c0f08403051e0a2466885b719aa335c0f7827304b500461458cd3002233340e28cdb052a031c67180ff01b62efc10dc3d1089219aa06dc28b19a6019c0638ce30022333407f8449037e333c04381a9038a336c14a8f9f1f32035406d808100a233741e4904681b7031c6718449002233340df8ccf010e06a41458cd300ce03fc0e28cdb052a3e7c7cc8ce5078e0fb48238cdc8023031c67180ff08920a2c66980670352036c66d81c1199e021c00881e59f3e3e6442283b880230a2c669828919ae031c671844901fe00440f240db818e338c22480ff0516334c14a878c818f031c66b80db03cb1fcc5df40c781b62efc1458cd303520a2407e80c7078e0f941f58cdf19ba0d844d090530435031e06a81e524da0a2c669828919d2036c5df80e71e2e02048a480c7003a00d466881e704321b0433b820504c6099466a825b06d211020f2c0db177e1d8c30480db177e3c5c67480c70516334c66881e7055e08ec06d8bbf01fa0a2467480d519ba195c0248cd50102007410c86c10d921b0c33b87070dae08142d88c7704c6190c66d8f3d068a0c320bccf250e29036e67480f701b5055630d84a881b707941458cd30352036c66f83d313420a5466d853302aa3d9c03d40db8516334c39e8ce703ca06a40bc8ce10116036c672853319b633c4361867f09d6333233fc29505d6087400786708a670714070c1671999036e5e4817919c2022c1458cd30e7a339c0f281a901c2036c2998ceb19ca19fc7c88fd700ea33746688035000a0d9c27185970c763d845ad82dd051e335c8a68cd48cff022c1458cd300ce06a407480d50cf61a0433f8f830d52455435c8cf1051e0a2466d8cd7038a07045e9861b199a333c254912b0a26155c0be8f0103c505e65e4836f0516334c39e80e901ce05e466e803d07b201e433d8f7b1f4a33541b48f3122ae12ec0c4916104c10da62ba85c50b4105e62198e611dba46142ba817883cb03a406a80bf06d233ac39e8ce708aa114466f8ce106de07941e383d919ba10cc73090d1094907961b48ceb017e1cf4673845519be079433d845119c20dbc03c8ce5006a00f41f18cdd08664464730473d8516334c0d481c70392333439e8cda843703341458cd308aa086c67381c7039233341758cda83cb3dec3548f83019a0a2c6698fa5043233540f2800f0ed21c546664769835203a407381bf038e333c673845119c20dbc2e2829984c2107c187907a85172f7414c81a902ce339407b8ccd19b207140df81c7045208b466d8ccf19ce33a46688cd70516021c01d84eb19be0f4c22a8fe485332f6407e8be50352039c66c823104522efc6748cd100c60a643b4868319ce1b645f48cdb05164554670835d0e6a3e3c15d8cd504c633ac0fa928097d32f947c18155835207140e08ccd225605525f2c67b05322f7215dc28d05750a666748bd901f201ec1e98ce519be167467584eb053233325e9c1c503822f4c666476983921da25f0c6bb0dcd2f7e22b845919be2f562738ce685332f5414c816717bb1b545df4bd58daa2efc0b38bd497b316d466b4bd58ed233a214cc6d50392339c22c81c1199e2efc07b829921b11da62da876897a73fbc66747698ed233ac0738cd7056f2efc66d835d051603dc3ae8cd100760adc131826519aa07d42ce825b19be171485e8ce08ed32efc07b8cdb0b6a335c3068c770dae1d7433f8fd719a116d61168cd88577183415d4299977e02f414c828d19b6335c0e281c1199a44ac0b3822723d63342299c063052e3d8438580051d25120e038801501da44b414282a9053e33546698cd7011207ac10c80f916b61b242da86dd07b6418c67185b90ed2338207dc297088a11a422e84630bca339c6718ce107b603ec19f853309051f1605e90bd00762f1a19dc47903c60cec1af45b399ba0d842d947c1845e1f1466b46d58462336232bc1eb051e337466880c7009209943e086d504090406675860f089a0404142872f199a01940dc878d19a60a8c66a915f0e06179432b82928f1b06e403282eb0ece3e7c33886c3001e08723b3c009001640aa351c60f02020a1415482a519a633543b38cd11f4a3ca43e0467d850a0a7414f8cd319b607ac175821d0d46208220ccceb06d3115c22c8cdf05272f14673424f8112167466f806919d203bc06c80d501ae03441278bbf02162a7c6718cd70892184414382651eb206c4673878d19c9093e0f482010b3a337c67480ef01b200ec1e98079217a19ec33e868319c21b2c14986770db2335c1438265049e081415c85b7018e18441b48ce308661062149c10d19c60a4c224844d19be111e2ce8cea85270434671803b0526332c66f429381de018c044859d19d60a4c7c0870b199a06c42234bcd82ce05846664bcb850e) (ReplayFast.packedGroup 6 0x8ac668427781fa1d2c6738459045e019c0918ccf010e02f429940138026299a117c123199e06dc20140cf880a33ac2268123199e06ac18e8ce1080a33ac013802100220d8c07680ef045e334c0338087017a0444017802d019e1a64357870304ee1ecc2f38cd50b6e0a6213bc123199e06ac32a822f19a6019c0918ccf010e02f4013802100220d8c07680ef019e1abc18e8ce104ee336c0938125022200bc7c487b305d233541ad830f02fa144420f85c70c75004e00983ba863b10146758027004200441b180ed01de08bc66980670246333c04380bd022200b422984070caa06ac06786990e961ecc357870319ce335441e831d0bcd101e2028ceb08a6009c010801106c603b4077827719b608bc66980670246333c0438125017a04442038cdf02ba3cd41ad8ce7061e06dc7bb883c880b004413b8cdb080a05741ac4407804e0084008836301da03bc13b8cdb045e334c0918ccf017a0444227840300ce021c0db8f89019e0ba4357835b061e20f2202c027004200441b180ed01de09dc66d822f19a6019c0918ccf010e049c09280bd005e1954330863b19ce06dc2028ce108a2144c06786bb0a6d10162e0869086c708bc669840706c633540f584450246333c04380bd080a337c2348ce7036e3d82202c53519c608bc669840706c6335422280670246333c04380bd080a33ac236846719ce33840db8845201110160f584450246333c05e801b14ce1b243d986eb036e1014673836508ca338229ac40706c63354222822f19a6048c66780bd08be339c0db87b2880f08bc2d88406884f03dc5df440781fe338c22e85a486c709dc66d836319b20bdc39b4363888a08bc66980670246333c04380bd0036033c34c8f9f0d361abc7b28f990dee109c675836308c6116c66f8ce30f1e101622280d907661c441e38081177d0d8e0918ccf010e02f4222822f19a6019c06786af0d361bdc2138111005a33841b18261061e20f4201c74b19cd0d8e6708ceb088a021c05e80670d361bdc7cf8f990d321c0c2db90f706c6144c673846908be337c67183650bc20ecc23b840286c71114017801b080e10141b283630842337c66e83ab07be3392213c445022200b4235846d08ce337c6738ce10a2620f41b2842684ef08bc66980670246333c04380bd022200b40da85350b62195c3578277088a11ac23684670d36337c6738ce10dee144c41e83650622170c20342778cae1abc29a85b10246333c1178cd3024e0494016909919be1a9c13b8cd48d4f06d405e8111005e07ac18887b31f4a05f422786c10a2233847d3841f0b6e094213bc27715351a46292841e8cff0da431d4657824a049c29a8123199e06d404380bd045e334c03385b1019e1b14016909919be113c6708fa519aa171454d45b18042009c00880ef01fe03b42308ce28a6b048c6678021004e0044675853501de03fc0768ce308ba117c22d8cdf19ce338428985b08b8716dc54d8cd48b6345645f08c528a6b33ac0918ccf036a08bc6698067010e02f422685339f3e3e643978cdf08ff25341dd444d824a048c22c845719ce3cd466f422f8ed6049c092822f19be093e2cd863a845f049c09283ed19d6048c66780bd049e1b545df822f08ae044401680ff19c6116c22f8ce119ce33a41b2851307a60ecc3dd86e319aa1aac377883d084f101c18ec30f178508be36a822f177d093e093812507da33ac0108027002203b41278bbf0f82042c671424f804e008400880ed01de049c0928123199e02f4117c3ed19d6115c0438ce907a61cdc7ce40bd863a109c67580bd199a049409383ec817b009c14280210022093c2138ceb063a17f40768ce90bd2113466f80c9022202f41178fe3177d08be118822f021601fc66b8ce313c218441e788c2817b009c14280210022093c2138ceb0bfa03b4674844d19be033405e86a71e4a1bac340807b079e0ee203dcce302162efc0b383d300f5113618e859d19d6109e213831c849f0c741278ceb084f0a345ec424f849e11ac66f846719c20d942368ce708c2338c18e80cd022200bc00d8021004e33a41e783b30dc61aac213830f05ba20f41f6812b199d109e127860308ce33842368ce708d6337c18e8285022200b4008826119aa0a4466d835b107e0ba46638ccc849f0c741428021004e00b400880ed084e098466a824f178d109e0138021063a00bc00d82dd097e0fb62cc863a863b334c14a828f19b6335418e8cd300220a1414a8cdb051e335414b8ceb005a09842e1921d06a10f9e14b8ceb0022118447742778b8618ea030c285089614b4008806105ee3ecc6678111024a12fc2758cdf0c760f4413b8ce10a26491c37186e70d561aec41e8537061e19541ad42779f6600bc030827719ae0da46758297045a334a1b4c4670b82455a13bc28d050e33ac13b8cd486c306f439b82f719b503ee14b82190d921bfc36e80fa868b113422b845319c6337c67080930e2d0a2e14480fd035a079c10c86c51eca1aec2738ce7089620642ac87b30116335467085c51e62144429a41e185423eda063c10b010100460f08bbf00220f1c0638ce301aa02040288cdd07aa33a20f0c011018e338c06dc3db19d100460638ce301b6112c673801103532f1466f40db99ca0d145df801119be0f9c0638ce306d2336c0e48ce70ab203fc1b0828b19a606a406a91490102)) (q (ReplayFast.packedGroup 6 0x337a010c1e519ce09440678ccd0042009c0088ce308be03b40d6810b177e059c0f28ce70026333c0028cdf019e333405e81111eda1a5404583cd19c233742908f1484a30084013801101de03fc076845f19c508be3318fba83cb079466980cf199a06ec0028cdf017a16d466b8cd901fa08c4114822f177e334401d80790d0a3f9437591d0845f08c467483d3177d07960f28cd7000a337c0678ccd017a336412880f7045d09460dd807a845f08e45df41e581fa033c66681bb000a337c05e807ba17e262c1dd4013800a337c0678ccd00ca02f404381b300f6334c1288cd701fa004c67384550d361bac23f4013845e336c013802100f6001466f8013089e338439f85a28027004c675822f19b61984013825119ae07940108011019e05ac017801b04e60ba41ad82dd247909ce043807b19a6033c66681b304a2335c07e80bd1f1108be128822f19ad09460098ceb019e3334043800519be02f4010802700220a842d8825101da2a7c0868bbf19c6059c2248f6e84a3004c67580cf199a06cc043800519be019405e844508ce118434d8ce119c61bac1b28845076508be0f280fd00f6334c0678ccd1faa001466f80cf199a00840138011088a11240768ce302163a9c5df41e581fa004c675807b19a6033c66681b3000a337c05e8111005e004407582ad054e336c66a82eb062208bc15d817d08aa113c224851119ce3384671841f0c023ed425f8fac802701ec66980cf199a06cc0028cdf017a115c00981e519ae03f413982eb07be336a0f2c013019e333414d867d19a9004e0028cdf00f6334c0678ccd02220084013801104a2004c07780ff03ca03b467182eb08be116c66d8ce719c240fc6254013800a337c22b807b19a6033c66681b3010e019405e86990d363d94375801284e7001466f8457057509460028cdf08ae01ec66980cf199a06cc04380bd05d23e240f2c00519be033c66681110042009c00880ef01fe03b4671845f08b6339c6638ce080f705ac067800504a20794671816b04e60aa420380cf199a06cc0028cdf02220084013801108c233a4076807b021619ec34e8bbe83cb05ac13982a9080e033c66681b3010e001466f8065017a11240f24407800a033c2d8825084e709cc67442bb819e333404381b3022202f4338427382d6001466f80cf199a0084013801104a20aac1398445089203b4671810d0216335c5df8167056d09ce067800502d6094415585b1019e33340d98087000a337c05e8cd904623f7c5df42519fc2167c31a812c800b033c6668065017a0014139825119a616746758ce9080a333c04381b308321a6436c8703080e336c2da8cd70c1a0aec19e85e4880f033c666806504e609446698405199e06cc05e808719d2167467582210b360014174802f00360084013802d00221cb46f984068833094466982210042009c00880ef01fe03b422e8ce2880f0d6c32a86630bca11a436e80ed01de1a6a202c1290256093a128c0cf199a101c01780270042006c0678ccd000a0bac66d80bd04e60f7c174801104a2335c1a882dd0e2e338c07f87b319aa447491e4251880a165c05e8273019e333400282eb19b60f7c174802f00360084013802d00220942202c0fd04e6033c666800505d6336c675825d19d10f7e14f82a519ae33541b1c0fd0f650d1636a8cd284e7001417480cf199a00bc00d8021004e00b40088ce517be33ac2ce859719a60bac66d82ad04a337cc1a840c7819e33340108027002241d40868cdb1fea0bac6694005819e333405e8111000a1114234846308ba339c6708ce30376022c07f8670800b006c002825119c609cc0638bbe84e709cc66b84bf019e33340888ce509ce339c0dd81591e4a059c07e80cf199a02f46808cd3049e16740948ceb199e116486c427384a2338c010802700220d8c08681e10831094614980ff097e033c66680bd022206ec2258671010e1d9c6678cd30252093a002c4051e4a1a041398bbf000a334c1a28cd719ca0f7c1288cdc868b00441b1829d068a111a002c273177e101479286810d4a3d941e380bd089a001466b80bf06c500161e380bd000a01e2226c835000b001410e4405819e3334202840783760a4a202c0cf199a04440ac4363819e33340888363053a0a7c14d8cd319b6335483f87c686c7033c66680bd02220084013801101da1c5c54f80ef19c62efc0b381ad02a63e1c79280010d02036c03b431d8b6a334a13bc46908c6339c2898ce084a342dc674422f8d5a1b0c0f5812385d60872067c0bd022200bc0918125024e333c04380cf045e09dc67582a1055a0a9c1558cd719b6335466980fd0622019c1288cdf09de339c33f8ce1107a11447bb4251819e09dc67582ab19a60a9c66a81eb017a0864067827719d60aac66980670246333c1568cdb054e335418881eb0542335c07e822f01d6021c05e8111005e1b043618fa70d563e7c128817d089e16dc18e4277819e09dc66b829b053a335466983630d823e921b1c123199e033c13b8cd7053e336c14d8cd506220a7466981eb045e03ac05e8111005e3e9c355825102fa16dc2dc831d8a22107c670427784ee0a663978cde84ef09dc6698299177e018c0918ccf019e0aa466d80fd045e021c05e84570d321b641ae80fd057633a214cc123199e033c13b8cd30552336c1518cd50622336c1ae80fd0d9a) (q (ReplayFast.packedGroup 6 0x1c0ac8cde801b078466a809102ae338c009800719be01c4067800d19a60a240338bbf01fa018c008817d1f3e022c6708463020105f60f08cd50122055c671800719be01c4067801102fa040689680ed19b60a9c080417d8d86019c5df8063019e03f4009800d19a60a240038cdf08c6338404586930d5603ac0f08cd50022079466d81eb0caa0d6487482e9061e0c9c10e8ccf001e09dc0be41eb819e0034669828901fa019c5df80630026001c66f846319c2022c34d86dd02ae338c2358ceb0c1e3d6413180eb03c233542f18ce50b6e138c94d41e5819e0034669828901fa019c5df8063000e337c2318ce108d2339c8aa86d302ae338c2358ceb0c1e31da0f0c013019e0034669828906c506de01e83d71085055e009800719be01c4067800d19a60a2407e801108ba055c674801501da0a9c66a87b302ae001c66f807108ba0044674801501da0ab466d8159837206f43804157801a001c66f80cf19d6055c66d801319a60a2407e878d07c9055e0038cdf08ba004c0338bbf002204ae2418ce8802733940a68ccd000e337c03880cf00ce2efc0088bdf19d604ac673844b08a2338c67080131f1904ae003812a829b0a64003c14d0196001a0a6c067177e033c07e800d19a60a240a68ce8800f05640368157089e1154670800719cd055e067800d17b6334a003c15719c6117c0338bbf00223e3400383c7079a270c3b084a2800f033c0068cd30512019c5df80fd24fe33ac1538cd51f4a1b247bd86eb0cf60edc003883482b3055c67180cf001a334c1448067177e03f4666815919d633a40a68455004106a68f98d8a82b3033c0068cd3051203f422b807a804300846734157819e0034669828900ce2efc07e821a801b08840378011001a338c7c68ce102b2055c66f4159801a338c037801108ba05620abc00d19c601bc008815719ce117c0acc77b01d9055e0068ce300de33a40678067177e004400a80ed08c233ac1468fe701ff03fc66c400d80de0044674801501da33a400683c519bd00360338bbf07b6033c308800d19d611b42338ce719c20ed47cc86fd0d8d03fe1b081bb1999033e0678cd681f710cc25240cf99d2019c5df80cf00de01c407b8cd319be0f4c66c823319a2079c01d80790cf61b847bd8219019a0ee2067c0cf19d60054033801101fe334c2d280fb1ff603b466a8427053e02247d28cdb0d8633942738bdf19e2339a07fc01500ce2efc0088ff5078a337c1138cd101ee019c5df83d30076111480240fb852e00540338bbf002203ac22280ff029a337c38b846908c6338c6738ce10c160f6c19f80fb036e06f40f58ccf19b63354193914d03ce33420a6c3d30cd503fe0338426819f00540338bbf002202841508ce301da03fc222846b08ce11b466f8ce119ce0ed404586e91f323d9485e803b19a2089c6698cf11f4a09e466d406790361d8c674814d19d60054035806719c6042c00880cf08ba03b4668834519d2183414280fd03ce086479586c304ca1b5c66a8c77054a336a0a6cce9002a01ac0338ce3021600440a640c7818e0632067c06719c6042c674801500d600440678ceb029b118407682ab054e0ab46698cd519b63e9436186d70e6a2f02067ccdf00ce338c674860d0ec63c5c2d94067868a33a40338ccd019e0a641448449079e1f2c37e8f990d86419a033c28901fa33a40d6806719be11241e789a080cf06b4144806719d2184407e814d19ca055c34c86d918ee336c66c825d046e33ac1458cd082af112c5ea414d99ca022c670836f010e333c0448cd5018a06b414480fd19d20054035800509ce138c7c287670f1a33441748cdb051608ba095c4e719bd033e2ac8402818f0c3c1a140bf85d2055a05ec56f0b2502ee0b084e505e5028608681e080432efc0b380bf01960334010806f19a6028466d8c4905d2085a050c0bf019601bc01fd1dd19a500863bd801100420a848074021977e335c01f8cd300422efc0098167056e33a2010cbbf007e334c0098661017600840508ce1089e06a2010c0110cc2004c8958ccf00420c3c3dc835a8177053422280110aba12142ce8cdf089e338494384f4807f004c00887131d4e0ba43a48cda8043032c3928511007e1c52009c2ab055a334c7538cda800b00bc0028cdf0026333c094812b0042111422b8455089e33ac6738ce10a42107c2e0863a804302ec0f28ce704a20084669800519be033c66680bd035a01ea05dc02119a6001466f80cf199a02f413980bb054633ac3c68cdb053e0a9466b8cd50d463e9467186c90dd645643918ce11e2a337205dc0eb0042334c0f28ce7019e333408880bb01fe03f46718cd7018e0a6c0ac907f19a90a8e0108cd3019e333405e8111055a0a9c66d8cd503720bac80342738042334c0f28ce70026333c0678ccd017a04442908ce1011609cc1518ceb055a336c0dc8fec854709cc0098ccf03ca339c2908ce10a220084669800519be033c66680bd0f1a456c66d85b9054a3352139c0eb03ca339c0678ccd022202ec07f80fd19c6335c06382a1053605646758cd50d3e1bbc139402180420a8c66a8089017a0a7466b80fd019e333403282a919b606e47cf8f8b02223db438a89e104622efa139c013199e001466f85110a4231b467040218026333c095812900420fb46754021804209cc5df80050e9e337a139c0050f82) (ReplayFast.packedGroup 6 0x15d412f42998a9a48ea14bc09d04e10a4e2fd90b485170a0c196927c84f315bc88a80b2837313540dc427789ea046c90241ff84ae07fa0a3c05b09aa3cdc0a341c78a12194a021c4b321f6135c02d83ab06da0d9c27884f5038e010c8da427388f2186212ec3350cd1094e1a089b481a70cd406942518a9612ec87a422f932e161210ed0211121086e006863510d10866320833d05961974171852f22021ed492e4217a046173a0fac5ab0b522d2a0f6cb11163a0df45a741eb82ce2f5a0f2c135027225020f0cd891afa352c5f98ea71ae506e602d8e95075906de01680311d823cec1d641b3a44619220d7d0490ccd05f619b8341158d05e607e835d06221b32052c08b014905960908e8882b314f491d40478062096412f82a7008d055e2be800c82a70c9c28f414d88f2184a095c5eb0cc9040615f85f881ff38fc5b890e1234a34da077c5e9106103862f7906c81b70e8426e40c98196032431f8a4f134e2e0c8a980cf1645034e12283128197032c064902c8197032431e863f14b2454c31e80cb17262cb4067c5ad0c9503362bb91e2819718f431f89a714b1032631f863d019220945c58a59104e032c2f48b97019a15b48fb91a900ba088c10392692225033631e8b930c7a209c31f8a59104a088c93480cd0b5a2cb41e08501093240042d18ed3181e00ca066c63d0c7e29647fe89f50586402c8c08201065a4932065c63d173618fc52c82230c9618f42d485af17263c3c59640c98c96032c2f880c8819717ec31f85a90b5e032c5918a4f013e2e0a065c5a9019a16bc31f80cb0a8e199c1a781c514560f0428084f6819b413c40f40cb8c0618142d785a9002a03b406685410195033600a863f14560f042808f0d2371032e33383350c563ba42b18f0d164e2a1c5928ecf22c62732064c779170d031e2a98dbc817f04e409a897080f704e409a896880ef04d44cc40679ba6360c0b28c8280c3070c7a8403f89664a3a01ec39309bd008616580139df64332008c257234a4222007c2530b9d003620885ce801710ec2208009820e02ba003c6790e0a0cf41a0888e800b07040d3400385424212000c00519a616d40028cd3001a33340338bbf02ce0004066800701de335c08782870006335466f8ce90f8a33848588fe90f11001666c8001051e335414a8cdb052e33ac00380d307ce338c144800d199a019c5df8167019a0324077800519a200ec7eb86810d0a1ae437f8ce907b60024624911d19ce333c2ac86c71efa0cec4f84009800200346668067177e059c00380ef000a33447eb867b1f06032405f400580020a241198cd6800700041468ceb05121674669400180ce00346668bbf0002334c001867b1f063dec566871480070004669800d199a019c5df8167000e03bc03a800302f23402000cbc7001a33340338bbf02ce002c66b800f000e03bc06b80111fae19ec34186cb0db2000466a8735000a336a000c6830db219ec384800b19ae003c000800919be001c077859d19d633a430682b918ee098c66d920104ea19542db85de80170004003810d0016338a007c00105d2003c669800b001a33340038067177e338c086871319ad003e17480cb001a333400380ef00ce2efc3ae8cd102ce2de47eb400b8012337c22582928013003466680670892115c22a8ce3004233aa000c00d199a019c5df8167000100160f48bca800300040058cd300120014044808719aa333c0fa91510662446a005c00d199a019c5df816700020034666800701de019c5df81ad042e0ba40048089010e1e5a004c00d199a001c0d680ef00ce2efc0318c3c80030034666800701de019c5df8cdb0372059c01f8bd9000e03bc0338bbf00c600346668cdb037200047cf86c31f16002466982eb0246003c3e34009802600346668cdb0372019c5df8063000e03bc000870b0cf6002466e800b006a00ec66881ed000e034c0688067177e00140198d1906ce338466f8fe719d1002e009800d199a336c0dc8067177e018c00380ef000200140088bcd1ead00260338bbf007a0182000c01319b6003466680010016002466880610cf63dec091875d19a5018600380ef00ce2efc0028011179a01d2004c067177e00240068ccd000e03bc0b391ea802700346668cdb0372001c07780d300ce2efc00282e90026334c03080890116002466a8ce103ea01dc66e90ab19a2059c0a98f671fad01de030800900020ba40068ccd0372001c0778067177e01ec66b810d19c60f5c0b3916500ed01ee0308087199e0024174800d199a06e40338bbf000a00440b3835d02a63ea435281950db6031a030c2e9001a33340dc800701de019c5df80630e163e7c33d86b31f1601ec03081b719b901ee0068ccd0372001c0778067177e018c002801119c6043466b8fef06ba06bc66789570d4101860068ccd0372019c5df800701de034c068800519b20bc40308cd10076036c7f2406183da211a009c00d199a336c0dc800701de019c5df91dd00ce2efc070800d801a0c74003800d021a338c0338bbf19ca13ac2748cdf19ce11240d88013052a33640308cda801b0a6466b800d19a6100c14484550362004e00380ef00f5003600280110ed60582003c00719be0034009846901fe339a009c0cf19b60034009800719be01c40338bbf0022053466681b30376333c673808f1e3e04ac67540cf801a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0413f810701da0a147178e111c1637e407e804503d204cc0e68131014904ce034813b0266229c0e780a480f701ec09d88d281f70cb402f8331060e150c0c8814501c6195406e80f101f60d4c1ab829f05d20a141568567013202c40c68d5f1a9635f46d78da1010e06ac08b80fd08a619c207dc3070a8614fc06e80f10ace0cb402f83310322051404c808d016209ec140827f020e03ec076828502f20aac2e6818d1abe36246a58daf1ad636846bc806503d207620c6c1971b7638bc7088e3502c63fc20bcc179032e36ec70d8e0b210237fa0bccd5f1b1235ac6bc81791af903ee0a2806b00de205c0f040e381e2158406e80f100be0cc419685430a8206442b380e3059a03ec4758171031a42540a284471abd06361d9843705c503ee0e9813515da05c46af81450966135c0df8f170282046c93740e3865a150406e8a8103a6228a03cc3c700f10376078805f06620cb410583070a5a093c19a80dd1e96193449d40dd81e20c1c198832d00be082c29680fb22d603748c2864d0319037607883070a860cc4196805f04161954127856706ae0aa4156829f01c603741a982e921d205144e384b309ae06fc9148f170766050431d82830236303c2c583dd0c9a187c922895b132216ac4cc40fb81e20c1c2a18331065a017c1058655049e159c1ab82ad053e0d4c87480fb04c212cc26b81bf230a0dd478a83b302821734141921d128e08042c591471289093e196805f06620c1c2a180f1041603ec2b3824f0966135c0df91851e2e04bc54a8141004e046c08f8fbf12620a7464a81671bb90a761ae833d18e62474807829d0611093e875824e860f03c42b04261928625040f28fc2849f44c40c6420b849e082c8b4893c849f45a44c0420b859a15842a0820b12ea2c048c24219896613ca105cdfd1f8503ee42680fb22d2217a07dc64d109e2174929916a81e3017c198850309f603ec07890eb031b25fc0738fc312e503c607d80f10a0613ec02f8331065a074c0c6813b088a0eec0b888d2831b06347df8894831b439c10540fb81e213ec281805f065a03ec0c6813b21ce074c105cfc311d106360c68335211e074c46f418d83a6234c44a817122e104de242856281f7140c198850109f6017c19680fb12ea24d44b9894f0a823efc42991b7017e16bc32540fb81f62154226893681f73f0c07390e71bfa04e42a088510c9616bc93840f189f6140c02f8331065a03c44a0894b13de213a078c4fb01e23b944538a73026a3efa078c4fb0a062bac56f80e71f85017e198832d04c60864078846b00be03ec498884f059a079417140fb88d60fb407d90eb08d903ee57081371169017e078832d08d635040b5833107da017c07d81350de20eec22240fb81f6111409c83bb12e9017e7e7805e81f7217c1dd884c80bf0cc410c832d01e211ac1f280e70a0220246a090a90a720fb425d8483083a13e412782231d9e017c1848311246207040c6801b0d2e08f410080fb03a63ec445040fb92e626448d9895a81cf126409a929c80bf03c425d8331065a350485485390a020b5c84e84f906de118c235814518fa10bc91480e701aa0f9c105924d2566129407d805f221608e4130424fa152093c21781c104460c1a20ec14506a60c3450b8d81083a126646e813b10b91076854841c87cb0f94078446b89f60f92223c1350de103c6078846b04320cc4875847f097614942968219065a0cc4131844706721974315849913124624479449983ae403223fcaf31d3e252a236c4991e3911ae23f8331065a08641f6846b065a0cc40b5821904c611b2272c3390cba18ac92e446d888e0b342364447888e2aa224cc6f31f7d120e4ce8ab51ce62e0223fc331065a0fb4875871a86230c44917446d88da252c1dd893a88db0b8c09a88b307762282235c99d175a075c58340f186620cb41f6871a80ef01dc48140a381e2028a22bc6370b41111e78e81d712750866198832d07da0cc4196891b0c9e44c42238457059a20a417181391bfa372442782190616212a22bcfbf08ae250422dc96b03ba214a22bc1350896229a223c455112a111c5394455888a347209bc1351a2a04da226c2cd20a1112e0eb88d4889338046fd8db30e26306a21cc37f1b250fb625d854b0e3e0fb421c90a9227213e2223c1dd03a624e2222c445126a04e44264445827604d444a44398976152c38f90a909e5093e1278304884f199c0e081ae883b36040b18dcc84c30984141441991e222c40eb885a880f2eac6968998880724fc0ee895287db12ec2a5871f0cce18ec0e0842e87cf14e42b14345a11a0d121f2c5390ac10f7e2f592b487770ce48b8437395f62e8c0ee88fa86d3154489e429586e60da2091c295024509261e7824886db0db47a740e5836a03920aac10d02a9032e2ab80ca8007043400143b98cc248521dbc57525110ec622d83b0876b021467d41bf89664a120c9c1bf03250ece0838438872711b490c436da376472a1b1c54f0bb50b5e16b898c86c30f7482c435b80b23d221a2c141028a016c253425f84be168207dc45b01f50d0e2908f22867f04fc09e837686770e5421d432786ce3dfa18ed1b725523d3a188c31f1f950bce1a98ea485e30e7c0f9858d0c6a15cc26e8ea91d850bae20e91f6857705c428b42b988da181a15bc56d21f10a8e5cd817113350556230815484bf) (ReplayFast.packedGroup 6 0x5ce0b98b0b161212bc8be88b682e70f940b98b15092a133409c88ba82e70f941d98405083a0d9458e8ab906ca1fd43fc83ff1ec643042e985d704963d1c331817302ea14b428a84b1205a2c5c38681cd070a0ad43378150883b0f941d98b1b173e11f21f2c3b3080a0f9458c4405951a2a2c5428a87151e0ffc1c083fd21c5097612e831487fb3d8c305842a87cb2ce459284af0a363c4c0b8852d12aa06a4123833113a10dc6296928c83d30dc40f4908a878f416c856851487670a4c78c8bd086cb0e0423e43579dc23b5c2898e26839f005c2b784110b9e095c1ab81cf074642221abc4110ade173c1918868814f029c21f42c7a172041416343118be24ad2183cb1f23de2cf2180c01720450bbe9578b1e855317ec418429d8a76198a143c57b24c506a63338663066a174c189862f0b7901be1c684d680db144420b401780de01b440491d7188a1fdc00b87a721fa2ff2038cfc105dd01b603781a900da141428082870ea101be03681a9002e01c403785a50ba60a748dd8d8b1cd214b464c880f05521d5a14ec01700da413c14e880105521d1a14ec29d00da38ac3a682a98a020a1a14ec01721d6203c6c58e690a824722145c3f921390a1e0ee87fe850b0cdc9258f0080db0a143f3806d23761fba142c7d520421fa4325807100de16a482587e280db01c403682870ffe0a14143828b0faa14143f491f919310a2e32a91c1227d0a1e3ea8501035301c403681a8850b14b429787df097613e2141cb350b562eaa124c249198220b477342819672458c4e8427f8b92173c153927284931bb41248cb084f72b046f94261a416134c1ad424f869e4a2a10cd1ed0cca187430f86630696403a105c5690b1d063655885ab152102de05b8bb11d5e2ee2035c3e100a20d9c115806b1e2e020402580d101b2166c10f818d0432139c1054219a1f60852105c367006612fc2cd859d0432082c2e58df30046300a10cc4050a4908568fb83ac84170d9c10591f70755082e20f843e83d702140458d0283d31474232837083cb141c26f41e39e0e13720f0d0692225076631d81cf8986130401941cd88f2185c2e986630a5a46620d6cac312b2075c59941ab860231ea074c1c1064a10ba06ac0d501d212a20ccc4230b75064601290de831b01ac02692a482f3080c7d840bf817e04ec42d415181120a1c7cf4133892604c6312843f020a00e621f80390875044623386b081bb12e40a040d3a51e18d487c405fa3ae21da024c2c3041a433430f8331041a37043128ad30091008e011807b00be034c06e826302223c7457582cd02e204c456f8315066a45cc296920d0cce2c1a098c07b01a6098c0888f1d01ba017c575817100462bcc0988b0704c63c74863824522ba43b42e985b91c922bfa098c07b01a6098c0888f1d01ba017c5758171059a008c57987e90fda0c5419a8f4f0cce1994762928b160614b42a885d30bf603b428c8aff07f20ffc568906f01561104562839f08f62bec2d5861282230444011807b01a603741968fbf03ae2aa2088c0dd026a01ec069802303ae23ca069c0dd01a6008c0888131025e04ec09a9197114d04c6098891b1f862b5a098cfc303aa246c453411182223efc06e8023025e04ec09a919711aa075c06e411181ba008c198832d0222075c48d84551531044653b81d5111d034e81080dd0046017c767891b01a603c433a843901f722ec0ee8b2281e3234c0ee8b6281a72aec069843915a90376011805f06620374071c94312ee077442a40dd8662008c03d80e301ba40348108331004601ec07180dd12360774767833110a22164882885281c7262442b891b22fe25aa06ec94b109e45fc48d894081a73b3c572407b80f63f3a058c401152502660ce81971a0d01ee04c8fcd1f6201ea04cc099066237ac04c83310162034c45681351289034e1988099025e473c067893f026a2292058c331013202960f288a6813304bc0118099239e029409d8135089502960118331025e02648e7845b0272029402f833110a9029609c83311d9e473442c40a38bf619940698e48813302640ee8331014602947678858814b0cc406788508147075c04cc07b0046017c198809911c2215c0b883bb0e8a23d204cc023066237243ff8f09025e04d4492896b0ee212cc26e809913060e9473e922922f102661988023026a033c4a9407b80460cc4196807b127204d444c407b865a0cc403d81dd03ae213203dc931026a223a034c467082d01960b88fb880930ecc145404582ba04b201bc92f02762932011c55700be0cc4196826301e2038c01181bf230a42540a0812f0222046c08e80451b7601942b382191e2a3c5c1d9852d1c5e30ac682808b02ce03dc01b8715035a1a7c7c586890d6e028c0f184e5112e0ff4167866c808b0cc402f80f101ba008c8c28a95230a06fc0a0811f023604440139095096615842b385431e2a3c5c1d98045241642642b68327090a0a140438199035633d46988d3b17ae07ac22980f71ed901168c281bf0282046c0a8402381ba03c402f8331065a098c0a283070a8614fc0c880fb00da13bc0228d5f1b32021c0348567013202c413d828104fe0ecc0d58da11af235ac6be8d91089e0d9414381e9009203f40118214808b0cb41988191088a01ec0b88e2d00d20cb4198844500f605c439d8191028a159c04c80b104f6)) (q (ReplayFast.packedGroup 6 0x7744e741e9957e077459741ad83d20a1a09bc2ef050604dc15d8651127e0c2c452918b143504de177864d069604dc141834b035a121209bc267050604dc4aa42ef814613fc15dc2830696125417781ad835a0aea24ac34b090b0a0c24240db825a036c01944858c960aea0d6c5a903590af615e82c101d9120e06b82ab010208f2236d2551ea210762a38666870b0e1443d42838506246c051438583ba28b2183caf50755097612e8abe85070d2c1c2830705061072235c33f08a90a0e235828303ba2312235c5a91186077459943858696028c25983070662192c8ea89d4860f0c1c55f423f8bf63c4211dc1af000a199a084c23f021208ea126c23f049a08ea084c10901010d2e8e280a284c304ec486413792b638ac4ac40a3814604da05bc1050169028e05b80a323ae07b650d90fd114902de0518ac503da3b9449f40a3869602dc05182610a960f7c25d92ac84c3028c197826103ae0e12130cb231bbe3f0a00bc01704c1078e00b81e283b3005c0ec4219802e08620f0c01703c109ee00b827a86b7005c1ad433f802e0cfa178c01705e1119e00b8de4842f005c10b4011802e00420dbc017036d059600b816486ef005c1bb4465802e4782070c01701c1116e00b88468143005c0504455802e4882229c01721c1114600b8df2889f005c941444b802e17da07fc01701fd111e00b8d18888b005c90d4439802e121221bc01724510b7600b82dc885f005c79d4405802e3fea1fec0171e3d0fb600b8f2081db005c0764033802e00ca1e3c0171e0d0ece1978954869747ec05bc0b7026f2ae40f688b903a6253a05bc0b706962af40f6893f03aa229205bc1ed026e028c1c281d30276461c43d82d5068e3ba4326830b016d0e168a78850869744c409b428b8af641a2140c381116d04de1458137158638ac562413783da04dc14081ed06963b944ac434b9c560a2e55f81ed12aa04dc133c1d7165d04de05185411dd204dc55f8ac5083a451450d4137802e099c051908f06960d242a0902d0516202c09b428b802e174c0518ee905160e144038136870b16a482d9145065a267a145c017100604da133c1ed014615047748267157e2b1420e828a84cf099c188c95b03a62312133c2671c560f1a133c95504a3074c45f41ed865e028a0b8d14113a9028e051831102e107361fe925082e712ec8478159205d05c60b88b1903da2ae41c28b1702e6075c4a7417182e20fb4051417184ce07340b880a304a20ecc1988179136d0ece051838506620ecc19a90ca876745044e781dd10cd094619889d10a96094459c824703510e168f881ec862b091c2de41cd839a2c74133d14f11850736051854b03da47c4133817103da0ecc8f88667066a0c5455b87d3157a0e040e69199098e133438680fd036218c4262845113ba0c4a18ac0a302e20ecc333833522820e1433383350702131c25686311f5e0c521d9c1ed157e47c4183cb2f04bb077445f41ed82e2028c1d981ed04ba152c33186670ba60cd482e9171048a05ac10d8527060e2d0a1fec16b0e3d0976051854b02e20ff405181ed0766192431584bb04a21c7c2918b4102d60fe47b185d304b90ff671583b2860f0fe47b1428b8c8e189c31f9193144d07b61d981ed163a38ac58f41ed87660a2c1838b4703da06ca183c0a31c562c4c1838b350e1a0fe468f428b85162d1c1e3c7790c910a2e1d98e2b014614ec5898307251a2d0c8d7828b07f90ece1d98b1882e32a148a78890814705c48eb830301450dc60eb8a2c8607005c73f850b1e9d092e8eb8a2e82e3028c0b8824a85df2afc59781d712a905c60118171164a2cac50189cc82e3028c0b8802305de47340bc89d485df200c1b642bb958a0a064ad81d7166905d62c084c682e32a2c5488171140626c20b8c3311dca24ca05bc4e90605028e05180b7162a2a1458c8ab902e2253c0b9c3311396080c887817282e305c408c8173a3ae28a205bc0a302e602dc327817505020c2c51590fd11750a0623e85811f6105d65928fc3027222fa0b9c0b702e60a045928b2915762734101905b1ffa174c0ba8b2685030a0459d822f13a50a062578281057626dc117c203045d0aee40284af22fa219a140cabf13a20f1c82d82cd07f2174c33283350502499c82e4173866205cc739895082e712bc0b98171095e0aec2968667066a45c20b9c33122fa214205bca87095e132409c8890814705cc05b8b1d15722a1458c8b1f0b52028c58d91af06ea008c4e582471e063d4c86041759dfe161412285690b95028e16680a2816f02dc2178b24816f0dc40ba83b3080a02dc20e91cd168e0bbc4ea82b104063532177c4af1f62160417784ca880b05d41d9864b168610148c042ef86620bba1d9cb3d13de22fa1b8c3b3151505d61b88175085f2ca47158b2a884728cc2d48a34883b2b0c2d48ac4880b10147e143e584060f92202c20305de0f9619889d487672a3c7158a9086e305d4592436584460eda0bac29307f212bc1b8851482e705d40b991b723ae19342f8831d254d07a6152923f03d23f62143d087050e487a0bac17302ea2c2458584af161a2a0c7a7833507662c3c2b583650c56458c1c2c02313910d96166863282eb05d45928b15165612540d9417582e605d41b2824b8ff60db20bac173163212bc0ba8b391dfa3c4a0bac5eb100648ac30e801714f5) (ReplayFast.packedGroup 6 0x10c87586491e1218a45328a3f12f2293217fc01506da139473580ff065e010c78490eb143214d47d841d18be20c746a240ff89ca074400a80ff23ee08048d4838b073a010c17f910f0ada3ec448e84bf04f50bfe27281d123ee39ac8578f090402139402182ff20160abc6e189a3052e28e217fc0431b8614ca0e8cf0903a2010c4938a0312110746784801506da0bfc27280430a2a28840eb81d114b514560218a0321d626ba17fc51500860bfc491896d1fee2442299ca1d03ae290a17fc51500860bfc52282cb237a0b8a17fc515008614cc16582ff221d14ce4d1820305ce04d443f45159dca14540218537221e010c28a8ee50a6614de4908927125243bc4844535935e080c532451589ca41bc00a836d0a2a3c2402190eb149914ce16582ff85fe0b8a28acf091e0a010c28a89a9121216046c945158086145410189268a2b00541b680431b26160428a452f93de212a055c39f015503a629d80e88a4b1de490140e981d2199a28ec1d71255146e90186488a33127c076854321ad05b60b68cb719360f5465545179e1214568758a6488db3c24524418188da060429d81ae8a170dd43ec45099e122932272c17b09c9141e8d48375036513c600a836c89cb139405185af0b5a010c2788f0914c105ce69a817289e3139405185ad0086005495585f1236e47ec296855308ce1884237855b1e12296a272c04321d625bc02185ad1e1228da26cc3770b410efe1df80ec8997107431244c98b164872262c34d23cd05f61c8817c81573bbc2ca813d0155010e021856d044649a490e801523ee130e5b8820f00651306090924089733754184417d8ada0e940be44ad8a0240ca055c1f3002a163431a80aa894b15bc90e43e18392155214dc25b05363672115c3e10456412a24cd041004911ae1d2845288b700cc229844d871e1632217c595071e10ba20ec497090e03b21fac4b308a90f161a7841c877f119c16043bd88ce03b424b8624853312ec14c439389b20fa426e4365a47e173217fd1bd040610a215cc4b50c7505f61e3845482eb122c24e80ec82bf0d34076410f8c6a0cfc26c40c780fa2fea050cff3020a102203ed21709b1010e050801506da010c03e90eb018d010e03e810f057243ac11185a5078a115c050801502ea057c2a1868d09ce119c7f9804302f9057e050817502fa13ec0af42b98142043c03e822324d243ac15c42c1893e189215cc5f3002a05d4160854308ce3fcc0be81bf09f60ae2160c17d037e13ec2af82b9875642520bec9ef02f9057e11185a5078a168431a9269002a13cc0af815d08ce0ddc03f84db027e0d6c4ed823c821f43ac03e82b903ba05d2055c35b09b901fe02e8e8280fb028411183c122a60b0480087410be217d403e82ff002a03b403f80a1093a119c1f983f709fa08f422d9017137202ac08742ff8a8615341c9407da2a617d494a863504460b041e080151bda36f422780ed08ce01f424e823d00ba0fca160c5f3077e169215ccba50b5a2cda0becb210b5a2dda0bac8fd0b5a231a09bc3f921bd031e56385ad15f902fe25a81368143190c05085ad017e0bfc0be40bf8c8602842d6817d02ea02842d480c709fa02fc5b5897103aa236a05fc5a9017e439a0bac0a10b5216b40ba8b33158602842d685a903ba230a063d2950c6a088c1e0874122a6005415c8c0f094a1814063846501da01f476983f5021a0b020bac0a10b5209740ba88db16d6077456e41758142192431481751e0902861b280a111f2263c0e98af88143088c1b280a1077a2dcc47c81391f8611345c790dd15550d961b285af0c8605f21ded269002a12cc8c281bf08d50d9605082ff8a020ae41e08501211e150473684f705fe168a15cc3c1002a088c1de929522a640042ba8c0f1cda00cc15c807d05420fd4160c05d0479028625680a1093209745b489ef11d9089611285a28143028457c81dd11f1097600a84b8826f279482640a1898216bc25680150446097409b8365094a028453c88ad15ee4a541e091530c6a18dc30280c701da0b0418483b909f10b0603f92950af218dc31a83c1059a0ef4111801502ba0ddc261823d058204344e083f322f605ac0c144c38402116c1ad913b09ba2b62050c5af026e1294111801501420cd41a7834d01da01fc7828201047a0abc1af40a18b5e04dc2528223002a4a541e091530c6a18dc30280c7061203b40ae807f06ee12c411e80a11da613a433344b184023c1212ec4c10b5e09742588a79115a11347df848515b112e625c92948963077425844c1865e12b225cc33f239d12c687588fc895b12b44c1816f11d912b625884ad128912c60eb816f115912be4a28983095b077442c44a5877e180c742417da1d605f224ccb2f0b5e2e8224ac2230aea468a242c12f239d118e1db8c031155108e25e8464850f3c2414344038aea46d21f2c3751b350c461778ac506220bbc51a8b3d07ca443a200c4fb21290d2e7fb89d685df3c2405190eb146d0a1e0518a37050e28ba15dc247225d0a1e211835483eb0d54549417d81462cfc0fa8b48816302c450d80b102fa29c2141c5fd12fa118c85a40b181620cdc2008a36835b17ac0d6812a84cf0dd409784da8147028c399836d026d07a60e98ac48147028c1a581e903aa2af20f4c1d301470d2c20180a303d20cc4259826723aa26da133c33123aa))) (q (q (ReplayFast.packedGroup 6 0x114e2d6857f05de16a422982ed1446074c444445382de176c49542ed82de16b42bf82ec869317ac09592ab063a0d2428343458bd62d3201bc4b1006d086627d8344806f05bc22a85e50046114c01b8603090613dc32a80370c06075c4158a5b228a08645d085af094e06da27bc0370c06249c8a28603006e1dd410c898f0b5e15d42fd8fa312a9120e27b90eb090513de8758992843317ac0d6c2190359115627b8454868b14e41a244f7a04a4612253d2991749115601b8603237a3f3a229c603006e251445681350c0600dc7148043230e28821dbc023066507962ba8454806f17940b78603076e00dc0f285a90b5a06dc2ba90eb252e2d820f2c037228a2484714813510f900de01b83b703ca3c2422985a909ed114e2d48f09144507968a283b70c0614741be81b706aa05bc714929903c90ede301864b0b5a05bc176c5db05dd07964978135111900de22980370c060bb40f28f090b52471453641e58c0616b40db85a91e12288c49583bb142a0cb44d5820305ce0b84097862f226e0792176c5a90a4a05bc87586510a2a2dfc16584a7076e0cd410982ec8ca319446f085f914d919462fc899a806f14741ba840102de191c31f85f9006d114e32585ad02de180c22982ee813b02741ff8d32896f17c430f448394ca0b2c8c488fc8533233446b837b117d0a0614c8280839f4adc0e7406f896e01ba06dc2ff01b50a86150848284bb09740e84345868a4432253c5fb0cc90b5e95c881282fb1db425a84a705ae05f2319c4c5049e03b2257c635095e1372316c5eb245900de1aa80371c5118a60e180ec8c43079c3454611a19a01ea229c5e91f2503ae91690f704b203ac358416da13205b41f980a283b3114c0ec455d8bf648b21a6c55d08720d34333460191d20ffc46845ff95a22bfc1ff8aea87db18042ff80ec82970fb40a5460f821a128a305d08900f512ae2d584aa8a0f17ac8bb841d0a0d07c60f8823c8c0f034404045b38e3a2eda23fc5b308fd17ce23d847712bd17262e785c90c02452a2d9c5f30b6515ee27481ae8abf46fc5f1454f9e223d7c33244f38b9617342bd841682cb00cc0b2811b09e503662a7855e815f2d5c0298009015e10ec06c8e748c0743340b7428f85220a3c731441584461b42180c02b01260344398803909220eb2023c301008e00ca10bc033082a085a2fbc1dd0bed1796021864a87bf04642f28f00835b17ac1ef81ac8bfb17ac0d6c1ad0cc517e62fd902c8bef074c48945f383ba074c4c445e79ed2196a2f2c24502d6086a2edc5e90bb516d62da847f03ba26222f0c4d700fa40ea2efcb4316260ffc59545db8aea3e8a2e1c97315be074c46e45939322074c57d456191fe240c2ea890683d307a44ad45378b2615845fb443fa4b6187a160c0510dca10fa11ad149046a0b02140c8b9050222fa0f8c0511e2e07c4040440f83a623ea120cb7b0a6e2a72023c047081d000e0018240875f0ebc9088339067a28322dcc79d048e1f3a2b8cb590ae116d60ea81d315e5146e2d4851a8aa7154c2d785ad11f116ce42e88f303ae22ca2a4ce790aea17a471e440f881e173a209c4130a9116c664481671bb106ae0d58dcc8b3704341b045978a2632ea2c9c16902ce353a2c2ccff1aae0002211cdef084600ca2bbc02f075915c65a38b1308f22cd22b0c1631825157e46188b708f222f22a7c54f11e211dc4654553920616ac47d454f88ea11ec4674547854e0962124ccc502ce37c20b6c16d049114f61cf84a08a6f091c4f3453588ea2d7a255c37f098e18b42c1420988ce18920f1c45307e9052e0a580f5073e39f45ab805503c6082405780d9020e107c255452fa2460ddc22a43bb8776065c7df451da1ca191a284c07b06a9141e233862287db0e7c88340a181420fb2272c1d5137d134e0e9846c89833c8c01240a59bd60292257c13f027a114a256ca73048e26ea0bac1750c49126e100824c88db25240ee8986850f12bc7658db115dd06de3218286805300a40db444d89a613021f8c0a3167d0f0e2b8844c83d7021c0f542ff896e476a12fcc0304bd00460488010836f00740db42f181ea0bc2074c63901d21e2a14cc37f06fa2322115c02f07860bfa0d9c2b11f8905be325807b82de1394236807b045505be0b7846d07e2010c784829909ca39ac24d8507233214b41e081b3095a294c443917f148d141e51c89ef10f912b6272846d207a174c1e0804305323c241f8849b02de466429681b30086192431385bb07fe141c520449b910627bc521446d808613941f885a91e1222144f781d1148908ae00a822a87e30a6403d804308da27bc1f8422b9e1e40f411585090936425a1f8c07b00863c24444429985321392115c4ad07e208ac8fb416f808613940e88f09008605bc297892282df14741ba804302de364c43f451d8a3a12c43ec451d8a3a14d2284c2ab0a1114d6021807b1e1214d4524451d8b52010c280cf090a6d13de28e8a5c8937126c1e0908f0a8240b4280902909ed14de5228ee5124d14d6772892a8a67005480083c68a2b010c52485a914891426230860689b713f426d444f8782113a18ec5530cc503fe0c4852880f701ec27280ff0533010c0e8c3c109fa12cc13b91ce83670a6425d9207012903fe07f84e500860cbc0e881b285ff12f490241b380860bfc8d4837521d606cc28442ff85fe) (ReplayFast.packedGroup 6 0x427201ccf172292165200fce5b009e007c8208eed0ac5006689880188057443c43f4019812e00e400c91fb016500660158019003e013c07080a08033013c00f8df50056015400c809d21ae05140738bee813b007c0278019007200ac237809d1bea029c0b4816703d20f4c86b81451b4236542758d46814f231447f88d111d20f64884409d814e013c00f8df5013a015465d80b7093e00ac02480b51a6600940b48da30cba3bd205bc02b007202cc05b830d02ce1d541df409d814e01540158039003e03fc04e832f066202cc21f830d18ca13141df409d80aa006407f801f009e00ac05080bf026202745fb4131825e065c29b8e65185d03fe00f804f005602840538167016e038605f81d30bfd02fe4ca897f07fe259a05bc02b0072006400f832f066202cc21f830d0cce0efc17b84c51b8d029e02a804f003e37d401580390032322475980a10b6205a475e8d85028e027408d85950166471489a40a18c0223fa04ed0d70289025e00c85628127349c2c740558072006411a85951e2e158a01cc5650033006480591f70ada089c8d140198a8614fc01c86250c3e127c00c85f501d900ae00f816e8033013c898854101660064013802b23521a3c1d44039803e013c89885410166012429f85430836119c05b8038809f124c02787bf1c2e3bac8c1801f0141013e898804f232a02ca027d1f71dd6124c00f804f07ce1022027c49304fa189201cc16f002a1e743bf8841102a0274411401f8ade007c24992b71dd600e4161858d070e1874162838f2192197c1ef83fd04f2070c09883330b8a11b201ccff3003d0096468926b10b9007e51d9191003a4adc00f8d410312104c233401fa492123418d401d9d624642004c32f003a0cb400484110126073c29a8055003e279404b4009804a002419680390816013c0fd4009865a00e400e801f026202fc004409780122cc421d4025803a0cb401c801f004a0644098800989222cc40048440807300e48ce8ef108b500e6196801d040e34bc25d83c3003a083c63e82dd08b6062c294832b0816072423384af07790076196801d039e163c2ca83870c6a18dc2b98d2f18fa07640c58ef10a520cac20587870392082200ec01d0072024e20880970436055c2e68217031217bc070841d014d00e61968093065e00e4080836302621074027c0190eda0c0201cc093065a0cbc099804f01fe0b1415f8039083a062472f40ff865a007419780930266013c821861f0c4a084407f841d055608f435f81f1088103fe0c48edf01fd084624b83fd055a149c0c4841c83fb080c5314093804a102c04981fb8a9a0ef42338916803b0cb41088411081a009469781fd04ea102c12a8625234607f40fd801d0a9a101408291b5042a110a12ac32d042210440128d2f04aa02442a6841c84230c8c72f40318086191a00fc031003e0842137c26f0046278a137cad704de290c18c8a99066e0d7c137831905622dac1818b6f04de290c19e86410bce359218cc8d5065e074c4b5426fa3ae17945b6426d8562091c2db807b0c2a09b432386190bae1764313862b0b7e09bc18c804123d1135e6df81671869107e288841e822304440754121828a050409084d68cbb13ec0a2465b91aa075c42946578cc641e4332443f9e2210fa329c5f1134d19467e6910e8c0f083430144d19cd602ca20cc3b70a961342130c261117204d44a74397872e106205ecf2d017a370a28ec56f0a3911ae2c7856908d5085e0c582168be7375c2de425984b239e22f6c92d0276292a2dcc6350c6e04b22bdc4d52481133e26783ac8aef43dc78c86bc8ae315dc2b88b4700863c2451945778ae2192c5a345718c9e0c2c4618a3321fa461c8d08b1c85d7139c175453984024332269c0190c0d12065a58ac506722a42129c253135911b616e832a872f11b40ea84d315e1071627481c50ccd0a6e3258043036d01560f78491053614d41cb805508850a6e24891150ade0a6a18dc5ed0c39096619781ef04b2453418d84808a6b07bc10841ad8bd645dc0d6452589660e441d2827a8a3b3c9c1364277878209da0e2c1c50af5146e4098eec8a2b006c2bb450781ae41f227bd29f10e513162dc8840895f0ab430f44a7873212bc2c6448392a617cc4c3404585b2011201fc4fb007d0efe1e28545098a0efa05ec375040202f2235c2cd048e458c85085bc88b72dc41c3845a88ab04ac31683471e79114e23584ae83c316342c7805d03c10f7e070861c86e3279c09d8918869b080c89d434b923204d44394305938e0bfa0fcc2d9023607e2176c20313ad002602a8008854715c45d58535168d07e61118304808b12fc02240dd878a0d3201ec1f901ba00f20dbc57f0c9616b4177816f0bb605bc2bf864b0aea16b40db92970a35046675f8f50806f02040858f4c801b05bc32580370b5a15fc0db92990c9600dc0068453065a16a48758a06806f192c2d6816f006e15fc08c834501450466006816f006e17a407789630bb605bc2ba864b0b5a1684109811905462d441a542a386e2247a08cca1b00cb3fdc4db400d8c9616b42bf82ef02de4a6417684530c9616a40b7803708aa15d4006806507be43ac151811887bf16a48758ab280cb0f7c0e9889e801b29f4582806506822ba4006824520b90bb6176864a88a7114c32544558c9616b42bf82ef0b5205bc2ed90eb1335)) (q (ReplayFast.packedGroup 6 0x2be44780af017e075c198884c812f034c018850509fe01242558894803b02bc05f80210ada0484449801d113e36d4447817310c500760908893015e02fc02f88a3003a025c44e41218ada38142c6889523ee0dd410084c70c620b82069c64d006101661cf814b01a6016409040afa26200c202fc05f017e47c4018405f80be21340eb888e80bf00c402f889d028602ba0b9c2b104e502be44f80af009211ec011886300423c0c44740afa04200c202fc02100be226c1988ffd10c5017e018902100920084395879106da174c44f847b0c250086010891b00610086018805f0042194444d40218042227444a803123ae21dc1658829109a08741bf914704060cc443140218042227c09980308043008444d85ab009215d40579299114502be4478729252a04dc43b40218062475c010887680632284018889b015e192a086d2ab0c6502be03d85ad0b5201242ed889e80632284301820101d20b8443b862b0061025e2108557111e025c2e9861f0c3a043435e83612351025e0b988a11d0e017a005c5d324b10026004830502960e7c04b80af0f32002a090c12109bd01260c088c10312051c2b781850ae243346da8207031621ec22a8048831306640c88189118906660c888c50afe028c46381850ae2080c433832d029e475c00385d3194e21ea0c8c1910afe06620c8c6430afe010c1884185830a23140c881470b5206660518355118d06460c288c5032208043258043221e21ea0c8c185118a18440c2864b118906160c2818b8316051c7fb802310cd062e0c08021118106063998191118e06041b6857083030644463818b030206642e98790833306048eb887b1ee2062c0cc88670416062c18a889103420cbc2ca82b710a20dd46c988b88343060445291310c12036483241999d9e062a0c8c8a5031615fc32a8049032246ac2b841918322062c2bf86550092229474385d30c3e065e11991f68323193c0c0418b8146231c0c088a5031615c48d581848317028c46388a5031606048eb814f122a21ea0c5c1470302219c1018189a21e06168eb887a830316dc0b788c482e716dc28441379aca0ad409b41338bd204ca04bc097093105c61b584ce82db15e411241678a8e097a0acd22d048a3bfa074c63f221e080407440498162051c02491d702b2059c0b8837502da0e7c0b9804306aa38a44ae813b164105ce4ad8d93163d05c6197804882db0cbc1ba816d0c06081c28486030b160b5440881e082db0cb416a89d512b62c4c7ba85df1b262c7c25a917882cf46a40a341598092129495b856f05aa41a4261858e8093475c0244157a5264332024c04915220b340ab8b1f1dc60b8a0abc04915220b345808049101604c673e856d23ee487426140498262012403d8571004607d4284880d158e275c1368b44826304c402181f502a33f347d84131809215c45628481241205c2024d1d70166012419940e98c221912058c14701d215c4058891f003228b40eb8a1a81630cbc505813114620cc4058899e82634334904825881d3051c074813102a2055c198832f133e28c450580b1859a02c48b141578f564334107820703e613fc2224151828e03a4514815105c604e443d4151859a0cbc50540e9946e1ea43d2891f02ae289c1688159219a28c42ea80e9145204ec4148d930be60b3c317862b06ea0e0c1bc81990b76445c32c8dc10cde185c1fd81bd133e0acc0a840e9946e04c40ac90cd146217540ab8a270c12059c51580e90c5646b2074d0cd146228dc32c852d01d2437c2b48edd0b221af41d282a11c6d059e4fc927b1459056648f820105ce04d443d4131826228d43088207041e01ec100856f0f560b841648422826328dc0ac891f143604c41dd832d141505661988131933e286c1588a3720b60d7c2ea80b1026228c42bc821f040e0b6c0ff41318f56267c82d85d30baa04c45184157923e376c7028a28828f051c54583b304a22afa0a3c14704960fc445f83410c820b34038414787e22cf431e8031062104de1658e870f5a443c79c845903621e8201cc10b007104ce7d086d0826315d4049922d0b4203342288c0281ff129c05940eb871646a2074c6590a5a04dc2dd40e184060ac47d540dda5720a2a05fc0bf1552037407440bfa04202fa06ec0dd008638a4070826f13de2262070c485017f02fc070826f2276226205fc20123ee02fa070c91b15520384074cf091421038648d85e5155102fe5448aa7017e033c55440bf954e475c05f40dda3ae2aa205fca111fee26cc19883b6816f2ef419c8b02816b106414e86050a764a343338d53240e1efc19780b50c72148c3c58159030210e417e8edd1bc502d605a8d53065e1efc8b4853b213a02dc06e8435047502de84e87bf0a764a3428d40b5853a181429d86671aa602d486f852703821efc21c80be816b14ec946866722d2354c3df80b501ba146c76e82fb0e8102d60b980b50ada03a415c8144816b14ec8469169053a03842bd80eb016a03a40a08145009a12d405b816c81d7038429d908d21be149c0a28185030102de14e86050a764a343338d530f1607040d7843921e202da070c29d0c0a354c1e287bf0872471405fc53b251a3a54776909c816f271c77640b5897606843c540a783fa26b204ec1351311025e00484c080ab151c075404f80f648240d6401f8ade27f200cc019003e) (ReplayFast.packedGroup 6 0xb9c138819d0151003e042801f010600c40458903015a23ec04b85751e324334830800f0402091477f8872815b15d4042801f0116240c0418031012e3c64007887301c202a6197885c812f011c2ba8bd1120e04dc79f888a8117020c0188085003e28ec2f480ef1e3221cc04588fb1fee1054445408ba3523c547ee408382ae020c7d8401f8046007c01080a9003e055c010401f865e022c46e832d10e6007c8ec88fa8117217404588fb1e8a02e2045c13b017902160458907016a02140188d3508fd021604288fb0116241c04b92a10159025e04b8fbe815b02d4479910706ea0e641cf804911a2347c23a83f90855025e073809711fe02b41988872815b022c0e68906812f02140ab88fa810b021425a91d5004621ca042c57f015a0cbc0428096815b237442e80e71e8a02e408a408b811600c40568903018223ec062885d01c202e2062c08b01870cbc01840c1811600c4197885d08fe08646ed88dc815b022c01880ad00320cbc23f40ad811600c405680b9865a21ca056c8fb011600c410182e7065e080c07384b523a5022e011808a815313dc7d8408b90e60ce4166916311fe3ec41008120810f006423f4085866213da041c02309ed011e02385e5008e02a431f864501063dc43084083815a022c0238083015218fc32285a9010e02143ca82a91062245441d40ad8106435404540a98116021c041832d21aa1e02045c087008e022c05480d70f6102a604587b700321ebc04181dd0e4d022691582c30359021e0238083010e2f3c3cf863f0c8a1f44044835f066a02a47a787c88153011c0438bcf0f3e18fc32287d1010a16a43e18ecf08c502260428083008e0abc91587c9056216a43c192090f85021e054808701120c5c04140a98f3e022e7848046810b05bc0234083808e3c2432580430f45011e02380a90109011e041804703ae074c3a14083a262020a023c04701161d7c8eb80828117011c011875b221e022c044820104061dcc866858f1b8a1dda054c91b010502160238087010a1d9486987da81071fac023877d03a61d4a023c0f52262011a030c13904dd011e1978087008e475c03087bd1f721e8a030cbcf017e07743944047808e20dc3f881dd0eb1011e19880870112052c5d78061008e199c3318f41052a02a4706808305ae455c1da8087011217ac1d882c71c1238042ac87e10f260ac44174083869e020a054c5c50a9d020e04180ed05d2021c04483b51c06040c08282f705ea1122023c0470cca0184198814b01720ed45d7808321964a2c05680a91c4a4ae479140a987da03740548416815b0224043830b1c05011e0308331029602e41da8baf01060724023854b1766388479180a902be4ae2023c14b0662018433080b9076a2ebc04180870112152c2e584f30afa02b402381a50b7213a470540b99806153c2e385c50cca3f6427685a680c3052c19880610a9e1714331866502a63f62030c14b03462ebc32a8331032a02e406280c10186021c042808902e614840e1851f0326018489481190c7633bc08e85b70b8200043328d1b066a19cc0b186a51f161c0c35b85e303be4504863878282e7021404486671e8207041a8830b1a21052e198814b034605cc198808701160224703854f054a0d9404580870112381c198823e82e70cc40a580870116022433281731c0e38642a78547182a04ac0f782c71bee383c1ae8785040639bc3f241738662068c0a5c08b010a022468b81eb0a9e052c33386650a3e305413f414b810a022c0448d1703d644741858d2481eb2f3c19787cc81af0cbc006409fa53205ba04bc2e71f62228409c8a9c810311fc006828680d300b40a0403d8b9601a42e7402d82ba00f401684bf202900f601684fd028900b601684d5028900b601e802d02ba0b648e1402d805e009c00d802d02ca05749278469007a051404b808102fa00641b683e0810300b404040978036009c01784bf03ca00b40b283b9012e006c01789a70755025e016839f0103008c4dc403d85b2006c016814509aa100c0fc809f1e2e08e401e80810046035c0a2825b24be343404b409f85b205140ae924f097e00bc0fc8027003600b40b2846904460c240e4909923ee0c2c201812f047a0a7c38b82bd08ce027c1a3856701ea010c2da8553009103d6124864b09ee158472c409f83923f242a080a3013e09247df8030813f010c2da8552811b0db40a580f5013e475c00a850f0119052e06892ab013e128c2f8861c824b0e741c58437078215b40b684228243433427b411781ae3f4208acfbf0041039625d8f0a81a704946f740af889603b4332829f0c45025e04b884910ca075c43740978bee139448540918cb6229a029cfb1017d00f63438053028a00f4025408d9d7a0ba40478091011a38cc7468d39012e37c417c82f71cee3b2491281b5015e36b408a819b02ee404435640af9d7a025c6f880911d1a0be417b828f011e4894764808d1a7238cc17480af2032065407282331d3102be73b8e570d9e449204bc08d1a720244746808f1c66009c75e82e91042045c34f8fa70d5602bc6d6809705ea3b249129077052244940ca8fdb1cad025e0478e3310421a947b28091012e3a32057c2e9011e38cc41086a51eca023469c80911d1a3af40cd8721244a0bd404bcf5d1ced008600e889b004200c404b889f015e218c0998ffd1139)))) (q (q (q (ReplayFast.packedGroup 6 0x475c015c0e902de00ac07482ef0bca03a2015c0e90bca03a4015808d0afe3c24058402b81d20314784857f005602c2062c0ef01d215c42bf80fd016228b40068105133e075c062891f144e02ac32541058c0e03a207ecf0901d103be0748f09143503a6077895b01d203bc4ad833113aa3ec4100820323ee051a077cac503a6003a074c32f152102be07488d7015e09ba074c00d22622dd2057c1dd012501ce0eb8994801b00342b6816f0bf601cc2ae90f70d7a0dbc057825708a2083c30140af82de118c767800d8bca02bc0068500815f0cbc05740b588c605ba057c16f0662118a045c0b5011500e62f584931f7a385c16280ae805717e40b74027804e1934175864e804f009c0cb864e804f1894326802707de00e2013c64d23ae2dc430f848f0b3a08f410080e909d646a42b68e0506ea1c640778027002a0b7c2bd8537065e00ac39d84cc81df123c3268b710c3e475c2ce823d01d20f0c2b68719236e17d4275820f08b61144265812906a6072a074c20f0c4a46a41f184ff20ad029674387ad08b20cf4165835f221e3ce407e81b101dd024e00980930bca2b7a049d1d70027024c56c8013036e2b7a049c6511439004e898801315b204840498add014a2ae42d5822f066226ea009ca1d0596004c76789bb15b6041457080e92262229c1978118820b2b6c0498add1d9e029455c913104de048423d855b065e14b4539810503510296052902115bd03a632a8a1d059629cc1d79162814b02940748a1c814b408456f81b715b1024e3ee836d0fba029456d8e79147615d40998adf024a095c14d8ad91cb6024c228412594e6029456d8adf024a054456c4125882a06da052cae10b6e02940928126814b04ac56c91f704020cbc052412b865a26ec1978203014b029417341278a122b7a092ca73024a26ec57091d7029e28741d785d3194d04967d88201040647dc56c4121914e046613781d5128104561978020822309bc50e81dd10fd043685d826e820b12b456d40d1811a38149558ef71a3e023400c816f1c0a246c9558ef7215e0db406880151016208c4208833102a128c1ff84751de502362b7858d2166396c2f5862d0ade4adc00c812b011a0c7493282a506a20e8c12b8450820704948d44101808636e207ac0f515be09bc07dc1dd001d03d62e1902d0ba6423c19a85f915be098c07a8b7500322df207acb7b0ad60cbc12085bc81e308047d882e7153a0cbc0734047808e04da077c0470f4103b602386b481bb011c7ac40d7808e3d6a065cbe7001d031623c9065219a174c1008158818726f485189ea8173193427f850301710306327822d0c9a17c495391b6817b02f40ea81d315c502f645481d711c102e632a8010809f07040e186668023004413788d303ba2b52008c087002202e40a1804e8173021c00484f1236101ee04391f101710046008800912362d941bf90bb11cd0046008891b00f603c48f8808680f712ac00440119236004457480090b562b544de837f0b11004648d800915aa0dfc6c9833112850026043807b002200245cc85710a1a02e65c38ae903ba239a04fc203121d0026043807b0022002405190211722208c080809f14ae3fdc054c02313e5027e086824f058a05d2004c019001203ec55d4009a0422bac004801903ba2e22027cb8515ce077447240118022013c044857102de2a8c7d882010c062e3c24a81b6811302240b7404f817202a4027911509220cec81a83451ce90046008809f0173028c050834502dd027e008809f015339ac2b8409f865e4aec027c7fd06d9004601180110ae2028c027864a8023027c30180a9068e004433240a982de06b47848a54813f027c050c29b171d027e0d6816e80f7008c04380a1015201ec04f40ad848a147204fcaeb13e617445c4832f03ae25fa03dc087015202b404f807a80230b541a391c300220cbc732832a80233054153863b218a049c008407b8ffa028c05c807b0c2215bc103820f0526396c22840b99576028c82d85d30c8e18fc4d38a2a815b021c05489cd017227b4056807b0c160e542fd85768173021c05485a9139a02b6323863f134a0b541a39295092a088c8a9876f065e399418440a9814202e405680a913e62e445528aeb04060ac48878d4d14ae12545ca40ad814202e405480ad1c562b9440e8aa108c609b45c640ad9c5627b2054c0a90c0602a45528aeb059a03cc5b382e302720022054c201015a27cc5528aeb056235340548b9481732a1c94991f7014502b63018207015a192a054c2070ade02a484440ad80f6182c2b780a98b920e5408840a1a0422aec45d81dd22622c8a045c0cb0c8d021e57688eb010e022c5ce809781961922045c8eb22622bb4043c1dd171502162758eaa81070774137402588be18a200fcbb7016a2e8a007c8b30013008c00f8903001e23fc042800911a20284041885d004a10b4237808710e623ec27b8f6312c20a5a041c32f0042020c7d88fcd11f5002600788ff10e6022c47d8009065e00841668fb122c60ce4100846b120d0026007801f1206022c47d885d1bb623740048eef025e0452045c00f11fe21cc2b5820301060cbc42e8f4505ce161c46e812f07c9020e439803182f2008200fc00f11fe007c47d802310e613dc15880e11a9a030c42e401f9d9e003c47f88730562007c0108fcd1a99007e43982b11f9a) (ReplayFast.packedGroup 6 0x34053419b801a11fa0ccc00d04a5065e00691f4832700341a54191801a0dc20c6c00d0545062e006818c8313003420340e7801a039a03bc00d00ed061600686f483030034379417d801a1e6a0bdc00d0fd905de0068a7e82eb00345814173801a28f20b8c00d13bd05be0068b5c82bf00345af4159801a259a0a9c00d133105460068918829f00344ca414d801a2bfa0a5c00d16f505260068bb8828f00345d34143801a289209bc00d149504ae00689e6825300345024127801a27ea092c00d138904860068a00823300345044113801a1e72088c00d175504160068a5e820700345834101801a2ef207fc00d14dd03f60068b8081f7003455740ef801a26d2076c00d156103ae0068a9c81d300343e740e3801a26b206bc00d14d50346006894a819f003449d40c5801a2672061c00d177502fe006892c817300344b940b5801a2dec6e1899480e7003457f800d016a2654172807323fa02e2039c00d016a265453480731bc22dea039c00d238a01cc5d340b9801a2abc05c8073801a02d403940b9974e471400680b5132a39cc5bd40b5801a008c5008aff065e2abc16682e10406007c00680b501f62e9a05ac00d0662006450085d11771004e2a58008801b00342f28012801b00342f281d0801b05ec2f2829b001902c68c38a5a8017077400540ad81a203fa055c52300110236239800880730dec015401f95f6007c2078990803f0cbc00f85b3155a00e400f8bb70776264200fc00f0b2602341b98655003d00e6166835f1f620c4c132833113fd007e5db8557003e463c1988afb061e20e44ff914124662ed45d88545007217f2054ce471f61028e1428fb081431c7c004408d865e2ab2045c07f047a05c48264087865e08ea03dc4cd10d5019661185131939002e8cc814d04e61164146800a80bf0dd47964053861a372a021c0bf03ba29fa01ec4fb1d79004e2588603002500767e28265241d004e01580cf00263c245104013801a145c8e28f090a2e00ac52d802313522614530801300ca284a009c51700460c3c05a401182924132006c00d0a2d002e8cc81db0362035a004c0090026002c8fb832f04023ec453a400980162b9400588a90016002448d8093069a028a005c05f03ba0024005801d002249ec527401180220074021800900f62e0c0138b872356443c29c8b84803b00f40058011003a293a021c05300f6010c101805f0012004c286802b234e0cbc7d88a9680f749ec00440538086080c009832f00a5010e011803d01850046008805f010e01ec071804280f747c400440118012246c0048087001647c4008405f8012038c03d80870172002c440805f1ee2023202fc86d002611c4197805e80f7038c436801300f6080c7d8811480f701ec004800b11c6220401391ab11cd01ee071886d00260cbc0108179001602347b88880803b0b2c19e801d03ba234c9218f3906be1eb41448531022603b2008c08b0022007613790fd11c1004604580090022004c0ee88e3004e01ec15892a3065e0072045c88103ba293a021c1dd13d500f689880088017475c004c0130012002c0b78331065e1522004c00b007a0284004829b00150026021800b007a2b9405480870012008c4f682b101164514528408b8202022c5c140a980860d5400540438016010c01e85a914a22b942d78047001100f60548201001600f42f28fb10162283a054c603001500f6784800b8046002c5a9803d172227cc10182e105ce18bc097858706ea0df41c0802b09b62d9a044c20300ab265c2c3403d81c627cc0588aa50152021c01e8b95059a458c19c8aea807b2bac4f9808917320ac40058b5300aa11dc015856f01d602b401e405593e602245cc8aeb0162002c1588617015642247378054815327cc0588aa501122e6457580c514ae002c5a98655001211dc84d89a68113004c19789f31046004c552836d23ee021c0598259172a0b4c0818a568017004c054865500162e6404484d1172102260098089016205e4552400b8026002c5c8832f02a22a92044c33113e5002e05480890b5600ac07189f301622a9415d8b950aea4a547d1800b14ad022600983310111038e1988012819315a42c140ab8ba63922054c0a901922e62054c0a9001202ac5c885ab045d02ae0748b8901c600240098331015627cc5d48aea81d3021c8e280e3801e453c5b340c9810e004c1978331154a27cc16680c90ca6447c5c840c98606021a062c2b1254502c61978012812f11dc01540138162025c0099131001d02f61bf802a816302f4058809703a62baa04bc097002502f605880130aae25fc0648648816344c400940a3804626f2009c0e300262b8c0e988e0811b238c86688e48027038c058808d01460b2c0eb9187105204bc8cb80128163038c05180b1143d023607180a3011a2bac7848a1e811b0234058c1d7149d0236784808c8147179405e91d712fd02360eb8b88811308bc4f9406582de0d2404440499b9209ba015c049226200aa024c08d00921f5c051801300ca051c8d491f70ada08047d8852514e101960248a1b00460192051c1ed0093028c02480b1028e28dc16582e100460bb2058c0490146194451b40a3814a0e12024c02b014619342b684ff1b6a0124058914f022102c6058802b0146009c2b8804921fa272c1589187254609841978a848163024c87e8048811b)) (q (ReplayFast.packedGroup 6 0x53c386405381b6246c01f918500a500fe06d891b007e0064029c0b3033500fe48d8053007e066c17880539236042c25980ef027a04bc00589f7065e014c16f84530c75042e077813d123647dc06d800b07221354197810b021e06a41868164821f043c088c30d1d71043e00a84c28217246c06d800b031a47141868353030a3a8a077d1f709663ccc8bc40e986a6061475040db89fa43ec25984fd001609da02dcde90019010e00681971d16035a016ccb50a2632fa005c91b0016109401680431d7604c40054043805a46140cd402d808604f4016805a80870504197800b025e010c200839100a6078a021c043001d002e48d800a80e701cc09340439f7e010a064cde9024d016e200819a8017002c02d8023001a12cc8ea812f1f7e03ba02dc00b065e031c02d8400818f0cbc0cd400b804612cc8cb84dd001600341ba80c9018e25ec2b482030b0d031e0068203228e031a064d19700464614093800f00e70774092400b81b64614011800d0966473c26e8149001e0dd4074811302fa049c079832f01de3ec400580731d520bfc21b80c90c7503a625980fa81b7008c00684b30049032e09480cb001a080c7d880ed065e0622065c0db0196054a06dc17503ae0442069c1790019032e197815701d9031e2a4801e817712cc06340ada1fa003a04ac0a50249022e866800c80bb37a409440539f7e03a2028c1210531011609d80c4803704d40ac40179992165c6174009826a3fdc05f4003801206fc001856d072200541fa800307320024002c30d0361000e011800d002e05241ee8009071200141ba8003001a05242998393025e471424480150282047c08d80550036079411184b91d09006e8c380a680070f741c483e907d60054222816d043e16941868002802f005c002906f02be11bc1ba8023025209742188152802f005400d8f2f20aa0c9c1bb83c71e7e005c19682df08c9005e002801b002a41541e38016804b065c8e9401b800a003400a838d0046065c00d83c723a5006e00680150af23ec40c582dd236900260028009096606a400681490046005e07d812880130fa41cd838907ba005425984f521f6046c1bb803303ee468a002c00900a201741d0801b000a00940df8e61002e183c03f8243008a12cc028801b00fa02ec02940458b32187a00bc4b308be117404a4009800a00940228009002e15b41834017804a00140228009060e24040128005008a005400c839123ee128c261810b002e034c18680ca801312cc00a8009072215b413d4009896602a400a8f2f20aa0eac1938377088e119406689010bea14647308009028e05846f1400986420022022c38d000a00540228221043e1074019815b1e2e014e007830d1b9613540654045873e00342198a3b003e15ac0028025001a0dd4186849b0b0d0016002802501520054259822300a602b41cf838d090e10dc0118f1700b643ec297808b008a057415f8467030e3a5c18440ad8446005493483ab23ee13242614053844612cc1d083a500fe036c2cd84fb0bc1001600283a1015a088c029807f037e166a056c00500a20e8401280ac81b7169430d807e815b04fc00d81bf1cc20c340b080ca8157066408c40058156087c1118221002a02b401280a9004640e40078f1701b60eac019841d02b604f41978005061a06140d540db865e2bd2055c4b3002a02b4012805308ba0c9c01184931e2e004411e815508ce168422b84d90af20cfc0ad817f01b5014e00a80ad004a169430d833100a63c5c04540538e82005408791b4804b0e64837802307360f74299800d093a122c1c483e907d611bc00a8375036a0e4c0128787082a1c3c10f80330236014c0074025801202ac08e80250442113a0dac06d1476007c2b58587221201ca05ac193016906c627d8164835b451c00f41a9873214f20b2cf17007a00540e3800f190a05bc7568367230a06fc2598dcb09de046c0b2835b03ee0932015c3c9005506961e7802a83430f34015419587a200aa0bdc3d7005505c61ed802a82df0f4c015415187aa00aa0a7c3cb005505361ec802a829711ec01541498b5600aa0a3c5110aa903c62888f50801314a400440698a56002202dc05b00d1023e01380f0804b023c01240ad804e02b2057c0af16ed04862bf8280816702a405940fba3aa0032079c15103ae0492070cff70209030e1be802a81832bd41d640b5a30e038a054c36d096e0abc7a7833501820d7c0bd4073840605c202cc4750055007e011814d024202d40a480a9029e007c070800c803f02a40a7805902de04840a680b502920ac400f8073052e080407940738152053c02c816f0242053405a8149056200ac23b8297086208042854059829a01cc0618059029e051c19c80fa828f02d40a4814d2282048202cc01f0296051c27d8195003e02d40a48121029a038402c800c8297075c0a640b58152053c0a681210296068400f8019016a00320a5c0a9029e05340a581a183ae051a0a5c4fb003d02d610182e704ce015200fc0b5024201cc0d0814f018605341dd801e816b052c0d0814f016a364c7a2820106ea068e2ca800c83430cc4054c12101f601cc0a680c3067202a41af40fb865e03ea00fc32d01f50036006801e8087003402140f1801a03c207ac00d01e90276006809c81970034065419d801a17b2007c00d001d02de00680b6814f) (ReplayFast.packedGroup 6 0x139c6c78d491b4e0d9c81b83a703762cc401a805700fe10842ce8d69000236ac135828d1a5100fe020826b0d821b0c33b86d7040a05247cd403b800a002c1168d71046635a40f38239061600ec33d8f831ef6016c01f8d490246361c2af90451aba45c40e0802123fe193419291390e3100fe02d84eb1b4900ee01d800b047203dc5f8403b801608cc6b4823917e200ec03c80751b4a00fc275855e802b001400a805b09d6193202dc005007e14141fb4015800a014c282803f1a92002c6bd8da917e203e403184e71b4e06ec00a8d71045216746b490cd1b560a34306845901ba098c13282751aed00560028da917e214140a68d8f06ce35ec00a8213047a01fc103820d0b1611440b38d77000a36a45f88505029a3524001800b0616157c753802100f6361c266824706a6118c46c40538c9a0012022c2c10885010e13780bd021900f60029131001100b689880048057475c00240298b0a026c0a780991ac1009601489f6803f2d54250401b829a053c6554011802205c40a881a5193500460088ca5005632c200ccee70342330200bc0170032006c00e814d005a30a200eced50a26388a00dc17102a2019200cc01902e205446514019997e053476c4017802e0d5c0bd8052802305ec0ca8ed0801f218410188848017193c00240098126020c04840058006001400483b6800b003c0058023001e006c00280fd012606cc095400f865e007c0754005800a003c00d8100801f00140ba8655065e03b405b80ed059a0cc49078fb1249604a2002c019000a008c00882cd01523ec400780fd003a04aa002c011000a0cbc00780ea800b008c002801101d6364c067401981260044007d0bb001d00460088025024a0cb40bb8019002200941988124804b00441ba803d065e05dc0128fb0807b0044131809301a239cc002817680230dd4008832f003e0cc409580eb01a6023c2ca40258402080c0d140118022008c05480fd01720eec00280ea8037006c00fd14f001d006e07a8023025500660c08fbe80173efc09c800e8013008c002c32f0006039c00180090016066c002801900b500160a9800502e9003668e80928017000c005800d01ea00460738d1c801b009400682e70036002a006c00b0022000c00f80251bd2003406f8de9001a0b9c10082e30c5617cc134824504ca00f419a911706be040a01ec5dd02d6067c2ca805f0171009600180e68023009400880e30232011c0924011804a000c01e8011230e03fa01ec003004a00f40218045000604dc7a2800c808b06746e791f68087000c0238181230d00f606280bf008e0342012c025007a02fc08281d7028500f6001803d0596443c88f820123ee0032012d08f066a00940719141028500968478335000600948a0803d8322461a012c003015a024a00dc2010406022a008c04501f9002e001819100133474095400583a6003a001c91b001213ec0638023004a02a401e891b0036036c002800d001612cc1868353030a004472585811d360e8400180b302e2069463d8e9d00d60422012c91b0036008c259800d01b600140a48024807b246c00484fb0036003406d8005029200f40af80c3004600340cb80cb035900f648d801b001a036c002800b0966008c01e804300ba02d40d6405d8012008c20185750a9217a473c8a3b0506167c066832900da139c0464043801e02a419780fb01c6046405582cb0c8201c201ec00d018616048878172801312cc879891b0046006c00680db000a0524005800901ae029c01e805d035900f648d80090016006c00680db000a052406b8023014e06b4259807d00de008c002801508060b742a440098046006c06d891b000a00340a48015001612cc01e801f0806002487d806f00fa04bc16e8549008501762f480cd00cd00f601e891b0046006c00680db000a052409480a9012a046201ec91b003647940064009801608ac03340058046006c00284b300210016011800b12360c34004891b003601cc002800d01b6002c197803d230a02740a581971f6203b201ec05d0016246c1868077003601cc002800d01b604bc0dc8081007a0322040c14b032e394203bc01b123601cc002800d01b610047268d9b032e04bc0a580c880bb01cc002891b0036003406d800b06ea10046cd812f004601740a5809c80e701cc19780771236006c005808080ef246c005830d007901ce005891b01090016005891b061a0014004c03d0335001625980051d5201dc06d80091e2e00da004c00b12360c3406d801b00ee008c05d800f065e003400491c501aa01cc61a84d702d23dac6b140bb865e0216054830d0013061417940059236006c03b80050046003400580bb0012021205dc0db1cc2141c25080a900160d6448d832f061a0614752400580ee246c06d800b000a100205ac203016902ce48d800b061a393c059832f033613ec75a40b38016246c18680e9238a246c00d800d001e008c039c20300e502760708126810b03246f480f28013003c004819280ef246c005811080cf006c06d80ba80a738c477c85131de5006e48d800b061a006a01fcbf11b5205bc6cb401b9236003c06d803f230a3bbc029818d09423ae400d8067190605bc0428eb48037036c025891b001e00fc8c28eef00a606342508d831d72002c0b18dd31d6a495c27484eb1c2a069c0468eb71d5601dc04e801b0a26))) (q (q (ReplayFast.packedGroup 5 0x36005800d0056001409d802d230e21e40eb8882801b002c42d800910be213c023802b1095002e005802d000604e404981dd00c1002e001800d000600b40ee8d1d04dd002601a8000800b000c01e40018012002c0008375000a028423e80248017000c0008053005600240c1805b0016000c0008009030600ac02d801b002212f425f844d1d7600ca008c02b00a60cbc0e284f900a600040048183227200ec38c820105920b82004c0010006013c00980630a2a15b47a14001800a00ac00080d5022e017c0098009065e06bc32b801100c600bc7a1801f0b820d0a008c00300a6001400080d50012004c02f84a9020e069c00f8e950032107a004c003000a000406a80130022002405e91a9050d004e01580130142199c18f81ae8023000c002847d00110006001800500a6005c008804b008600740d3802500d6019403380290092005400084cd017a05446ba8d6d1afe00e43104029800a014c00b80110096010c00e81a7004a01ac0328067005200dc7338edb1d2234ac72981e725620a2401f4037817a1654143402980a60014008804b0086005c00e81a702960e5a012c0030011007600189d9003a44e470e4017808600440258013002e069c097804d006e3f0c02840178006014c00284e70026010c008804b028a00a400b80450886000c0a28025002a017423e40178006014c00284e10086005c2748145025a004402584e7005214b42698065085e009400a855b0091010e00b80530022012c015816b24ae010c31a913909f245e4009852d22e60116001804b008a0146001800504de024c29681dd01b2156a021c04f005618ec00e84e1010e039200bc01100d618dc00b85a2803b000c90589d8802f000c02980050022019431b85910c72012c01584e700de005c034843d00b2007402b804300a1016600180050056036402c804383ba010c03080b0802f014c273836900e10046029801106d2138c27391390e3201bc00b807186de00643484017802e01a2037c66700560c94213405980b22b2404b8af080db00ac43c400b85d6002a035c2310015019e11c800a80cb08dc005401187e6004200ccbd109ce4a32008c0110031018e02780f1065e063a02fc55108c2198a02ec13900a101660a58059159d009624180590296259200dc2070049006602e801b0031017664f8edb02de3b3202dc32f0181015e04980bd00722b2a00ec01d1db100168f88004808304cc0024027804e001201dc3670006085200ac00b007635ec6d48015046208dc6b88d690512079c01a804b000200fc9584035a042001200ac005204200ec6bd8bf101f2018c00a805b1b52000c6d2814d09d6) (ReplayFast.packedGroup 3 0x1400180bd00aa347410180230851002e01a80230006002c04980bd0006024c85d8012801722b4001914f012500260138007805a00ac00580070012241400780a51111001e004800b001a003c0038ecf002a21d447a80a303ae0084197885e800f003c004800b004600ac0238861110645040eb8007065e212a007c00d1d9e002c00488b5001a01b4001886501263784887884f0402433445782d302290036005800f115a00344328203221e01b2007c00f001b0cc4006400f80220034004800b001e045200ac02b1119003e7d8802b001e011c05188748027022443240118012002c482801100562222008c0a51161)) (q (ReplayFast.packedGroup 2 0x2f42668139006221d2000c00d01520002006c005001a003c01580110596447c0118014801b00ac005801706620cbc00980a504063ec40064013814a004a00bc00b0056029400b40038006043200bc0031489005600189e88027000c4d1401180062932007c003015d00360018a0c800b00140168286800b) (q (ReplayFast.packedGroup 1 0xcbc8a788fd11ee21c491a8020801b0cc40024003800a0cc4005800d000202f4015802d013e003c0ee8002801f0294430400d800e001419780010152) (ReplayFast.packedGroup 0 0x350012002c0028001000e02a40208003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29169 : (runProg 6 (evenMask 217) (s29169,get4 s29169 0) p29169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h44 h46 h54 h61 h64 h76 h84 h94 h96 h107 h115 h116
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u43 := (R u107 Z2189 107)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u115 (R u107 Z3058 107) 115) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s29169 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4490,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,Z5308,Z864,Z864⟩,⟨Z1893,Z6753,Z1893,Z1893⟩,⟨Z2866,Z7332,Z2866,Z2866⟩⟩,⟨⟨(R Z189 u76 76),(R Z4805 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u94 Z1119 94),(R Z5520 u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2054,(R Z6842 u28 28),Z2054,Z2054⟩,⟨Z3355,Z7654,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z344 7),(R Z4900 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1389 u123 123),(R Z5649 u96 96),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u107 Z2273 107),Z6925,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3754⟩,⟨⟨Z629,Z5035,Z629,Z629⟩,⟨Z1729,Z5788,Z1729,Z1729⟩,⟨Z2576,(R Z7128 u28 28),Z2576,Z2576⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4640,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u115 (R u84 Z950 84) 115),(R Z5437 u96 96),(R u115 (R u84 Z950 84) 115),(R u115 (R u84 Z950 84) 115)⟩,⟨Z1924,Z6770,Z1924,Z1924⟩,⟨(R (R Z2927 u116 116) u118 118),Z7370,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z269,(R Z4824 u76 76),Z269,Z269⟩,⟨(R u71 Z1165 71),Z5560,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2077,(R Z6859 u44 44),Z2077,Z2077⟩,⟨Z3425,(R Z7736 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z422 65),Z4955,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u94 Z1479 94),Z5671,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2336,Z6991,Z2336,Z2336⟩,(R Z3976 u76 76)⟩,⟨⟨(R u94 Z684 94),Z5211,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1756,Z5840,Z1756,Z1756⟩,⟨(R (R (R u115 Z2661 115) u116 116) u123 123),(R Z7159 u44 44),(R (R (R u115 Z2661 115) u116 116) u123 123),(R (R (R u115 Z2661 115) u116 116) u123 123)⟩,(R Z4318 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4716,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5465,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6805,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z3031 57),(R Z7512 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4845 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1220 84),(R Z5594 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2126 121),(R Z6876 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3500,(R Z7772 u44 44),Z3500,Z3500⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4981 u96 96),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1566,Z5702,Z1566,Z1566⟩,⟨(R u107 Z2433 107),(R Z7043 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,(R Z4022 u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z5241 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u115 (R u107 Z1799 107) 115),Z6714,(R u115 (R u107 Z1799 107) 115),(R u115 (R u107 Z1799 107) 115)⟩,⟨Z2757,Z7208,Z2757,Z2757⟩,Z4376⟩⟩,⟨⟨⟨Z88,(R Z4769 u76 76),Z88,Z88⟩,⟨Z1075,Z5496,Z1075,Z1075⟩,⟨(R u71 Z2013 71),Z6824,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3257,(R (R Z7593 u28 28) u44 44),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z327 71),(R Z4876 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z5616 u96 96),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2216 107),Z6895,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3642,(R Z7815 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R Z540 u76 76),Z5006,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1663 1),Z5751,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z7066 u116 116),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z4064⟩,⟨⟨(R u16 Z780 16),Z5267,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1848,Z6732,Z1848,Z1848⟩,⟨(R Z2848 u51 51),Z7265,(R Z2848 u51 51),(R Z2848 u51 51)⟩,(R Z4443 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4506,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,Z5312,Z897,Z897⟩,⟨Z1898,Z6757,Z1898,Z1898⟩,⟨Z2878,Z7338,Z2878,Z2878⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4810 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5525,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2061,(R (R Z6846 u28 28) u116 116),Z2061,Z2061⟩,⟨Z3373,(R Z7671 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z366 71),Z4922,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1393 u123 123),Z5653,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2280,Z6950,Z2280,Z2280⟩,Z3800⟩,⟨⟨Z641,Z5040,Z641,Z641⟩,⟨Z1740,Z5821,Z1740,Z1740⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7141 u44 44),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4650,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z998 84),Z5444,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1937,Z6774,Z1937,Z1937⟩,⟨(R u57 Z2940 57),Z7377,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z288,(R (R Z4830 u76 76) u96 96),Z288,Z288⟩,⟨(R u71 Z1172 71),Z5570,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2081,Z6863,Z2081,Z2081⟩,⟨Z3441,(R (R Z7746 u28 28) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z430 65),Z4962,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1490,Z5684,Z1490,Z1490⟩,⟨(R (R Z2346 u110 110) u125 125),Z7002,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R Z3995 u76 76)⟩,⟨⟨Z705,Z5216,Z705,Z705⟩,⟨Z1760,Z5849,Z1760,Z1760⟩,⟨Z2677,(R Z7165 u116 116),Z2677,Z2677⟩,Z4323⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4734 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,Z5470,Z1038,Z1038⟩,⟨(R u7 Z1984 7),Z6810,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z7520 u116 116),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4849 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1235,(R Z5601 u96 96),Z1235,Z1235⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R Z6881 u116 116),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3506,(R (R Z7792 u44 44) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R Z491 u90 90),(R Z4988 u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1594,Z5706,Z1594,Z1594⟩,⟨(R u107 Z2438 107),Z7048,(R u107 Z2438 107),(R u107 Z2438 107)⟩,(R Z4028 u76 76)⟩,⟨⟨(R u71 Z751 71),Z5247,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,Z6720,Z1819,Z1819⟩,⟨(R (R Z2766 u118 118) u125 125),Z7241,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4411⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4773 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,Z5504,Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z6829 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3263 u123 123) u125 125),(R Z7608 u44 44),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4881 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,(R Z5629 u96 96),Z1341,Z1341⟩,⟨(R u107 Z2222 107),(R Z6899 u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3649,(R Z7827 u44 44),Z3649,Z3649⟩⟩,⟨⟨(R u16 Z557 16),Z5013,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u65 Z1692 65),Z5768,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z7090,Z2507,Z2507⟩,Z4076⟩,⟨⟨(R u1 Z817 1),Z5276,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1855,Z6739,Z1855,Z1855⟩,⟨(R u115 Z2852 115),(R Z7274 u44 44),(R u115 Z2852 115),(R u115 Z2852 115)⟩,(R Z4462 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4512,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),Z5424,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1905,Z6761,Z1905,Z1905⟩,⟨Z2897,(R Z7349 u44 44),Z2897,Z2897⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4814 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),Z5530,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2068,Z6850,Z2068,Z2068⟩,⟨Z3382,Z7707,Z3382,Z3382⟩⟩,⟨⟨Z387,Z4927,Z387,Z387⟩,⟨Z1461,Z5660,Z1461,Z1461⟩,⟨Z2295,(R Z6972 u28 28),Z2295,Z2295⟩,Z3825⟩,⟨⟨Z649,Z5045,Z649,Z649⟩,⟨Z1746,Z5826,Z1746,Z1746⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7148 u44 44),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z4226⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4666,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1004 84),Z5450,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6794,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2947 57),(R Z7390 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z295,(R (R Z4835 u76 76) u96 96),Z295,Z295⟩,⟨Z1197,Z5584,Z1197,Z1197⟩,⟨(R u57 Z2100 57),(R Z6867 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3447,(R (R Z7755 u28 28) u44 44),Z3447,Z3447⟩⟩,⟨⟨Z441,(R Z4966 u96 96),Z441,Z441⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5689,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2409,(R Z7023 u44 44),Z2409,Z2409⟩,(R Z4002 u76 76)⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z5223,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1764,Z5858,Z1764,Z1764⟩,⟨(R (R Z2688 u20 20) u51 51),(R Z7170 u116 116),(R (R Z2688 u20 20) u51 51),(R (R Z2688 u20 20) u51 51)⟩,Z4347⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4739 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1049,Z5482,Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z6815,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3120 u122 122) u123 123) u128 128),(R (R Z7527 u28 28) u44 44),(R (R (R Z3120 u122 122) u123 123) u128 128),(R (R (R Z3120 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4857 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5606 u96 96),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2166,Z6887,Z2166,Z2166⟩,⟨Z3524,(R Z7801 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z499,Z4994,Z499,Z499⟩,⟨(R Z1600 u96 96),Z5716,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u107 Z2444 107),Z7055,(R u107 Z2444 107),(R u107 Z2444 107)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u16 Z764 16),Z5252,(R u16 Z764 16),(R u16 Z764 16)⟩,⟨Z1825,Z6724,Z1825,Z1825⟩,⟨(R Z2771 u125 125),(R Z7251 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4419⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4778 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5509 u96 96),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2035,Z6833,Z2035,Z2035⟩,⟨Z3322,(R Z7614 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4886 u76 76),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1369,(R Z5635 u96 96),Z1369,Z1369⟩,⟨(R (R u107 Z2236 107) u123 123),(R Z6907 u28 28),(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,⟨Z3665,(R Z7832 u116 116),Z3665,Z3665⟩⟩,⟨⟨Z609,Z5018,Z609,Z609⟩,⟨(R u65 Z1703 65),Z5775,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z7102,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4096⟩,⟨⟨(R u65 Z845 65),Z5289,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1865 u116 116),Z6743,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u115 Z2856 115),(R (R Z7288 u44 44) u116 116),(R u115 Z2856 115),(R u115 Z2856 115)⟩,(R Z4467 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4580,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z940 u20 20) u51 51),Z5430,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨Z1920,Z6766,Z1920,Z1920⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7364,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z262,(R Z4819 u76 76),Z262,Z262⟩,⟨(R u7 Z1149 7),Z5544,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2073,(R Z6854 u116 116),Z2073,Z2073⟩,⟨Z3388,(R (R Z7728 u44 44) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z402 1),Z4935,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5666,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6978 u44 44),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u16 Z654 16),Z5054,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1752,Z5835,Z1752,Z1752⟩,⟨(R u115 Z2652 115),(R Z7154 u44 44),(R u115 Z2652 115),(R u115 Z2652 115)⟩,Z4242⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4688,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1013 84),Z5454,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1963,Z6799,Z1963,Z1963⟩,⟨(R u121 Z2963 121),Z7501,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4839 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1205 u20 20),(R Z5588 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2119 121),Z6871,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3472,(R (R Z7761 u28 28) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u26 Z456 26),Z4972,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1557,Z5694,Z1557,Z1557⟩,⟨(R u107 Z2428 107),(R (R Z7032 u44 44) u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,(R Z4010 u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5236 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1790 u43 43) u51 51),Z5869,(R (R Z1790 u43 43) u51 51),(R (R Z1790 u43 43) u51 51)⟩,⟨Z2735,Z7181,Z2735,Z2735⟩,Z4360⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4745 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1070,Z5487,Z1070,Z1070⟩,⟨(R u7 Z1997 7),Z6820,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7566 u116 116),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4864 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z5611 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6891 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3550,Z7809,Z3550,Z3550⟩⟩,⟨⟨(R Z519 u43 43),Z4999,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1604 u96 96),Z5736,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u16 Z2463 16),Z7061,(R u16 Z2463 16),(R u16 Z2463 16)⟩,(R Z4047 u76 76)⟩,⟨⟨(R u16 Z775 16),Z5261,(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1834,Z6728,Z1834,Z1834⟩,⟨Z2829,(R (R Z7255 u28 28) u116 116),Z2829,Z2829⟩,(R Z4430 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4800 u76 76) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u94 Z1107 94),(R Z5515 u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2044,Z6838,Z2044,Z2044⟩,⟨Z3328,Z7634,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z340 7),(R Z4891 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,(R Z5640 u96 96),Z1375,Z1375⟩,⟨(R (R u107 Z2241 107) u123 123),Z6919,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3689,(R Z7846 u116 116),Z3689,Z3689⟩⟩,⟨⟨Z621,Z5030,Z621,Z621⟩,⟨Z1717,Z5783,Z1717,Z1717⟩,⟨(R u121 (R u115 Z2548 115) 121),(R Z7114 u44 44),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z4110⟩,⟨⟨(R u65 Z853 65),Z5294,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z6748,Z1871,Z1871⟩,⟨Z2860,(R Z7316 u44 44),Z2860,Z2860⟩,Z4475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4492,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z882 26),Z5309,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1894,(R Z6754 u28 28),Z1894,Z1894⟩,⟨(R u115 Z2868 115),(R Z7333 u28 28),(R u115 Z2868 115),(R u115 Z2868 115)⟩⟩,⟨⟨Z194,(R Z4806 u76 76),Z194,Z194⟩,⟨(R Z1125 u118 118),Z5521,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2055,(R Z6843 u28 28),Z2055,Z2055⟩,⟨Z3357,(R Z7663 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z361 71),(R Z4901 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1390 u123 123),(R Z5650 u96 96),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u107 Z2274 107),Z6926,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3756⟩,⟨⟨Z632,Z5036,Z632,Z632⟩,⟨Z1730,Z5817,Z1730,Z1730⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7132 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4199⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u115 (R u84 Z952 84) 115),(R Z5440 u96 96),(R u115 (R u84 Z952 84) 115),(R u115 (R u84 Z952 84) 115)⟩,⟨Z1925,Z6771,Z1925,Z1925⟩,⟨(R (R Z2928 u118 118) u128 128),Z7372,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z270,(R Z4825 u76 76),Z270,Z270⟩,⟨(R u71 Z1167 71),Z5563,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2078,Z6860,Z2078,Z2078⟩,⟨Z3427,(R (R Z7737 u28 28) u44 44),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z424 65),Z4956,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u94 Z1481 94),Z5680,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6992 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R Z3984 u76 76)⟩,⟨⟨(R u94 Z686 94),Z5212,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1757,Z5841,Z1757,Z1757⟩,⟨(R (R (R u115 Z2663 115) u116 116) u123 123),(R Z7161 u116 116),(R (R (R u115 Z2663 115) u116 116) u123 123),(R (R (R u115 Z2663 115) u116 116) u123 123)⟩,(R Z4319 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4722,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5466,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6806,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3071,Z7513,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z309 7),(R Z4846 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1221 84),(R Z5595 u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2128 121),(R Z6878 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3501,Z7777,Z3501,Z3501⟩⟩,⟨⟨(R Z488 u76 76),(R Z4983 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1574,Z5703,Z1574,Z1574⟩,⟨(R u107 Z2434 107),Z7044,(R u107 Z2434 107),(R u107 Z2434 107)⟩,(R Z4023 u76 76)⟩,⟨⟨(R u71 Z746 71),(R Z5243 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u115 (R u107 Z1805 107) 115),Z6715,(R u115 (R u107 Z1805 107) 115),(R u115 (R u107 Z1805 107) 115)⟩,⟨Z2758,Z7220,Z2758,Z2758⟩,Z4399⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4770 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z5497,Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z6826,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z7601 u44 44),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4877 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R Z5625 u96 96),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2217 107),Z6896,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3644,(R Z7821 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u16 Z547 16),Z5008,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u1 Z1666 1),Z5761,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),(R Z7085 u28 28),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,Z4068⟩,⟨⟨(R u16 Z783 16),Z5270,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1849,Z6735,Z1849,Z1849⟩,⟨Z2849,(R Z7268 u44 44),Z2849,Z2849⟩,(R Z4446 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4508,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z902 84),Z5419,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1899,Z6758,Z1899,Z1899⟩,⟨Z2884,(R Z7339 u44 44),Z2884,Z2884⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4811 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z5526,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2062,(R Z6847 u28 28),Z2062,Z2062⟩,⟨Z3375,Z7672,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z367 71),(R Z4924 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1429 84),Z5655,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2282,Z6953,Z2282,Z2282⟩,Z3818⟩,⟨⟨Z644,Z5041,Z644,Z644⟩,⟨Z1741,Z5822,Z1741,Z1741⟩,⟨Z2596,Z7145,Z2596,Z2596⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4652,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z999 84),Z5446,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6775 u44 44),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2941 57),Z7378,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z289,(R (R Z4831 u76 76) u96 96),Z289,Z289⟩,⟨(R u71 Z1174 71),Z5574,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2082,Z6864,Z2082,Z2082⟩,⟨Z3443,(R Z7749 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z431 65),Z4963,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1499 u125 125),Z5685,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),Z7011,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R Z3996 u76 76)⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z5219,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1761,Z5850,Z1761,Z1761⟩,⟨Z2678,Z7166,Z2678,Z2678⟩,Z4324⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4736 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1041,Z5471,Z1041,Z1041⟩,⟨(R u7 Z1986 7),Z6811,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z7522 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4852 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5602 u96 96),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6883 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3517,Z7797,Z3517,Z3517⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4989 u96 96),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1595,Z5707,Z1595,Z1595⟩,⟨(R u107 Z2439 107),(R Z7049 u44 44),(R u107 Z2439 107),(R u107 Z2439 107)⟩,(R Z4036 u76 76)⟩,⟨⟨(R Z754 u80 80),Z5248,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1821,(R Z6721 u28 28),Z1821,Z1821⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7244 u44 44),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4412⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4774 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,Z5506,Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z6830,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,(R Z7610 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z332 71),(R Z4882 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R Z5630 u96 96),Z1358,Z1358⟩,⟨(R u107 Z2224 107),Z6900,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3651,(R (R Z7828 u44 44) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z599,Z5014,Z599,Z599⟩,⟨(R u65 Z1694 65),Z5771,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),(R Z7091 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4082⟩,⟨⟨(R u1 Z823 1),Z5285,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1857,Z6740,Z1857,Z1857⟩,⟨Z2853,Z7275,Z2853,Z2853⟩,(R Z4463 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4544,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,Z5425,Z917,Z917⟩,⟨Z1911,(R Z6762 u116 116),Z1911,Z1911⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7352,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4815 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),Z5531,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2070,Z6851,Z2070,Z2070⟩,⟨Z3384,(R Z7708 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z389 1),Z4930,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5661,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2310,Z6973,Z2310,Z2310⟩,Z3854⟩,⟨⟨Z651,Z5046,Z651,Z651⟩,⟨Z1749,Z5827,Z1749,Z1749⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7150 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4668,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1007 84),Z5451,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1951,Z6795,Z1951,Z1951⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7393 u44 44) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z296,(R (R Z4836 u76 76) u96 96),Z296,Z296⟩,⟨Z1198,Z5585,Z1198,Z1198⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6868,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3469,(R (R Z7757 u28 28) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u26 Z446 26),Z4967,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R u94 (R Z1547 u90 90) 94) u96 96),Z5690,(R (R u94 (R Z1547 u90 90) 94) u96 96),(R (R u94 (R Z1547 u90 90) 94) u96 96)⟩,⟨Z2411,(R Z7025 u116 116),Z2411,Z2411⟩,(R Z4004 u76 76)⟩,⟨⟨(R u7 Z716 7),Z5228,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1787 u43 43),Z5859,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2689 u20 20) u51 51),Z7176,(R (R Z2689 u20 20) u51 51),(R (R Z2689 u20 20) u51 51)⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4741 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1058,Z5484,Z1058,Z1058⟩,⟨(R u7 Z1993 7),(R Z6816 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7541,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4860 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R Z5607 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,Z6888,Z2171,Z2171⟩,⟨Z3545,Z7802,Z3545,Z3545⟩⟩,⟨⟨Z514,Z4995,Z514,Z514⟩,⟨(R Z1601 u96 96),Z5730,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u107 Z2446 107),Z7056,(R u107 Z2446 107),(R u107 Z2446 107)⟩,(R Z4043 u76 76)⟩,⟨⟨(R u16 Z770 16),Z5255,(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1828,Z6725,Z1828,Z1828⟩,⟨Z2825,(R Z7252 u28 28),Z2825,Z2825⟩,(R Z4421 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4782 u76 76),Z141,Z141⟩,⟨Z1103,(R Z5511 u96 96),Z1103,Z1103⟩,⟨Z2036,(R Z6835 u44 44),Z2036,Z2036⟩,⟨Z3323,(R Z7616 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z337 7),(R Z4887 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,(R Z5636 u96 96),Z1370,Z1370⟩,⟨(R (R u107 Z2238 107) u123 123),Z6910,(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,⟨Z3666,(R Z7835 u116 116),Z3666,Z3666⟩⟩,⟨⟨Z615,Z5019,Z615,Z615⟩,⟨(R u65 Z1704 65),Z5776,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),(R Z7103 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4099⟩,⟨⟨(R u65 Z847 65),Z5290,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1867 u116 116),(R Z6744 u44 44),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u115 Z2857 115),(R Z7290 u116 116),(R u115 Z2857 115),(R u115 Z2857 115)⟩,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4584,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z942 u20 20) u51 51),(R Z5431 u96 96),(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨Z1921,Z6767,Z1921,Z1921⟩,⟨Z2914,(R Z7366 u44 44),Z2914,Z2914⟩⟩,⟨⟨Z265,(R Z4820 u76 76),Z265,Z265⟩,⟨(R u71 Z1158 71),Z5548,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2074,Z6856,Z2074,Z2074⟩,⟨Z3390,(R Z7733 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z415 65),Z4936,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u94 Z1474 94),Z5668,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6981,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3947⟩,⟨⟨Z657,Z5055,Z657,Z657⟩,⟨Z1753,Z5836,Z1753,Z1753⟩,⟨(R u115 Z2655 115),Z7155,(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z4245⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4691,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5461,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6800,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7503,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4841 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1207 u20 20),(R Z5590 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6872 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3489,(R (R Z7763 u28 28) u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u26 Z459 26),Z4977,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1558,Z5695,Z1558,Z1558⟩,⟨Z2430,(R Z7033 u44 44),Z2430,Z2430⟩,(R Z4012 u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z5237 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1791 u43 43) u51 51),Z5871,(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7184 u44 44),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4748 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1072,Z5488,Z1072,Z1072⟩,⟨(R u71 Z2007 71),Z6821,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7571,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4865 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),(R Z5613 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2186 u122 122),Z6892,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3611,(R Z7810 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u107 Z532 107),Z5000,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1605,Z5747,Z1605,Z1605⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z7062,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,Z4055⟩,⟨⟨(R u16 Z776 16),Z5262,(R u16 Z776 16),(R u16 Z776 16)⟩,⟨Z1837,(R Z6729 u116 116),Z1837,Z1837⟩,⟨Z2839,Z7258,Z2839,Z2839⟩,(R Z4431 u96 96)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4801 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u94 Z1110 94),(R Z5517 u96 96),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2047,(R Z6839 u28 28),Z2047,Z2047⟩,⟨Z3351,Z7637,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z341 7),(R Z4892 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1378,(R Z5641 u96 96),Z1378,Z1378⟩,⟨(R u107 Z2269 107),Z6920,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3690,(R (R Z7849 u44 44) u116 116),Z3690,Z3690⟩⟩,⟨⟨Z623,Z5032,Z623,Z623⟩,⟨Z1723,Z5784,Z1723,Z1723⟩,⟨(R u121 Z2550 121),Z7123,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4112⟩,⟨⟨(R u65 Z854 65),Z5296,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1874,Z6750,Z1874,Z1874⟩,⟨(R u115 Z2862 115),Z7320,(R u115 Z2862 115),(R u115 Z2862 115)⟩,Z4476⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4498,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),Z5310,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1895,Z6755,Z1895,Z1895⟩,⟨(R u115 Z2869 115),Z7336,(R u115 Z2869 115),(R u115 Z2869 115)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4807 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z5522,Z1129,Z1129⟩,⟨Z2058,(R (R Z6844 u28 28) u44 44),Z2058,Z2058⟩,⟨Z3359,Z7668,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z363 71),(R Z4902 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1391 u123 123),(R Z5651 u96 96),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u107 Z2276 107),(R Z6928 u44 44),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3793⟩,⟨⟨Z635,Z5038,Z635,Z635⟩,⟨Z1731,Z5819,Z1731,Z1731⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7135 u28 28) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4203 u96 96)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4646,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u115 Z958 115),(R Z5441 u96 96),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1928,Z6772,Z1928,Z1928⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7373 u44 44),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z271,(R (R Z4826 u76 76) u96 96),Z271,Z271⟩,⟨(R u71 Z1169 71),Z5564,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2079,(R Z6861 u116 116),Z2079,Z2079⟩,⟨Z3428,(R (R Z7739 u28 28) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z427 65),Z4959,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1485,Z5681,Z1485,Z1485⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6995 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u94 Z695 94),Z5214,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1758,Z5842,Z1758,Z1758⟩,⟨(R (R (R u115 Z2664 115) u116 116) u123 123),(R Z7163 u44 44),(R (R (R u115 Z2664 115) u116 116) u123 123),(R (R (R u115 Z2664 115) u116 116) u123 123)⟩,Z4321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4724,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,Z5467,Z1023,Z1023⟩,⟨Z1977,(R Z6808 u28 28),Z1977,Z1977⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),Z7516,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4847 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1227 84),(R Z5596 u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2145,(R (R Z6879 u44 44) u116 116),Z2145,Z2145⟩,⟨Z3503,(R Z7778 u44 44),Z3503,Z3503⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4985 u96 96),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1591,Z5704,Z1591,Z1591⟩,⟨Z2435,Z7046,Z2435,Z2435⟩,(R Z4024 u76 76)⟩,⟨⟨(R u71 Z748 71),(R Z5245 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u115 (R u107 Z1808 107) 115),Z6717,(R u115 (R u107 Z1808 107) 115),(R u115 (R u107 Z1808 107) 115)⟩,⟨Z2761,Z7231,Z2761,Z2761⟩,Z4400⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4771 u76 76) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,Z5498,Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z6827 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7605,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4879 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z5626 u96 96),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨(R u107 Z2219 107),(R Z6897 u44 44),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3645,(R Z7823 u44 44),Z3645,Z3645⟩⟩,⟨⟨Z548,Z5009,Z548,Z548⟩,⟨(R u1 Z1672 1),Z5765,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2505 u80 80) u128 128),Z7087,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,(R Z4071 u96 96)⟩,⟨⟨Z811,Z5273,Z811,Z811⟩,⟨Z1851,Z6737,Z1851,Z1851⟩,⟨(R Z2850 u51 51),(R Z7270 u116 116),(R Z2850 u51 51),(R Z2850 u51 51)⟩,(R Z4447 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4509,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z903 84),Z5421,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1902,Z6759,Z1902,Z1902⟩,⟨Z2885,Z7340,Z2885,Z2885⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4812 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z5528,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2064,Z6848,Z2064,Z2064⟩,⟨Z3376,(R (R Z7683 u44 44) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z370 71),Z4925,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5657,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2285,(R Z6955 u44 44),Z2285,Z2285⟩,Z3823⟩,⟨⟨Z646,Z5043,Z646,Z646⟩,⟨Z1743,Z5824,Z1743,Z1743⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7146,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4662,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1001 84),Z5447,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6776,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),(R Z7379 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z291,(R (R Z4832 u76 76) u96 96),Z291,Z291⟩,⟨(R u71 Z1175 71),Z5575,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R Z6865 u44 44),Z2083,Z2083⟩,⟨Z3445,(R (R Z7750 u28 28) u44 44),Z3445,Z3445⟩⟩,⟨⟨Z436,Z4964,Z436,Z436⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5686,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2401,Z7017,Z2401,Z2401⟩,(R (R Z3998 u76 76) u96 96)⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z5220,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1762,Z5852,Z1762,Z1762⟩,⟨Z2680,(R (R Z7168 u44 44) u116 116),Z2680,Z2680⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4737 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,Z5472,Z1044,Z1044⟩,⟨(R u7 Z1987 7),Z6812,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R Z7523 u28 28),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4853 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5604 u96 96),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z6884,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3519,Z7798,Z3519,Z3519⟩⟩,⟨⟨Z493,(R Z4990 u96 96),Z493,Z493⟩,⟨Z1597,Z5713,Z1597,Z1597⟩,⟨(R u107 Z2440 107),Z7050,(R u107 Z2440 107),(R u107 Z2440 107)⟩,(R Z4038 u76 76)⟩,⟨⟨(R u16 Z759 16),Z5250,(R u16 Z759 16),(R u16 Z759 16)⟩,⟨Z1822,Z6722,Z1822,Z1822⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7248 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4415⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4776 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5507,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2023 71),Z6831,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3319,Z7612,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z333 71),(R Z4883 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5631 u96 96),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u107 Z2226 107),Z6901,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3661,(R Z7829 u44 44),Z3661,Z3661⟩⟩,⟨⟨Z602,Z5015,Z602,Z602⟩,⟨(R u65 Z1695 65),Z5772,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u115 Z2535 115) 121),(R Z7093 u116 116),(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,Z4084⟩,⟨⟨(R u65 Z840 65),Z5286,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1859,Z6741,Z1859,Z1859⟩,⟨Z2854,(R Z7276 u116 116),Z2854,Z2854⟩,(R Z4464 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4548,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z928,Z5428,Z928,Z928⟩,⟨Z1914,Z6763,Z1914,Z1914⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7357 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z247,(R Z4816 u76 76),Z247,Z247⟩,⟨(R u7 Z1146 7),Z5539,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,(R Z6852 u44 44),Z2071,Z2071⟩,⟨Z3385,(R Z7710 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z392 1),Z4931,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5664,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6975,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3866⟩,⟨⟨Z652,Z5052,Z652,Z652⟩,⟨Z1750,Z5833,Z1750,Z1750⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7152,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z4231⟩⟩,⟨⟨⟨Z35,Z4670,Z35,Z35⟩,⟨(R u84 Z1008 84),Z5452,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1954,(R Z6796 u28 28),Z1954,Z1954⟩,⟨(R u121 Z2961 121),(R Z7394 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z297,(R (R Z4837 u76 76) u96 96),Z297,Z297⟩,⟨Z1202,Z5586,Z1202,Z1202⟩,⟨(R u121 Z2115 121),Z6869,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3470,(R (R Z7759 u28 28) u44 44),Z3470,Z3470⟩⟩,⟨⟨(R u26 Z452 26),Z4969,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1553,Z5691,Z1553,Z1553⟩,⟨(R Z2423 u43 43),(R Z7027 u44 44),(R Z2423 u43 43),(R Z2423 u43 43)⟩,(R Z4006 u76 76)⟩,⟨⟨(R u7 Z719 7),Z5233,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1788 u51 51),Z5860,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R (R Z2691 u20 20) u51 51),(R Z7178 u28 28),(R (R Z2691 u20 20) u51 51),(R (R Z2691 u20 20) u51 51)⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4743 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1060,Z5485,Z1060,Z1060⟩,⟨(R u7 Z1995 7),Z6818,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3211,(R Z7548 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z320 71),(R Z4861 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),(R Z5609 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2177,Z6889,Z2177,Z2177⟩,⟨Z3546,Z7803,Z3546,Z3546⟩⟩,⟨⟨(R Z515 u43 43),Z4996,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1602 u96 96),Z5732,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2451,Z7059,Z2451,Z2451⟩,(R Z4044 u76 76)⟩,⟨⟨(R u16 Z771 16),Z5256,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1830,Z6726,Z1830,Z1830⟩,⟨Z2827,(R (R Z7253 u28 28) u44 44),Z2827,Z2827⟩,(R Z4422 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4783 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u94 Z1104 94),(R Z5513 u96 96),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2041,Z6836,Z2041,Z2041⟩,⟨Z3326,Z7617,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z338 7),(R Z4888 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,(R Z5637 u96 96),Z1372,Z1372⟩,⟨(R (R u107 Z2239 107) u123 123),(R Z6913 u44 44),(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,⟨Z3668,(R (R Z7838 u44 44) u116 116),Z3668,Z3668⟩⟩,⟨⟨Z618,Z5020,Z618,Z618⟩,⟨Z1712,Z5777,Z1712,Z1712⟩,⟨(R u121 (R u115 Z2544 115) 121),(R Z7105 u116 116),(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,Z4100⟩,⟨⟨(R u65 Z849 65),Z5291,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1868 u116 116),Z6745,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u115 Z2858 115),Z7313,(R u115 Z2858 115),(R u115 Z2858 115)⟩,Z4473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4625,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z943 u51 51),(R Z5433 u96 96),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1922,Z6768,Z1922,Z1922⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7367,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z267,(R Z4822 u76 76),Z267,Z267⟩,⟨(R u71 Z1161 71),Z5549,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2075,Z6857,Z2075,Z2075⟩,⟨Z3422,(R Z7734 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z418 65),Z4952,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1475 94),Z5669,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2332,Z6983,Z2332,Z2332⟩,Z3966⟩,⟨⟨(R u16 Z663 16),Z5056,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1754,Z5837,Z1754,Z1754⟩,⟨(R u115 Z2658 115),(R Z7156 u116 116),(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5462,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1973 u118 118),(R Z6802 u44 44),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3019 57),Z7506,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4842 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1209 84),(R Z5591 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6874 u44 44),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3491,(R (R (R Z7764 u28 28) u44 44) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z473,Z4978,Z473,Z473⟩,⟨Z1560,Z5696,Z1560,Z1560⟩,⟨Z2431,Z7037,Z2431,Z2431⟩,(R Z4018 u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z5239 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u115 Z1794 115),Z5872,(R u115 Z1794 115),(R u115 Z1794 115)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7185,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4371 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4749 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1073,Z5491,Z1073,Z1073⟩,⟨(R u71 Z2010 71),Z6822,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7588 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4866 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),(R Z5614 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6893,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3613,(R (R Z7813 u44 44) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u107 Z535 107),Z5001,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u16 Z1614 16),Z5748,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2485,Z7063,Z2485,Z2485⟩,Z4056⟩,⟨⟨(R u16 Z777 16),Z5265,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1845,Z6730,Z1845,Z1845⟩,⟨Z2840,(R Z7261 u44 44),Z2840,Z2840⟩,(R Z4432 u96 96)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4802 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1114,(R Z5518 u96 96),Z1114,Z1114⟩,⟨Z2048,(R Z6840 u28 28),Z2048,Z2048⟩,⟨Z3352,(R Z7639 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4893 u76 76),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1379,(R Z5642 u96 96),Z1379,Z1379⟩,⟨(R u107 Z2270 107),Z6923,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3691,(R (R Z7851 u44 44) u116 116),Z3691,Z3691⟩⟩,⟨⟨Z625,Z5033,Z625,Z625⟩,⟨Z1724,Z5786,Z1724,Z1724⟩,⟨(R u121 Z2551 121),(R Z7124 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4115⟩,⟨⟨(R u65 Z856 65),Z5297,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,Z6751,Z1876,Z1876⟩,⟨(R u115 Z2863 115),Z7325,(R u115 Z2863 115),(R u115 Z2863 115)⟩,Z4484⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4504,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),Z5311,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1897,Z6756,Z1897,Z1897⟩,⟨Z2875,Z7337,Z2875,Z2875⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4809 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z5524,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2059,(R Z6845 u28 28),Z2059,Z2059⟩,⟨Z3372,(R Z7669 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z364 71),(R Z4903 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1392 u123 123),(R Z5652 u96 96),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2279,(R Z6930 u116 116),Z2279,Z2279⟩,Z3799⟩,⟨⟨Z637,Z5039,Z637,Z637⟩,⟨Z1735,Z5820,Z1735,Z1735⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7140,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4204 u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4648,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z997 84),Z5443,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1931,Z6773,Z1931,Z1931⟩,⟨(R u57 Z2939 57),(R Z7375 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z286,(R (R Z4828 u76 76) u96 96),Z286,Z286⟩,⟨(R u71 Z1171 71),Z5566,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2080,Z6862,Z2080,Z2080⟩,⟨Z3430,(R Z7741 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z428 65),Z4960,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1487,Z5683,Z1487,Z1487⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6997 u28 28) u44 44),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R Z3991 u76 76)⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z5215,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1759,Z5848,Z1759,Z1759⟩,⟨(R (R u115 Z2665 115) u123 123),Z7164,(R (R u115 Z2665 115) u123 123),(R (R u115 Z2665 115) u123 123)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4732,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,Z5469,Z1032,Z1032⟩,⟨(R u7 Z1981 7),Z6809,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7518 u44 44),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4848 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1232 u96 96),(R Z5597 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z6880 u44 44),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3505,Z7786,Z3505,Z3505⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4987 u96 96),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1592,Z5705,Z1592,Z1592⟩,⟨Z2437,Z7047,Z2437,Z2437⟩,(R Z4026 u76 76)⟩,⟨⟨(R u71 Z749 71),(R Z5246 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,Z6719,Z1818,Z1818⟩,⟨Z2764,(R Z7236 u116 116),Z2764,Z2764⟩,Z4410⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4772 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z5503,Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z6828,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z7607,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4880 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R Z5628 u96 96),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2220 107),Z6898,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3647,(R Z7825 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u16 Z551 16),Z5010,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u65 Z1689 65),Z5766,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z7089,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,(R Z4072 u96 96)⟩,⟨⟨(R u1 Z814 1),Z5275,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1853,(R Z6738 u28 28),Z1853,Z1853⟩,⟨(R Z2851 u51 51),Z7273,(R Z2851 u51 51),(R Z2851 u51 51)⟩,(R Z4458 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4510,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),Z5423,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1903,(R Z6760 u44 44),Z1903,Z1903⟩,⟨Z2888,Z7347,Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4813 u76 76) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),Z5529,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2067,Z6849,Z2067,Z2067⟩,⟨Z3378,Z7704,Z3378,Z3378⟩⟩,⟨⟨(R Z386 u80 80),Z4926,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1447,Z5659,Z1447,Z1447⟩,⟨(R Z2294 u76 76),Z6964,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3824⟩,⟨⟨Z647,Z5044,Z647,Z647⟩,⟨Z1744,Z5825,Z1744,Z1744⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7147,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1002 84),Z5448,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6777 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),(R Z7384 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z294,(R (R Z4834 u76 76) u96 96),Z294,Z294⟩,⟨Z1182,Z5582,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6866,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3446,(R (R Z7752 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z440,Z4965,Z440,Z440⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5687,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2404,(R Z7020 u116 116),Z2404,Z2404⟩,(R (R Z4000 u76 76) u96 96)⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z5221,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1763,Z5857,Z1763,Z1763⟩,⟨Z2683,(R Z7169 u44 44),Z2683,Z2683⟩,Z4343⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4738 u76 76) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,Z5481,Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z6814 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R Z7526 u28 28),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4856 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5605 u96 96),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2164,Z6885,Z2164,Z2164⟩,⟨Z3521,(R Z7799 u44 44),Z3521,Z3521⟩⟩,⟨⟨Z496,Z4992,Z496,Z496⟩,⟨Z1598,Z5714,Z1598,Z1598⟩,⟨Z2443,(R Z7051 u116 116),Z2443,Z2443⟩,(R Z4040 u76 76)⟩,⟨⟨(R u16 Z761 16),Z5251,(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1824,Z6723,Z1824,Z1824⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7250 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4416⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4777 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5508,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2030,Z6832,Z2030,Z2030⟩,⟨Z3321,Z7613,Z3321,Z3321⟩⟩,⟨⟨Z334,(R Z4885 u76 76),Z334,Z334⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5632 u96 96),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u107 Z2233 107),Z6905,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3663,(R Z7830 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z605,Z5017,Z605,Z605⟩,⟨(R u65 Z1698 65),Z5773,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2538 121),Z7096,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4094⟩,⟨⟨(R u65 Z843 65),Z5288,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1862,Z6742,Z1862,Z1862⟩,⟨Z2855,(R Z7285 u116 116),Z2855,Z2855⟩,(R Z4466 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4562,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z938 u20 20),Z5429,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1919,Z6765,Z1919,Z1919⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7358 u28 28) u44 44),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z261,(R Z4818 u76 76),Z261,Z261⟩,⟨(R u7 Z1148 7),Z5543,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2072,Z6853,Z2072,Z2072⟩,⟨Z3386,(R Z7714 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z398 1),Z4933,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5665,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6976,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3868⟩,⟨⟨(R u16 Z653 16),Z5053,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1751,Z5834,Z1751,Z1751⟩,⟨(R u115 Z2651 115),Z7153,(R u115 Z2651 115),(R u115 Z2651 115)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4671,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1010 84),Z5453,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1957,Z6797,Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z7494,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z298,(R Z4838 u76 76),Z298,Z298⟩,⟨(R Z1203 u20 20),(R Z5587 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2117 121),(R Z6870 u44 44),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3471,(R Z7760 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z453,Z4971,Z453,Z453⟩,⟨Z1554,Z5692,Z1554,Z1554⟩,⟨(R Z2427 u43 43),(R Z7031 u44 44),(R Z2427 u43 43),(R Z2427 u43 43)⟩,(R Z4008 u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z5235 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1789 u43 43) u51 51),Z5862,(R (R Z1789 u43 43) u51 51),(R (R Z1789 u43 43) u51 51)⟩,⟨Z2719,Z7179,Z2719,Z2719⟩,Z4359⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4744 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1067,Z5486,Z1067,Z1067⟩,⟨(R u7 Z1996 7),(R Z6819 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3231,(R (R Z7562 u44 44) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z321 71),(R Z4862 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R Z5610 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6890,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3547,(R Z7806 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R Z518 u43 43),Z4998,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1603 u96 96),Z5734,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2454,Z7060,Z2454,Z2454⟩,(R Z4046 u76 76)⟩,⟨⟨(R u16 Z774 16),Z5257,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1831,(R Z6727 u44 44),Z1831,Z1831⟩,⟨Z2828,(R Z7254 u28 28),Z2828,Z2828⟩,(R Z4424 u96 96)⟩⟩,⟨⟨⟨Z163,(R Z4799 u76 76),Z163,Z163⟩,⟨Z1105,(R Z5514 u96 96),Z1105,Z1105⟩,⟨Z2042,(R Z6837 u116 116),Z2042,Z2042⟩,⟨Z3327,(R (R Z7628 u44 44) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4890 u76 76),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1373,(R Z5639 u96 96),Z1373,Z1373⟩,⟨(R (R u107 Z2240 107) u123 123),(R Z6915 u116 116),(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,⟨Z3670,(R (R Z7844 u44 44) u116 116),Z3670,Z3670⟩⟩,⟨⟨Z620,Z5029,Z620,Z620⟩,⟨Z1713,Z5778,Z1713,Z1713⟩,⟨(R u121 (R u115 Z2547 115) 121),Z7113,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z4107⟩,⟨⟨(R u65 Z851 65),Z5292,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1869 u116 116),(R Z6746 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2859,Z7314,Z2859,Z2859⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4626,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u115 (R u84 Z947 84) 115),(R Z5435 u96 96),(R u115 (R u84 Z947 84) 115),(R u115 (R u84 Z947 84) 115)⟩,⟨Z1923,(R Z6769 u28 28),Z1923,Z1923⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7369,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z268,(R Z4823 u76 76),Z268,Z268⟩,⟨(R u71 Z1163 71),Z5550,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2076,Z6858,Z2076,Z2076⟩,⟨Z3424,(R Z7735 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z421 65),Z4954,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u94 Z1476 94),Z5670,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2334,(R Z6988 u44 44),Z2334,Z2334⟩,(R Z3974 u76 76)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5210,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1755,Z5839,Z1755,Z1755⟩,⟨(R (R (R u115 Z2660 115) u116 116) u123 123),Z7158,(R (R (R u115 Z2660 115) u116 116) u123 123),(R (R (R u115 Z2660 115) u116 116) u123 123)⟩,Z4315⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4712,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5463,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6803,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3022 57),(R Z7508 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4843 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1215 84),(R Z5592 u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6875,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3498,Z7769,Z3498,Z3498⟩⟩,⟨⟨Z484,(R Z4979 u96 96),Z484,Z484⟩,⟨Z1563,Z5697,Z1563,Z1563⟩,⟨(R u107 Z2432 107),Z7041,(R u107 Z2432 107),(R u107 Z2432 107)⟩,(R Z4020 u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z5240 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u115 Z1797 115),Z6713,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7205 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4374⟩⟩,⟨⟨⟨Z87,(R Z4750 u76 76),Z87,Z87⟩,⟨Z1074,Z5492,Z1074,Z1074⟩,⟨(R u71 Z2012 71),Z6823,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7591 u28 28),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4867 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1282 u90 90),(R Z5615 u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6894,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3635,(R Z7814 u44 44),Z3635,Z3635⟩⟩,⟨⟨(R u107 Z538 107),Z5005,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5750,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7064 u44 44),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z4063⟩,⟨⟨(R u16 Z779 16),Z5266,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1846,Z6731,Z1846,Z1846⟩,⟨(R Z2847 u51 51),Z7262,(R Z2847 u51 51),(R Z2847 u51 51)⟩,(R Z4438 u96 96)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4803 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u94 Z1116 94),(R Z5519 u96 96),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2052,(R Z6841 u28 28),Z2052,Z2052⟩,⟨Z3353,(R (R Z7648 u28 28) u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4899 u76 76),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1384,(R Z5648 u96 96),Z1384,Z1384⟩,⟨(R u107 Z2271 107),Z6924,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3696⟩,⟨⟨Z626,Z5034,Z626,Z626⟩,⟨Z1726,Z5787,Z1726,Z1726⟩,⟨Z2560,(R Z7126 u116 116),Z2560,Z2560⟩,Z4116⟩,⟨⟨Z859,Z5301,Z859,Z859⟩,⟨Z1879,Z6752,Z1879,Z1879⟩,⟨Z2865,(R Z7328 u44 44),Z2865,Z2865⟩,Z4486⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29169 ok29169)
