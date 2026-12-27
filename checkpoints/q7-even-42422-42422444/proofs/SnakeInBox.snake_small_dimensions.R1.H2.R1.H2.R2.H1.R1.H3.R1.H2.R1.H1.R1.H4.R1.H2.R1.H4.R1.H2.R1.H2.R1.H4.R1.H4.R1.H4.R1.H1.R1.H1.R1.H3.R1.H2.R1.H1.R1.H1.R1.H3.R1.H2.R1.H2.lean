import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s30848 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900803497418096664) (lf 57349) (lf 57349)) (node (lf 10625756967207314882576) (lf 123156845821980) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 48933703852101) (lf 13691781184) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040902862) (lf 91268592222216) (lf 16040902862) (lf 16040902862))) (node (node (lf 10268844169) (lf 12080734260) (lf 10268844169) (lf 10268844169)) (node (lf 783720904639398026) (lf 1117012562409111580) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436416017) (lf 963886876946251860) (lf 5436416017) (lf 5436416017)) (node (lf 1810621) (lf 93468420816916) (lf 1810621) (lf 1810621))) (node (node (lf 1812127763) (lf 1671179) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 8043681235024925491252) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 137998105100300) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211553) (lf 130852890460196) (lf 3211553) (lf 3211553))) (node (node (lf 48929945329673) (lf 112161730002968) (lf 48929945329673) (lf 48929945329673)) (node (lf 864796144299327662) (lf 981884782781349942) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510338137) (lf 1130514568553513002) (lf 6510338137) (lf 6510338137)) (node (lf 3391829) (lf 936856480538820676) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204359) (lf 98965106622492) (lf 1204359) (lf 1204359)) (node (lf 1315079680977813508) (lf 900819985864507420) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1044949476249731208) (lf 9150593972437638709312) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 974899) (lf 882780299661443080) (lf 974899) (lf 974899))) (node (node (lf 1206973497100812292) (lf 1008906381418037302) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 846771849111306380) (lf 864793394579767354) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107619411) (lf 9150593984532266614870) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 81369766608916) (lf 3227907) (lf 3227907))) (node (node (lf 29139004497941) (lf 981902375571374166) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512780695877238806) (lf 9150548929844295155764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 1130500273559961622) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 8781532975879558823974) (lf 3195179) (lf 3195179))) (node (node (lf 50031738707987) (lf 7084387477402337886232) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033730115) (lf 8486367067296275890234) (lf 5033730115) (lf 5033730115)) (node (lf 1859747) (lf 2056262) (lf 1859747) (lf 1859747)) (lf 3211615))) (node (node (node (lf 4630618117) (lf 123154631229468) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 102263037575196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121509793849541) (lf 8265105225299742343240) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523817079) (lf 84671790792716) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695889) (lf 12483387450) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 14228488276) (lf 16040468655) (lf 16040468655)) (node (lf 1531270608053633044) (lf 136354475212896) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195149) (lf 122055857782806) (lf 3195149) (lf 3195149))) (node (node (lf 954862087250813074) (lf 119856096591962) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105016045559963) (lf 8264979114614571089974) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956382669815962) (lf 1130511268944838682) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3424567) (lf 8781505959779352690736) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 109961363914776) (lf 1302559) (lf 1302559)) (node (lf 13490495683) (lf 8265096210403906191418) (lf 13490495683) (lf 13490495683)) (node (lf 61029808136231) (lf 1130517868833275972) (lf 61029808136231) (lf 61029808136231)) (lf 3424627))) (node (node (node (lf 73735) (lf 136350985707640) (lf 73735) (lf 73735)) (node (lf 15637815461) (lf 109959619084316) (lf 15637815461) (lf 15637815461)) (node (lf 6375989323) (lf 116561923784788) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 855760900920426508) (lf 2039929) (lf 2039929))) (node (node (lf 139273) (lf 1116998270033264704) (lf 139273) (lf 139273)) (node (lf 864788446912544912) (lf 918836590645035060) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151126) (lf 137997836664840) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211543) (lf 104463939911706) (lf 3211543) (lf 3211543))) (node (node (lf 118209782145171) (lf 1138814) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 963882482657837110) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 1130500274633703462) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342661) (lf 14898937926) (lf 3342661) (lf 3342661))) (node (node (lf 14966841503) (lf 963853891597418520) (lf 14966841503) (lf 14966841503)) (node (lf 56630687883331) (lf 1035930177333149754) (lf 56630687883331) (lf 56630687883331)) (node (lf 16712016103) (lf 1130534362313244752) (lf 16712016103) (lf 16712016103)) (lf 3473791)))) (node (node (node (node (lf 548869) (lf 963853892201398296) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 864790088797028380) (lf 2885984291) (lf 2885984291)) (node (lf 57730333810761) (lf 8265096213702441074752) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407076245678) (lf 792708307113869320) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1138699) (lf 98965375664180) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 123153758814236) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556937) (lf 981901275455766612) (lf 123709085556937) (lf 123709085556937)) (node (lf 1720444884563640414) (lf 104463537258516) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14161191059) (lf 13691314302) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 9150485879449511854132) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769429) (lf 1130534357749841932) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178789) (lf 93469628776486) (lf 3178789) (lf 3178789))) (node (node (lf 84122707067016) (lf 7084360455804573614104) (lf 84122707067016) (lf 84122707067016)) (node (lf 860289795624386718) (lf 1008906380545622070) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025212113) (lf 1130531061228175402) (lf 123710025212113) (lf 123710025212113)) (node (lf 3359063) (lf 1044949469739221062) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 100059182235659) (lf 1335435) (lf 1335435)) (node (lf 12148056227) (lf 1035927976698888220) (lf 12148056227) (lf 12148056227)) (node (lf 1486237360290619402) (lf 136352327729216) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2056439) (lf 1044909887320539144) (lf 2056439) (lf 2056439))) (node (node (lf 774698310208405636) (lf 100064014286859) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719399) (lf 1008911881190768704) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 136353804124246) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 999880487445659668) (lf 3449251) (lf 3449251))) (node (node (lf 46732801187861) (lf 14362001419) (lf 46732801187861) (lf 46732801187861)) (node (lf 855784546461073558) (lf 981883683269722164) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1558297154224275482) (lf 137998776188950) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178801) (lf 999890383050309670) (lf 3178801) (lf 3178801))) (node (node (lf 120409073901723) (lf 9150422813661565763608) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624713411) (lf 7822320309438543102010) (lf 13624713411) (lf 13624713411)) (node (lf 15638225061) (lf 16846143582) (lf 15638225061) (lf 15638225061)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 136348502523932) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 963875879145439260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793800333) (lf 8265123239698251857992) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800679) (lf 693631314334793740) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302663) (lf 900825487650652224) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 15033794656) (lf 12819226791) (lf 12819226791)) (node (lf 120960574963908) (lf 15436071014) (lf 120960574963908) (lf 120960574963908)) (node (lf 3326221) (lf 999881586957287446) (lf 3326221) (lf 3326221))) (node (node (lf 1237015) (lf 15033524320) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 918839889314185270) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305045) (lf 1130525562596212762) (lf 15101305045) (lf 15101305045)) (node (lf 3440955) (lf 909823887658270768) (lf 3440955) (lf 3440955))) (node (node (lf 778271) (lf 1008918476918358040) (lf 778271) (lf 778271)) (node (lf 117111747322053) (lf 8043744288718243676218) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407277777063) (lf 138002265882694) (lf 131407277777063) (lf 131407277777063)) (lf 3424633))) (node (node (node (lf 1122439) (lf 864790088797028363) (lf 1122439) (lf 1122439)) (node (lf 127555161342116) (lf 1671196) (lf 127555161342116) (lf 127555161342116)) (node (lf 7449862223) (lf 1117012568046501978) (lf 7449862223) (lf 7449862223)) (node (lf 206716307046488) (lf 82473304375316) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 663569) (lf 112163608911944) (lf 663569) (lf 663569)) (node (lf 3557187619) (lf 9150422829054728552500) (lf 3557187619) (lf 3557187619)) (node (lf 122060220809366) (lf 1130525561388253192) (lf 122060220809366) (lf 122060220809366)) (node (lf 3326231) (lf 855768597501820954) (lf 3326231) (lf 3326231))) (node (node (lf 7896026202252887867526) (lf 810731499300290584) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 69823350956087) (lf 8265096208204882935862) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195727) (lf 137999849930790) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260743) (lf 122059750096976) (lf 3260743) (lf 3260743))) (node (node (lf 4362330137) (lf 8486511163792654336024) (lf 4362330137) (lf 4362330137)) (node (lf 98531217821735768159698950) (lf 918844288031850560) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016103) (lf 1130534363923857512) (lf 16712016103) (lf 16712016103)) (lf 9328361479)))) (node (node (node (node (lf 548899) (lf 1008889888743620632) (lf 548899) (lf 548899)) (node (lf 6644129827) (lf 981883680853491740) (lf 6644129827) (lf 6644129827)) (node (lf 128107132035269) (lf 117660629778496) (lf 128107132035269) (lf 128107132035269)) (node (lf 909361) (lf 114358336749576) (lf 909361) (lf 909361))) (node (node (lf 614411) (lf 900819990360948790) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 1032220) (lf 95119232770189) (lf 95119232770189)) (node (lf 8265082710607389065360) (lf 126458065109076) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249018081) (lf 114359142055956) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013756563) (lf 1008922873824018516) (lf 12013756563) (lf 12013756563)) (node (lf 103366241173652) (lf 1117004869854494772) (lf 103366241173652) (lf 103366241173652)) (node (lf 66526426865689) (lf 1130507970007253012) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326245) (lf 11140644902) (lf 3326245) (lf 3326245))) (node (node (lf 10268885128) (lf 98966247473176) (lf 10268885128) (lf 10268885128)) (node (lf 106115624304816) (lf 12214845494) (lf 106115624304816) (lf 106115624304816)) (node (lf 140752589668572) (lf 138000521019440) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227993) (lf 1071984262045827142) (lf 3227993) (lf 3227993)))) (node (node (node (lf 7158066364012550996100) (lf 105562444922908) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1482917) (lf 864793387331960860) (lf 1482917) (lf 1482917)) (node (lf 120410282221763) (lf 13691846728) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056419) (lf 999873890375893000) (lf 2056419) (lf 2056419))) (node (node (lf 385041) (lf 963872583899070522) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 954873083708735560) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 123159932829786) (lf 14698569923) (lf 14698569923)) (node (lf 3383707) (lf 693636810684973078) (lf 3383707) (lf 3383707))) (node (node (lf 117108257235091) (lf 117656200593419) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220062870) (lf 136351522422836) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610379350171) (lf 1130525562327777302) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309873) (lf 130853293113386) (lf 3309873) (lf 3309873))) (node (node (lf 981886983952621706) (lf 7896071238244798824472) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1017928978064244931) (lf 109963645616186) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15571108004) (lf 138001460543550) (lf 15571108004) (lf 15571108004)) (lf 3424615))) (node (node (node (lf 10000375941) (lf 9329164316) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 12885426204) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990904631520952460) (lf 126457259802696) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986667575) (lf 93467883945996) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695903) (lf 981890281211904064) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 7084369478396991160372) (lf 1450033) (lf 1450033)) (node (lf 120960574849172) (lf 1130485978969063432) (lf 120960574849172) (lf 120960574849172)) (node (lf 3260687) (lf 738675007189975066) (lf 3260687) (lf 3260687))) (node (node (lf 84023517546404981246148614) (lf 15435874315) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224218816401005428890) (lf 8265006136212335362102) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034775) (lf 1130500274499485732) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 12751405118) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 8043735262827291246616) (lf 4228112407) (lf 4228112407)) (node (lf 14295867589) (lf 8265123232001670463546) (lf 14295867589) (lf 14295867589)) (node (lf 1108013067185963174) (lf 138004279394374) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3539321))) (node (node (node (lf 9739988966106397196292) (lf 963869285364187188) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 1008922871206674460) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 123158993551456) (lf 14966972619) (lf 14966972619)) (node (lf 17181909224) (lf 84672327663636) (lf 17181909224) (lf 17181909224))) (node (node (lf 14026940557) (lf 13422911560) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 7822284277342989189172) (lf 12550840499) (lf 12550840499)) (node (lf 1108007568553951382) (lf 1130488178260787212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244315) (lf 909811792090808346) (lf 3244315) (lf 3244315))) (node (node (lf 1677910037) (lf 954846689523630104) (lf 1677910037) (lf 1677910037)) (node (lf 34638576148511) (lf 8043744286519220420662) (lf 34638576148511) (lf 34638576148511)) (node (lf 1008928926708973774) (lf 1130525563401519142) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195211) (lf 15570108504) (lf 3195211) (lf 3195211))) (node (node (lf 4362313745) (lf 126454038577176) (lf 4362313745) (lf 4362313745)) (node (lf 57729259987013) (lf 8265042170506912530496) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908937) (lf 666607516339306504) (lf 1908937) (lf 1908937)) (lf 810731504870522904)))) (node (node (node (node (lf 1204357) (lf 83571944439832) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 1116991671687872540) (lf 12013887651) (lf 12013887651)) (node (lf 127557309112516) (lf 9150566950839874437184) (lf 127557309112516) (lf 127557309112516)) (node (lf 860241) (lf 130851011411976) (lf 860241) (lf 860241))) (node (node (lf 1663115) (lf 963870384875814966) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 981883686356729908) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229187940496) (lf 1117009264277127252) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3162371) (lf 8781505944386189901844) (lf 3162371) (lf 3162371))) (node (node (lf 15944596496403) (lf 1117009264881107028) (lf 15944596496403) (lf 15944596496403)) (node (lf 1499191) (lf 116560312827956) (lf 1499191) (lf 1499191)) (node (lf 66526426767385) (lf 1130488178931875862) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260711) (lf 122056931524646) (lf 3260711) (lf 3260711))) (node (node (lf 32437539397651) (lf 7084369463003828371480) (lf 32437539397651) (lf 32437539397651)) (node (lf 140750441922736) (lf 7822284280641524072506) (lf 140750441922736) (lf 140750441922736)) (node (lf 1859683) (lf 1130525564072607792) (lf 1859683) (lf 1859683)) (node (lf 3440987) (lf 8781695128555888640080) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483101701) (lf 119852807454727) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 981886979388424220) (lf 11611185285) (lf 11611185285)) (node (lf 981896882577490058) (lf 8265096218100487585864) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859763) (lf 666609715362562060) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 1008908580441292858) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 123158993928288) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 1035947769519194202) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260681) (lf 104463671476246) (lf 3260681) (lf 3260681))) (node (node (lf 117110136316053) (lf 14630871130) (lf 117110136316053) (lf 117110136316053)) (node (lf 1414164371814629418) (lf 918836590779252790) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029675210) (lf 1130496975293464602) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506485) (lf 11811881008) (lf 3506485) (lf 3506485))) (node (node (lf 1946378253) (lf 864774699795087384) (lf 1946378253) (lf 1946378253)) (node (lf 11953868501719538221060) (lf 1008918479200059450) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 1130525565012131902) (lf 1892455) (lf 1892455)) (lf 3457393))) (node (node (node (lf 13221666949) (lf 123156845821963) (lf 13221666949) (lf 13221666949)) (node (lf 11879637129) (lf 981894675969933340) (lf 11879637129) (lf 11879637129)) (node (lf 5436465223) (lf 1117002667207360584) (lf 5436465223) (lf 5436465223)) (node (lf 16577781975) (lf 9395961868) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140957193) (lf 12886007872) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 9150404814656219037748) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 1130496974085505032) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195157) (lf 93468823470106) (lf 3195157) (lf 3195157))) (node (node (lf 118207768879251) (lf 16643981319) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685107373) (lf 7822320307239519846454) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701911) (lf 1130514568150859812) (lf 69825498701911) (lf 69825498701911)) (node (lf 3547567) (lf 13154058308) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 954846692342661144) (lf 12819095707) (lf 12819095707)) (node (lf 7822338331541218279556) (lf 123157785346106) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121032807) (lf 1130525565817438282) (lf 8121032807) (lf 8121032807)) (lf 3359103))) (node (node (node (lf 9740205143287027277830) (lf 1035926879402246196) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10994520702000933650442) (lf 14362001436) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1712209) (lf 1671294) (lf 1712209) (lf 1712209)) (node (lf 2056413) (lf 90169885884436) (lf 2056413) (lf 2056413))) (node (node (lf 936845489248239752) (lf 117661435486294) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282388643) (lf 105565196386356) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603545) (lf 1130500272888872972) (lf 48934106603545) (lf 48934106603545)) (node (lf 3440925) (lf 91270471270436) (lf 3440925) (lf 3440925))) (node (node (lf 5972893719) (lf 10200776728) (lf 5972893719) (lf 5972893719)) (node (lf 106115691405495) (lf 963870384271835190) (lf 106115691405495) (lf 106115691405495)) (node (lf 1008928926440472734) (lf 16845717546) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244369) (lf 130857453863016) (lf 3244369) (lf 3244369))) (node (node (lf 6510092313) (lf 105564659515420) (lf 6510092313) (lf 6510092313)) (node (lf 44535120453641) (lf 900825487046672448) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927727) (lf 675614716802023432) (lf 7449927727) (lf 7449927727)) (lf 837753102634795032))))) (node (node (node (node (node (lf 90117) (lf 112160387686424) (lf 90117) (lf 90117)) (node (lf 10625756967207314849808) (lf 1409052) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 44535120437257) (lf 1117004870659801152) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040902830) (lf 747672310840082440) (lf 16040902830) (lf 16040902830))) (node (node (lf 110511187435657) (lf 1116991672695062580) (lf 110511187435657) (lf 110511187435657)) (node (lf 837765199746654346) (lf 119855223881756) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12396644407632502259728) (lf 8265123246295321624660) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140754267373756) (lf 765693306419363860) (lf 140754267373756) (lf 140754267373756))) (node (node (lf 10134659219) (lf 1671307) (lf 10134659219) (lf 10134659219)) (node (lf 1387137825643986964) (lf 8265042163909842763828) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106505241) (lf 1130514566540247052) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244321) (lf 8781505953182282924068) (lf 3244321) (lf 3244321))) (node (node (lf 5972893705) (lf 981879286968041496) (lf 5972893705) (lf 5972893705)) (node (lf 864796144299327646) (lf 8486511180285328752694) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510338129) (lf 1130517867088445482) (lf 6510338129) (lf 6510338129)) (node (lf 3424597) (lf 999906875724726340) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335431) (lf 98965375057948) (lf 1335431) (lf 1335431)) (node (lf 160531180961796) (lf 954863182198259740) (lf 160531180961796) (lf 160531180961796)) (node (lf 1663051) (lf 1008911878103760960) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 8781532959386884407304) (lf 811059) (lf 811059))) (node (node (lf 1206980094371930122) (lf 12214951990) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 846773498580074636) (lf 900822191598796858) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430150867) (lf 126458199326806) (lf 14430150867) (lf 14430150867)) (node (lf 3252619) (lf 999880487445512212) (lf 3252619) (lf 3252619))) (node (node (lf 46731190542357) (lf 1008923973335646294) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841239) (lf 8265123228703135580212) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909905947) (lf 16845553686) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244331) (lf 91265371258918) (lf 3244331) (lf 3244331))) (node (node (lf 85231410240267290920763402) (lf 7822257240352062128152) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6644342851) (lf 105565599039546) (lf 6644342851) (lf 6644342851)) (node (lf 15504007363) (lf 16845979722) (lf 15504007363) (lf 15504007363)) (lf 3277151))) (node (node (node (lf 2483200005) (lf 229383) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 900825483422728220) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 117661166649416) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 7010456379322219577356) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302667) (lf 1116994971498381370) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 14362706006) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522401300) (lf 15033417824) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244301) (lf 127553416003606) (lf 3244301) (lf 3244301))) (node (node (lf 7822230218758660702340) (lf 1035951068658057312) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916399583387) (lf 8486340043499488362550) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305051) (lf 137999044624410) (lf 15101305051) (lf 15101305051)) (node (lf 3522871) (lf 882802289893998640) (lf 3522871) (lf 3522871))) (node (node (lf 253979) (lf 9150485864056349065240) (lf 253979) (lf 253979)) (node (lf 117111747289283) (lf 116560715481146) (lf 117111747289283) (lf 117111747289283)) (node (lf 65427854647335) (lf 138001863344196) (lf 65427854647335) (lf 65427854647335)) (lf 3252619))) (node (node (node (lf 188423) (lf 819754097288069172) (lf 188423) (lf 188423)) (node (lf 15637717129) (lf 116561923440668) (lf 15637717129) (lf 15637717129)) (node (lf 7449731147) (lf 981902380201885782) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264484952) (lf 8781505939988143390732) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 3288473609) (lf 105562176995392) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 7822257255745224917044) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 1130514566271811592) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227927) (lf 10335338522) (lf 3227927) (lf 3227927))) (node (node (lf 118209782210711) (lf 136348502573176) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356244535) (lf 981896881167351862) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658228184424664121374) (lf 16845684774) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162439) (lf 15972810822) (lf 3162439) (lf 3162439))) (node (node (lf 999903581552459926) (lf 8265123213309972791320) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98530627489893313900199942) (lf 136351925076026) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257865) (lf 138004682096728) (lf 15638257865) (lf 15638257865)) (lf 3506559)))) (node (node (node (node (lf 548875) (lf 981868290710913048) (lf 548875) (lf 548875)) (node (lf 6644080675) (lf 900818886352863260) (lf 6644080675) (lf 6644080675)) (node (lf 48933703852041) (lf 116561118134336) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407076245678) (lf 104462731952136) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 106507) (lf 864791193073483830) (lf 106507) (lf 106507)) (node (lf 103915728511147) (lf 15435874332) (lf 103915728511147) (lf 103915728511147)) (node (lf 123709085556881) (lf 123159530176596) (lf 123709085556881) (lf 123709085556881)) (node (lf 1720444884563640382) (lf 107762072190996) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10403111059) (lf 13691347070) (lf 10403111059) (lf 10403111059)) (node (lf 169328347742228) (lf 981896881033134132) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332287332377) (lf 1130488178797658132) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195173) (lf 96768163708966) (lf 3195173) (lf 3195173))) (node (node (lf 84122707067016) (lf 7822230218754297856024) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581121) (lf 126456051843126) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 1130534359763107882) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424599) (lf 122052099637318) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 100064886702108) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 12214255644) (lf 12148121765) (lf 12148121765)) (node (lf 12175256455500754599946) (lf 12885934144) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023651) (lf 1071931485487415304) (lf 2023651) (lf 2023651))) (node (node (lf 918813498284261508) (lf 100064887291958) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228259887) (lf 12886310976) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 14362329174) (lf 14698602707) (lf 14698602707)) (node (lf 3482023) (lf 1044916484390453268) (lf 3482023) (lf 3482023))) (node (node (lf 46732801122309) (lf 14362435670) (lf 46732801122309) (lf 46732801122309)) (node (lf 1107989974220161190) (lf 123157382692916) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1558297154224209946) (lf 1130514567211335702) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211569) (lf 792726997603581994) (lf 3211569) (lf 3211569))) (node (node (lf 120409073868947) (lf 837753102030815256) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 7896107285733515526202) (lf 14161584323) (lf 14161584323)) (node (lf 15235326117) (lf 16846225512) (lf 15235326117) (lf 15235326117)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 136348770959388) (lf 10000343173) (lf 10000343173)) (node (lf 12282290339) (lf 981890277923356700) (lf 12282290339) (lf 12282290339)) (node (lf 990906280989769924) (lf 123158724870216) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523800663) (lf 91268860657676) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433735) (lf 112163072041024) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 15436447846) (lf 16040452263) (lf 16040452263)) (node (lf 120960574963860) (lf 1117019159881777254) (lf 120960574963860) (lf 120960574963860)) (node (lf 3162383) (lf 8560289131788860375062) (lf 3162383) (lf 3162383))) (node (node (lf 47832447000599) (lf 1117015861950873696) (lf 47832447000599) (lf 47832447000599)) (node (lf 9224227824150620029098) (lf 7822284278442500816950) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305037) (lf 1130534358689366042) (lf 15101305037) (lf 15101305037)) (node (lf 3506491) (lf 1071953475720118320) (lf 3506491) (lf 3506491))) (node (node (lf 2080595991) (lf 13691453464) (lf 2080595991) (lf 2080595991)) (node (lf 13758963909) (lf 117660227125306) (lf 13758963909) (lf 13758963909)) (node (lf 1108016365787996386) (lf 138002668585030) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3449251))) (node (node (node (lf 1237127) (lf 900818890580885556) (lf 1237127) (lf 1237127)) (node (lf 1044931881714614408) (lf 136353133035548) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14027448523) (lf 119860458668122) (lf 14027448523) (lf 14027448523)) (node (lf 140754200477928) (lf 675621312663830548) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5436219409) (lf 963880280480464968) (lf 5436219409) (lf 5436219409)) (node (lf 3557187603) (lf 837768495193604148) (lf 3557187603) (lf 3557187603)) (node (lf 1108007568553951382) (lf 1130534357481406472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3490073) (lf 8191210137324945391642) (lf 3490073) (lf 3490073))) (node (node (lf 7896026205551489900678) (lf 837753097467166744) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 69823350956079) (lf 116560447045686) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025162959) (lf 1130514568285077542) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293511) (lf 127557308317776) (lf 3293511) (lf 3293511))) (node (node (lf 6510092319) (lf 123155503644696) (lf 6510092319) (lf 6510092319)) (node (lf 1646665) (lf 7822320312737077985344) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 76974940848136) (lf 15638257865) (lf 15638257865)) (lf 83571943637016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035911486239457304) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 1008905279020367900) (lf 11208532131) (lf 11208532131)) (node (lf 114912455598217) (lf 963875881829974080) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944145) (lf 9127526408) (lf 7449944145) (lf 7449944145))) (node (node (lf 1155211) (lf 112162400952374) (lf 1155211) (lf 1155211)) (node (lf 103915460059277) (lf 136347898544156) (lf 103915460059277) (lf 103915460059277)) (node (lf 941365585509941392) (lf 1035944470984310868) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17249018049) (lf 9932832788) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161240211) (lf 1008922874092453972) (lf 14161240211) (lf 14161240211)) (node (lf 99517749035156) (lf 112162266660916) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526963769417) (lf 1130517865612050452) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162407) (lf 111061815083046) (lf 3162407) (lf 3162407))) (node (node (lf 10268868744) (lf 9150395792063801491480) (lf 10268868744) (lf 10268868744)) (node (lf 1153027620231151792) (lf 1116992771602710582) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564942032) (lf 1130514568956166192) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277145) (lf 999913472794493008) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1089541) (lf 116557292929052) (lf 1089541) (lf 1089541)) (node (lf 1351813) (lf 900822184887795740) (lf 1351813) (lf 1351813)) (node (lf 8043708269824413548682) (lf 1117004871196672072) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056403) (lf 1044909887320686600) (lf 2056403) (lf 2056403))) (node (node (lf 385031) (lf 981886982408585274) (lf 385031) (lf 385031)) (node (lf 7449468971) (lf 13423181896) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 9150593986731289870426) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 693636811892932630) (lf 3178761) (lf 3178761))) (node (node (lf 117110136283283) (lf 1008926169741606923) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 12080627764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 1130534358420930582) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375413) (lf 1071950177185087530) (lf 3375413) (lf 3375413))) (node (node (lf 981886983751221386) (lf 8265006119719660945432) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1613893) (lf 900822188511789114) (lf 1613893) (lf 1613893)) (node (lf 127558517031076) (lf 1130514569895690302) (lf 127558517031076) (lf 127558517031076)) (lf 3457383))) (node (node (node (lf 11074117765) (lf 100067101990966) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 1116998268757737500) (lf 11879637157) (lf 11879637157)) (node (lf 990906280989720716) (lf 1035937873914544200) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16712130791) (lf 765688907164893196) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695919) (lf 1008911876090232839) (lf 1695919) (lf 1695919)) (node (lf 4362477615) (lf 8043600170231632674868) (lf 4362477615) (lf 4362477615)) (node (lf 1761367) (lf 1130488177992351752) (lf 1761367) (lf 1761367)) (node (lf 3293455) (lf 91269800181786) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546408279848181766) (lf 15436177510) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9224227823600260169882) (lf 8486367065097252634678) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034767) (lf 16845668388) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408193) (lf 127556100358206) (lf 3408193) (lf 3408193))) (node (node (lf 6375596055) (lf 8265096191712208519192) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 8486484160886587736122) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365787996326) (lf 138004682096710) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3187075))) (node (node (node (lf 79791760533807327459983364) (lf 981883684142137396) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994520702000933650442) (lf 14227767324) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040714443) (lf 15436709990) (lf 16040714443) (lf 16040714443)) (node (lf 2056411) (lf 7010456383720266088468) (lf 2056411) (lf 2056411))) (node (node (lf 11879456905) (lf 1117002667811340360) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 8043645206227906461748) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 1130493675819008012) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277083) (lf 84668301492250) (lf 3277083) (lf 3277083))) (node (node (lf 13745439023113) (lf 963853888912588824) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216705591) (lf 8265105215404137693238) (lf 69823216705591) (lf 69823216705591)) (node (lf 8265145767599913156766) (lf 1130531060959739942) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3342667) (lf 15972810840) (lf 3342667) (lf 3342667))) (node (node (lf 6509797393) (lf 136349643374616) (lf 6509797393) (lf 6509797393)) (node (lf 40136939708425) (lf 8486403099391829803072) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016073) (lf 666607517547266056) (lf 16712016073) (lf 16712016073)) (lf 810731505138958360)))) (node (node (node (node (lf 1335429) (lf 83572212875288) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 98964502642716) (lf 15235113123) (lf 15235113123)) (node (lf 114362699776136) (lf 981890280339488832) (lf 114362699776136) (lf 114362699776136)) (node (lf 860209) (lf 855758701897170952) (lf 860209) (lf 860209))) (node (node (lf 1155085) (lf 981884783653765174) (lf 1155085) (lf 1155085)) (node (lf 846773498580123812) (lf 12081004596) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1728595) (lf 119861129461846) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 882786895523250196) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465171) (lf 116557293273172) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638307581975) (lf 9150539922645040398388) (lf 34638307581975) (lf 34638307581975)) (node (lf 103971162662587912732344344) (lf 1130493676490096662) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3309863) (lf 127554489745446) (lf 3309863) (lf 3309863))) (node (node (lf 50029725442067) (lf 8264961083723387158552) (lf 50029725442067) (lf 50029725442067)) (node (lf 140750441906352) (lf 7896071256936496496698) (lf 140750441906352) (lf 140750441906352)) (node (lf 6913024035) (lf 1130531061630828592) (lf 6913024035) (lf 6913024035)) (node (lf 3490139) (lf 1044957166320730200) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 119852807454731) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 1008908577555300380) (lf 12148056197) (lf 12148056197)) (node (lf 981897982089117834) (lf 116561655005256) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1728691) (lf 666609716570521612) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 1035930177937129530) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 1671340) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522516036) (lf 136354072559706) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293449) (lf 10066903062) (lf 3293449) (lf 3293449))) (node (node (lf 117110136283269) (lf 1117012563684425818) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371814629402) (lf 7822257256844736544822) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029675162) (lf 1130500273828397082) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522869) (lf 122057602613296) (lf 3522869) (lf 3522869))) (node (node (lf 15944730714125) (lf 7822320290746845429784) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459205866317692932) (lf 13691732026) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 61029942616135) (lf 1130531062570352702) (lf 61029942616135) (lf 61029942616135)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 123156846174304) (lf 13221798021) (lf 13221798021)) (node (lf 15637815463) (lf 1008916274136809500) (lf 15637815463) (lf 15637815463)) (node (lf 6376005711) (lf 1008922878454530132) (lf 6376005711) (lf 6376005711)) (node (lf 16577781943) (lf 127552744914956) (lf 16577781943) (lf 16577781943))) (node (node (lf 139277) (lf 12885426187) (lf 139277) (lf 139277)) (node (lf 106114751783085) (lf 819754096684089396) (lf 106114751783085) (lf 106114751783085)) (node (lf 47834326425623) (lf 1130500272620437512) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227925) (lf 765696603746287642) (lf 3227925) (lf 3227925))) (node (node (lf 100615985504407) (lf 16643981323) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953559221) (lf 8265042165009354391606) (lf 12953559221) (lf 12953559221)) (node (lf 69825498701903) (lf 1130525563267301412) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178821) (lf 130855037943876) (lf 3178821) (lf 3178821))) (node (node (lf 14966579355) (lf 8265105198911463276568) (lf 14966579355) (lf 14966579355)) (node (lf 47833655337027) (lf 9150593969139103825978) (lf 47833655337027) (lf 47833655337027)) (node (lf 7047274569) (lf 1130534361910591562) (lf 7047274569) (lf 7047274569)) (lf 3383707))) (node (node (node (lf 9731907717) (lf 12080021511) (lf 9731907717) (lf 9731907717)) (node (lf 96218878664867) (lf 1117010363385823260) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465225) (lf 8265105231896812109908) (lf 5436465225) (lf 5436465225)) (node (lf 2056381) (lf 738671708655091732) (lf 2056381) (lf 2056381))) (node (node (lf 1204243) (lf 119860458774618) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 9150449850652492824628) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 16845471756) (lf 53332287348809) (lf 53332287348809)) (node (lf 3490077) (lf 8781397866791225835556) (lf 3490077) (lf 3490077))) (node (node (lf 48929945346057) (lf 1116976278524887064) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911309487) (lf 8265123229802647207990) (lf 105015911309487) (lf 105015911309487)) (node (lf 1004422578034032798) (lf 1130507971483648042) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260753) (lf 1071961172301512766) (lf 3260753) (lf 3260753))) (node (node (lf 6510092305) (lf 109962706092060) (lf 6510092305) (lf 6510092305)) (node (lf 57730333745223) (lf 954875284074168384) (lf 57730333745223) (lf 57730333745223)) (node (lf 8523735119) (lf 84671522357256) (lf 8523735119) (lf 8523735119)) (lf 837753102903230488))))) (node (node (node (node (node (lf 155653) (lf 954846692946640920) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 819754091852234780) (lf 1335331) (lf 1335331)) (node (lf 57730333745221) (lf 112163071967296) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407076245678) (lf 8781397851398063046664) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 13490135177) (lf 98965107228724) (lf 13490135177) (lf 13490135177)) (node (lf 837764100167843978) (lf 1035951066443415580) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912858317001) (lf 119860995244116) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826975227999) (lf 96766955749396) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10403094675) (lf 136353133158520) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856932) (lf 8486403092794760036404) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426882073) (lf 1130517865075179532) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277089) (lf 8781532974780047196196) (lf 3277089) (lf 3277089))) (node (node (lf 10330573011789929414664) (lf 1008900884732313624) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 864796144299262110) (lf 123157516910646) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510288977) (lf 138000118513706) (lf 6510288977) (lf 6510288977)) (node (lf 3490133) (lf 114355115524166) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597575) (lf 100059182235655) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 981884780365135900) (lf 1351843) (lf 1351843)) (node (lf 12175256455500754599946) (lf 126456722931776) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 679987) (lf 936823494653034504) (lf 679987) (lf 679987))) (node (node (lf 112711552868493) (lf 1116992772475125814) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 981886984891613242) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 9150621006130030886998) (lf 14698586323) (lf 14698586323)) (node (lf 3260675) (lf 909808494495481876) (lf 3260675) (lf 3260675))) (node (node (lf 46732801155093) (lf 1008923970718318603) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 119858847760436) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 1130507970141470742) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 1071947978161831974) (lf 3309867) (lf 3309867))) (node (node (lf 85232590831888008332066826) (lf 8043618169236979400728) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 9150449853951027707962) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 16846028880) (lf 15504007331) (lf 15504007331)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 229387) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 112163071459356) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121510062301381) (lf 9150548940839411433544) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121147479) (lf 693631313126834188) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433739) (lf 102263910547514) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 14631141466) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 1117015861346893920) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260685) (lf 855766398478565398) (lf 3260685) (lf 3260685))) (node (node (lf 954862087049461892) (lf 15033491552) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911276699) (lf 102266795671606) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853205) (lf 1130514567479771162) (lf 14832853205) (lf 14832853205)) (node (lf 3359035) (lf 96762929397808) (lf 3359035) (lf 3359035))) (node (node (lf 253975) (lf 954875281389813784) (lf 253975) (lf 253975)) (node (lf 13758931139) (lf 9150539925943575281722) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798918) (lf 1130525565414785092) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375481))) (node (node (node (lf 319495) (lf 819754097556504628) (lf 319495) (lf 319495)) (node (lf 15637815433) (lf 123158993305628) (lf 15637815433) (lf 15637815433)) (node (lf 6375989319) (lf 14362968150) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161192) (lf 76971720097804) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5435957257) (lf 105561572507659) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 8264979113515059462196) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631447) (lf 1130517864806744072) (lf 122609976631447) (lf 122609976631447)) (node (lf 3277079) (lf 114359544709146) (lf 3277079) (lf 3277079))) (node (node (lf 6715326495144419672198) (lf 136348771008632) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956091) (lf 13691699254) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658223678075989245982) (lf 1130507971215212582) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211591) (lf 13556711498) (lf 3211591) (lf 3211591))) (node (node (lf 2080612377) (lf 119856968712216) (lf 2080612377) (lf 2080612377)) (node (lf 98531217785703672605851654) (lf 12483280954) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908967) (lf 1130531064717836382) (lf 1908967) (lf 1908967)) (lf 3539327)))) (node (node (node (node (lf 286739) (lf 981868290979348504) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 112162266054684) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874249) (lf 9150539929242110165056) (lf 57729796874249) (lf 57729796874249)) (node (lf 909417) (lf 107761266884616) (lf 909417) (lf 909417))) (node (node (lf 221195) (lf 864791193341919286) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 126452293746716) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085524113) (lf 9150593983432754987092) (lf 123709085524113) (lf 123709085524113)) (node (lf 1720444884563509310) (lf 9932685332) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013723795) (lf 963886877550231636) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 1008918478797406260) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426865737) (lf 1130494775867523092) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227941) (lf 104464745218086) (lf 3227941) (lf 3227941))) (node (node (lf 10268885140) (lf 8043591147639215128600) (lf 10268885140) (lf 10268885140)) (node (lf 4362592305) (lf 1035927978309894198) (lf 4362592305) (lf 4362592305)) (node (lf 1153045214564942032) (lf 16845766704) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3490135) (lf 127550328864838) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597587) (lf 102258473926663) (lf 1597587) (lf 1597587)) (node (lf 1417381) (lf 1116992771199516700) (lf 1417381) (lf 1417381)) (node (lf 113813212455107) (lf 1116998269160849472) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023635) (lf 936823495189987336) (lf 2023635) (lf 2023635))) (node (node (lf 7527046280383705464964) (lf 864793392096739386) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 1116998272247857216) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 1117010363788755030) (lf 14430134467) (lf 14430134467)) (node (lf 3514795) (lf 1071938082557329428) (lf 3514795) (lf 3514795))) (node (node (lf 83418980732527781374738436) (lf 1117010364392734806) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107989974220161174) (lf 9150593965840568942644) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1558295504352788506) (lf 1130517865746268182) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244337) (lf 792726998811541546) (lf 3244337) (lf 3244337))) (node (node (lf 837756402512576650) (lf 918839887300919320) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161633475) (lf 8043681238323460374586) (lf 14161633475) (lf 14161633475)) (node (lf 15637979301) (lf 16846274670) (lf 15637979301) (lf 15637979301)) (lf 3490145))) (node (node (node (lf 11074084997) (lf 9060728860) (lf 11074084997) (lf 11074084997)) (node (lf 12282355879) (lf 1008911876090232860) (lf 12282355879) (lf 12282355879)) (node (lf 936861435992506508) (lf 9150593976835685220424) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523800631) (lf 747674508655378444) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695879) (lf 954868683179196480) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 16644407416) (lf 16040583343) (lf 16040583343)) (node (lf 117112082825364) (lf 16644030584) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211535) (lf 90170288537626) (lf 3211535) (lf 3211535))) (node (node (lf 84022336846697872777953286) (lf 123154363039840) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227824150620029082) (lf 7896071254737473241142) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832804045) (lf 1130494776941264932) (lf 14832804045) (lf 14832804045)) (node (lf 3522875) (lf 12751257662) (lf 3522875) (lf 3522875))) (node (node (lf 4228112411) (lf 1117004867975446552) (lf 4228112411) (lf 4228112411)) (node (lf 14295834821) (lf 9150548933142830039098) (lf 14295834821) (lf 14295834821)) (node (lf 9076870068535266394278) (lf 16845045830) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473785))) (node (node (node (lf 1368199) (lf 954862086109429812) (lf 1368199) (lf 1368199)) (node (lf 127555161342088) (lf 13691240476) (lf 127555161342088) (lf 127555161342088)) (node (lf 14966989007) (lf 15034056800) (lf 14966989007) (lf 14966989007)) (node (lf 17181909238) (lf 675621313871790100) (lf 17181909238) (lf 17181909238))) (node (node (lf 9731940489) (lf 981894678989979720) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 7379562419573154644020) (lf 3959873587) (lf 3959873587)) (node (lf 135254360342678) (lf 1130484879725854732) (lf 135254360342678) (lf 135254360342678)) (node (lf 3162395) (lf 8781505947684724785178) (lf 3162395) (lf 3162395))) (node (node (lf 7896026205551422750854) (lf 864774695634042904) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823350956063) (lf 9150539923744552026166) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025162911) (lf 1130517866820010022) (lf 123710025162911) (lf 123710025162911)) (node (lf 3342663) (lf 130855843250256) (lf 3342663) (lf 3342663))) (node (node (lf 4362313753) (lf 9150593950447406153752) (lf 4362313753) (lf 4362313753)) (node (lf 44535120453701) (lf 7896107289032050409536) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016073) (lf 5682263782215928414216) (lf 16712016073) (lf 16712016073)) (lf 83572212072472)))) (node (node (node (node (lf 1106053) (lf 10201686040) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 1035926877187244060) (lf 11476967587) (lf 11476967587)) (node (lf 128106595131529) (lf 8265123235300205346880) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944113) (lf 122054918258696) (lf 7449944113) (lf 7449944113))) (node (node (lf 1269899) (lf 112162400985142) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 900818893063913524) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322190992) (lf 136353669906516) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17248821441) (lf 130851816718356) (lf 17248821441) (lf 17248821441))) (node (node (lf 7748434236364146507923) (lf 14227767303) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846776247694688404) (lf 8043735278220454035508) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332287234073) (lf 1130525562193559572) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211559) (lf 114360350015526) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 810731504266543128) (lf 1269787) (lf 1269787)) (node (lf 140750441922748) (lf 7379562422871689527354) (lf 140750441922748) (lf 140750441922748)) (node (lf 140752589668560) (lf 1130517867491098672) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359067) (lf 1044949469739286608) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 116557561364508) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 112162668757020) (lf 99517413499013) (lf 99517413499013)) (node (lf 927853687049044106) (lf 7896161336625625464904) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056371) (lf 6124985642184786214924) (lf 2056371) (lf 2056371))) (node (node (lf 385055) (lf 981886982677020730) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 1117002670294368328) (lf 4228243495) (lf 4228243495)) (node (lf 8043744303020015894674) (lf 1008926171754922074) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3211529) (lf 91269531746326) (lf 3211529) (lf 3211529))) (node (node (lf 99516071190661) (lf 1008926172627337306) (lf 99516071190661) (lf 99516071190661)) (node (lf 1531963) (lf 1116991672091082804) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 1130493676758532122) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391797) (lf 11811733552) (lf 3391797) (lf 3391797))) (node (node (lf 8043618172539877081226) (lf 8486367048604578218008) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 46734143692867) (lf 954875283671515194) (lf 46734143692867) (lf 46734143692867)) (node (lf 15168209060) (lf 1130517868430622782) (lf 15168209060) (lf 15168209060)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 105564659515403) (lf 13221601413) (lf 13221601413)) (node (lf 11208532105) (lf 105561572507676) (lf 11208532105) (lf 11208532105)) (node (lf 1695823) (lf 136352864600136) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 104463000387596) (lf 16712130775) (lf 16712130775))) (node (node (lf 7600842271574581133446) (lf 1008911876090232843) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477585) (lf 8264961099116549947444) (lf 4362477585) (lf 4362477585)) (node (lf 52232775721031) (lf 1130493675550572552) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326223) (lf 747682205236772890) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279781031942) (lf 1117019160754192486) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559227) (lf 105565330604086) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701915) (lf 1130507971080994852) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440961) (lf 130854635290686) (lf 3440961) (lf 3440961))) (node (node (lf 6375858207) (lf 116558433779736) (lf 6375858207) (lf 6375858207)) (node (lf 13758931077) (lf 119859250413626) (lf 13758931077) (lf 13758931077)) (node (lf 1108016365720846502) (lf 1130517869235929162) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3219847))) (node (node (node (lf 9740205138888510980100) (lf 1008905281637974068) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1342097980609806346) (lf 1117009263874179100) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 16040845519) (lf 126457528434790) (lf 16040845519) (lf 16040845519)) (node (lf 2056379) (lf 693635711173345300) (lf 2056379) (lf 2056379))) (node (node (lf 14026940553) (lf 109960223506504) (lf 14026940553) (lf 14026940553)) (node (lf 12148170899) (lf 8265006135112823734324) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603593) (lf 1130494775330652172) (lf 48934106603593) (lf 48934106603593)) (node (lf 3375389) (lf 909811793030365210) (lf 3375389) (lf 3375389))) (node (node (lf 48929945346069) (lf 1008889885857382424) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823216672815) (lf 8486466144289054965814) (lf 69823216672815) (lf 69823216672815)) (node (lf 1008928926708973726) (lf 1130534359494672422) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178833) (lf 127558247841886) (lf 3178833) (lf 3178833))) (node (node (lf 6510092317) (lf 10201579544) (lf 6510092317) (lf 6510092317)) (node (lf 48933703852103) (lf 109964048269376) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 6493929528659879837704) (lf 1957999) (lf 1957999)) (lf 819738704125280280)))) (node (node (node (node (lf 1597573) (lf 11542953995) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 837769590141796380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127556839309448) (lf 8486511185782886891584) (lf 127556839309448) (lf 127556839309448)) (node (lf 1657385142991847472) (lf 882780298453483528) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 9887580933094851559428) (lf 1008906381149601846) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 792728653582860428) (lf 981884785868357686) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 9150566962934502342742) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 882786896731209748) (lf 3195139) (lf 3195139))) (node (node (lf 46731190509587) (lf 116556688949259) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512784544503578662) (lf 954862085505450036) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103972048106303450790821912) (lf 1130494776001740822) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3326247) (lf 130853024677926) (lf 3326247) (lf 3326247))) (node (node (lf 50031738724379) (lf 100065759117336) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 8043645209526441345082) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 1130534360165761072) (lf 1892579) (lf 1892579)) (node (lf 3539291) (lf 1071978764487606360) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409392645) (lf 119856096296988) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 12482723868) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 9150539933640156676168) (lf 114912724082885) (lf 114912724082885)) (node (lf 1126035161941164210) (lf 675616914617319436) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1302673) (lf 12482723847) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 13691617406) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522515988) (lf 14630764634) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326217) (lf 114359276273686) (lf 3326217) (lf 3326217))) (node (node (lf 810731505810817156) (lf 119855828156506) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1414164371814563866) (lf 7896044233139708969014) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224371956933029609626) (lf 16845586458) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359031) (lf 130853695766576) (lf 3359031) (lf 3359031))) (node (node (lf 1946329101) (lf 7896107267041817853976) (lf 1946329101) (lf 1946329101)) (node (lf 11953868501719538221060) (lf 112162669314106) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029942616103) (lf 1130534361105285182) (lf 61029942616103) (lf 61029942616103)) (lf 3359091))) (node (node (node (lf 7231862348606289805445) (lf 1409035) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637733513) (lf 13422362652) (lf 15637733513) (lf 15637733513)) (node (lf 7449747535) (lf 14228750420) (lf 7449747535) (lf 7449747535)) (node (lf 16577650871) (lf 130851279847436) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288473613) (lf 12886040640) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 7084387492795500675124) (lf 12953460909) (lf 12953460909)) (node (lf 52232641372183) (lf 16845438984) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326229) (lf 765696604954247194) (lf 3326229) (lf 3326229))) (node (node (lf 118208171548823) (lf 16644137080) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559213) (lf 109963377180726) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451415) (lf 1130534359360454692) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195205) (lf 13959299142) (lf 3195205) (lf 3195205))) (node (node (lf 12819095703) (lf 117657945423896) (lf 12819095703) (lf 12819095703)) (node (lf 47834058006599) (lf 1008908579568877626) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755017) (lf 138002668650576) (lf 66527500755017) (lf 66527500755017)) (lf 3408255))) (node (node (node (lf 10268778629) (lf 12080701492) (lf 10268778629) (lf 10268778629)) (node (lf 102816082665643) (lf 1008926169741606940) (lf 102816082665643) (lf 102816082665643)) (node (lf 6510223439) (lf 117661971955796) (lf 6510223439) (lf 6510223439)) (node (lf 2105565) (lf 91269397528596) (lf 2105565) (lf 2105565))) (node (node (lf 1543675923) (lf 123158993625184) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 864790092957876276) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 1130507969470382092) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522845) (lf 792723700276658212) (lf 3522845) (lf 3522845))) (node (node (lf 1677893641) (lf 83571339657240) (lf 1677893641) (lf 1677893641)) (node (lf 105015911309471) (lf 8486484158687564480566) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843297) (lf 1130511270018580522) (lf 1843297) (lf 1843297)) (node (lf 3342673) (lf 107758045675588) (lf 3342673) (lf 3342673))) (node (node (lf 10625612833327407104016) (lf 13691617308) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 48933166964745) (lf 1008918479602712640) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523735087) (lf 693629115311538184) (lf 8523735087) (lf 8523735087)) (lf 864774695634010119))))) (node (node (node (node (node (lf 286725) (lf 954846693215076376) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 837768490630152220) (lf 2617548835) (lf 2617548835)) (node (lf 48933166948361) (lf 7896161332227578953792) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040706222) (lf 93467615510536) (lf 16040706222) (lf 16040706222))) (node (node (lf 7379382255801213173892) (lf 98964502642699) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 837765199679471754) (lf 15033171996) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709085573325) (lf 9150566961834990714964) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438225983) (lf 792714904183635988) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013707411) (lf 136353133191288) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856916) (lf 109963242962996) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332287332425) (lf 1130525561656688652) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326241) (lf 1071946878650204196) (lf 3326241) (lf 3326241))) (node (node (lf 84122774184073) (lf 11543969816) (lf 84122774184073) (lf 84122774184073)) (node (lf 864796144030826654) (lf 9150593966940080570422) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457315920) (lf 1130525563669954602) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3539285) (lf 999913472794427462) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204363) (lf 100064618266652) (lf 1204363) (lf 1204363)) (node (lf 11611185315) (lf 1008906378532012060) (lf 11611185315) (lf 11611185315)) (node (lf 1486230763019452426) (lf 1035933475868033088) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1666396739890462770) (lf 74772696842248) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112711552835717) (lf 100064618856502) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 12483657786) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 1035945570495938646) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 936830092259754004) (lf 3318163) (lf 3318163))) (node (node (lf 46731190509573) (lf 1035945571099918422) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802505322647) (lf 9150566944242804670516) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275530) (lf 1130511268676403222) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326251) (lf 936839987864404006) (lf 3326251) (lf 3326251))) (node (node (lf 85232590957989897410068490) (lf 102264782405656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6644392003) (lf 864793391492759610) (lf 6644392003) (lf 6644392003)) (node (lf 15638225093) (lf 2056280) (lf 15638225093) (lf 15638225093)) (lf 3342687))) (node (node (node (lf 4630814725) (lf 1138716) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912193109417990) (lf 954868679756480540) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724033677) (lf 963880279876485192) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147447) (lf 7453178237092054122508) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 900825483422728199) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 1117012565899018330) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 136354877866086) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293453) (lf 8191291199919214952470) (lf 3293453) (lf 3293453))) (node (node (lf 954862087250813060) (lf 15033171979) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015911211163) (lf 9150422830154240180278) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 1130517866014703642) (lf 14832853197) (lf 14832853197)) (node (lf 3391803) (lf 1071953475719970864) (lf 3391803) (lf 3391803))) (node (node (lf 516127) (lf 981896879154085912) (lf 516127) (lf 516127)) (node (lf 14295802051) (lf 954865384040333370) (lf 14295802051) (lf 14295802051)) (node (lf 108203214782563847118798886) (lf 1130534361507938372) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408249))) (node (node (node (lf 581639) (lf 864790093561856052) (lf 581639) (lf 581639)) (node (lf 96768164659336) (lf 126457528238108) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731143) (lf 14631403610) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161176) (lf 999876089399001100) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 401425) (lf 105562445430848) (lf 401425) (lf 401425)) (node (lf 3959857203) (lf 102266661453876) (lf 3959857203) (lf 3959857203)) (node (lf 135254830145746) (lf 137997836812296) (lf 135254830145746) (lf 135254830145746)) (node (lf 3293463) (lf 10335485978) (lf 3293463) (lf 3293463))) (node (node (lf 7895918115861830975622) (lf 94568200765464) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738356211759) (lf 112162400878646) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195735) (lf 1130511269750145062) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227975) (lf 13959364688) (lf 3227975) (lf 3227975))) (node (node (lf 4362330141) (lf 981868290106933272) (lf 4362330141) (lf 4362330141)) (node (lf 98531217821735768226848774) (lf 1116994970625966138) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835915977) (lf 1130534363252768862) (lf 136904835915977) (lf 136904835915977)) (lf 83571943604235)))) (node (node (node (node (lf 548883) (lf 1008889888475185176) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 954862082686615580) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745161) (lf 954868682575216704) (lf 57730333745161) (lf 57730333745161)) (node (lf 909393) (lf 9127378952) (lf 909393) (lf 909393))) (node (node (lf 352267) (lf 900819990092513334) (lf 352267) (lf 352267)) (node (lf 103915460059301) (lf 16643981340) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008921229322191048) (lf 1008922873220038740) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1720444884026638398) (lf 111060607123476) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14161207443) (lf 981901276328181844) (lf 14161207443) (lf 14161207443)) (node (lf 103366241173668) (lf 13691682868) (lf 103366241173668) (lf 103366241173668)) (node (lf 48933972287513) (lf 1130496974890811412) (lf 48933972287513) (lf 48933972287513)) (node (lf 3309861) (lf 107763280150566) (lf 3309861) (lf 3309861))) (node (node (lf 84122707067016) (lf 8264952076524132401176) (lf 84122707067016) (lf 84122707067016)) (node (lf 175926223028272) (lf 136351656640566) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709958095056) (lf 1130507971886301232) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178841) (lf 130849266401350) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597603) (lf 105562176487452) (lf 1597603) (lf 1597603)) (node (lf 12148056197) (lf 100064014286876) (lf 12148056197) (lf 12148056197)) (node (lf 120410416455883) (lf 1035940077903855688) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023603) (lf 8560226073697495678984) (lf 2023603) (lf 2023603))) (node (node (lf 918828891447050372) (lf 864793392365174842) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3154468903) (lf 105564660023360) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 8486511200076538052698) (lf 14430134419) (lf 14430134419)) (node (lf 3547567) (lf 84672461881366) (lf 3547567) (lf 3547567))) (node (node (lf 99516071190675) (lf 117656804900950) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107986125593821334) (lf 126455917625396) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765570287405265141786) (lf 137998776336406) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260721) (lf 11409227818) (lf 3260721) (lf 3260721))) (node (node (lf 981871590588432522) (lf 7822284261949826400280) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235375299) (lf 8265042167208377647162) (lf 15235375299) (lf 15235375299)) (node (lf 15571108036) (lf 1130511271360757822) (lf 15571108036) (lf 15571108036)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 8455946251) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 1035933474257109020) (lf 15503646887) (lf 15503646887)) (node (lf 990906280989769868) (lf 1008916276150272072) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7986798679) (lf 7453232280287582666764) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433759) (lf 963875882433953856) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 1409150) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 990909030104334484) (lf 1130480481410842632) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3244303) (lf 738675005982015514) (lf 3244303) (lf 3244303))) (node (node (lf 84023517438318590189256710) (lf 123153758814219) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9224227824150619963546) (lf 8043645207327418089526) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 1130496975964553252) (lf 1826911) (lf 1826911)) (node (lf 3244351) (lf 114361960628286) (lf 3244351) (lf 3244351))) (node (node (lf 6375596059) (lf 7896161310237346398232) (lf 6375596059) (lf 6375596059)) (node (lf 13490495621) (lf 963872583295090746) (lf 13490495621) (lf 13490495621)) (node (lf 1071984270166999206) (lf 138003608223814) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3506553))) (node (node (node (lf 1122313) (lf 954862086377865268) (lf 1122313) (lf 1122313)) (node (lf 127555161325704) (lf 981901273039798300) (lf 127555161325704) (lf 127555161325704)) (node (lf 16040730831) (lf 1117015866581385312) (lf 16040730831) (lf 16040730831)) (node (lf 16712122600) (lf 6125012668180596998164) (lf 16712122600) (lf 16712122600))) (node (node (lf 11879456909) (lf 13422362635) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 918839889179967540) (lf 12282405043) (lf 12282405043)) (node (lf 135254830145686) (lf 1130485979237498892) (lf 135254830145686) (lf 135254830145686)) (node (lf 3195163) (lf 882790194058133530) (lf 3195163) (lf 3195163))) (node (node (lf 1253401) (lf 900803493189877784) (lf 1253401) (lf 1253401)) (node (lf 34638576148527) (lf 954863185017077814) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245099727) (lf 137999850078246) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162443) (lf 14898937944) (lf 3162443) (lf 3162443))) (node (node (lf 6509797401) (lf 1008889887871205400) (lf 6509797401) (lf 6509797401)) (node (lf 48933166964805) (lf 8043681241621995257920) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040041) (lf 81372987424776) (lf 2040041) (lf 2040041)) (lf 94568201642008)))) (node (node (node (node (lf 1138821) (lf 1116976279532273688) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 12080021532) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035209) (lf 119859653066816) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449747505) (lf 127552476479496) (lf 7449747505) (lf 7449747505))) (node (node (lf 1400971) (lf 954863185889493046) (lf 1400971) (lf 1400971)) (node (lf 103915728511117) (lf 112162267037748) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322158224) (lf 14228111444) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303889002688) (lf 855765298966937620) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1220629) (lf 14227767307) (lf 1220629) (lf 1220629)) (node (lf 103366241058964) (lf 8265096207105371308084) (lf 103366241058964) (lf 103366241058964)) (node (lf 66526963769369) (lf 1130534358286712852) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227943) (lf 11140792358) (lf 3227943) (lf 3227943))) (node (node (lf 32437673631771) (lf 6863008534118911098904) (lf 32437673631771) (lf 32437673631771)) (node (lf 1153027620231151792) (lf 918839889582620730) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589652176) (lf 138000521166896) (lf 140752589652176) (lf 140752589652176)) (node (lf 3391835) (lf 8560289163674697580624) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 117656804573212) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 954865381221548060) (lf 12148121765) (lf 12148121765)) (node (lf 981897982156300426) (lf 8043735289215570313288) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859795) (lf 81373255860236) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 1008908580172857402) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 119860459044954) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 126458467762266) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 792716003695263766) (lf 3227913) (lf 3227913))) (node (node (lf 117108257235077) (lf 14630469643) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576050203) (lf 7084387493895012302902) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 1130494776270176282) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424565) (lf 114361021104176) (lf 3424565) (lf 3424565))) (node (node (lf 1946378261) (lf 105563317338136) (lf 1946378261) (lf 1946378261)) (node (lf 1459212463588810818) (lf 981896881435787322) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 15570862244) (lf 138001460691006) (lf 15570862244) (lf 15570862244)) (lf 3309935))) (node (node (node (lf 11074183301) (lf 13691617419) (lf 11074183301) (lf 11074183301)) (node (lf 15637733541) (lf 112163608395804) (lf 15637733541) (lf 15637733541)) (node (lf 5436465227) (lf 13422805064) (lf 5436465227) (lf 5436465227)) (node (lf 16712130743) (lf 9395814412) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 1008911878976176192) (lf 1187857) (lf 1187857)) (node (lf 1369129474381430800) (lf 100067638165556) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 52232775720983) (lf 1130494775062216712) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178773) (lf 747682206444732442) (lf 3178773) (lf 3178773))) (node (node (lf 100615582834835) (lf 126452897923174) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685107381) (lf 9150449851752004452406) (lf 12685107381) (lf 12685107381)) (node (lf 53332690034719) (lf 137999715713060) (lf 53332690034719) (lf 53332690034719)) (node (lf 3522881) (lf 13153910852) (lf 3522881) (lf 3522881))) (node (node (lf 10671579287) (lf 9150539907251877609496) (lf 10671579287) (lf 10671579287)) (node (lf 14295801989) (lf 981886981804605498) (lf 14295801989) (lf 14295801989)) (node (lf 1908841) (lf 138002265997386) (lf 1908841) (lf 1908841)) (lf 3416479))) (node (node (node (lf 9740205143286557491204) (lf 1008905281906409524) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1342104577880973322) (lf 116556688949276) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1071978771065200842) (lf 16644669560) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2105595) (lf 693635712381304852) (lf 2105595) (lf 2105595))) (node (node (lf 14027202705) (lf 109960491941960) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 8486367063997741006900) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882133) (lf 1130496974353940492) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391773) (lf 1071941381092212762) (lf 3391773) (lf 3391773))) (node (node (lf 1677910025) (lf 1035911484024258584) (lf 1677910025) (lf 1677910025)) (node (lf 96111964126363120197550110) (lf 117659958689846) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926708908190) (lf 1130500274902138922) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211601) (lf 130856782774366) (lf 3211601) (lf 3211601))) (node (node (lf 4362280977) (lf 102266124582940) (lf 4362280977) (lf 4362280977)) (node (lf 57729796874311) (lf 9150485886046581620800) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523735143) (lf 82472499068936) (lf 8523735143) (lf 8523735143)) (lf 819738704393715736)))) (node (node (node (node (lf 1138823) (lf 11543863324) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 864791188308672540) (lf 1351717) (lf 1351717)) (node (lf 127557309112456) (lf 123158187999296) (lf 127557309112456) (lf 127557309112456)) (node (lf 974931) (lf 7674728314962298044424) (lf 974931) (lf 974931))) (node (node (lf 9887580933094851559428) (lf 1008906378532012043) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 846773498580123788) (lf 12215222326) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6107603027) (lf 123159664394326) (lf 6107603027) (lf 6107603027)) (node (lf 3219847) (lf 936830091722801172) (lf 3219847) (lf 3219847))) (node (node (lf 46732801122323) (lf 116557561708628) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512784544503578646) (lf 117659824472116) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103972048137830297584074776) (lf 1130496975025029142) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3162411) (lf 8781505954281794551846) (lf 3162411) (lf 3162411))) (node (node (lf 50031738740763) (lf 819738703521300504) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 8265006138411358617658) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 16845881406) (lf 1859779) (lf 1859779)) (lf 3162463))) (node (node (node (lf 2483134469) (lf 123151744991239) (lf 2483134469) (lf 2483134469)) (node (lf 30239724199971) (lf 1116994970222805020) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912724082829) (lf 954873080621727816) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023543) (lf 6125012663782550487052) (lf 2023543) (lf 2023543))) (node (node (lf 1433745) (lf 12482723851) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 981901278542774356) (lf 12819243183) (lf 12819243183)) (node (lf 12544182333624451366932) (lf 1117012562812010586) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3178765) (lf 10067050518) (lf 3178765) (lf 3178765))) (node (node (lf 954846693886673028) (lf 119855223881739) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1414162721943142426) (lf 8043618185729653817398) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224362949183415074970) (lf 1130507970409906202) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408183) (lf 855780692129726512) (lf 3408183) (lf 3408183))) (node (node (lf 1279038238836817932) (lf 8265042148516679974936) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1459212463588810756) (lf 7896161328929044070458) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 57731273252903) (lf 138001863196740) (lf 57731273252903) (lf 57731273252903)) (lf 3391859))) (node (node (node (lf 1105927) (lf 1409163) (lf 1105927) (lf 1105927)) (node (lf 11879620745) (lf 1117002666804314140) (lf 11879620745) (lf 11879620745)) (node (lf 5302214727) (lf 1117009269511618644) (lf 5302214727) (lf 5302214727)) (node (lf 1117028512710705334) (lf 855760899712466956) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5435957261) (lf 1116998269764829248) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 7379535397975390371892) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151174) (lf 1130507969201946632) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162391) (lf 792718202718519322) (lf 3162391) (lf 3162391))) (node (node (lf 118209782161559) (lf 1032203) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058221) (lf 9150485880549023481910) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451407) (lf 1130496976098770982) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227973) (lf 720966) (lf 3227973) (lf 3227973))) (node (node (lf 14966579351) (lf 9150548914451132366872) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 126456320278586) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121032777) (lf 1130525566220091472) (lf 8121032777) (lf 8121032777)) (lf 3441023))) (node (node (node (lf 13490004101) (lf 12080021515) (lf 13490004101) (lf 13490004101)) (node (lf 102815948431523) (lf 14630469660) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510223433) (lf 9150548947436481200212) (lf 6510223433) (lf 6510223433)) (node (lf 2105533) (lf 747678907909849108) (lf 2105533) (lf 2105533))) (node (node (lf 1812111379) (lf 123158993305611) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 7822320306140008218676) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348761) (lf 1130511268005314572) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178785) (lf 11006574628) (lf 3178785) (lf 3178785))) (node (node (lf 5972893717) (lf 864785696656195608) (lf 5972893717) (lf 5972893717)) (node (lf 7084410014100092207262) (lf 9150566945342316298294) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690018385) (lf 138000118366250) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375445) (lf 1071964470836248644) (lf 3375445) (lf 3375445))) (node (node (lf 10625756948515482959888) (lf 119858310889500) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 57729259986953) (lf 1035940077366984768) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503584176538181550126) (lf 8781388844198808289288) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 864774700399067160))))))
set_option maxRecDepth 524288 in
private def p30848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c05b908d02a9436607580b6a1af0c147ff833a8e8b1f6c3a24dd18b7a17046e850d587fa375a869c673013210dc680843f1b9543462fb8c2aa19f406c332501da03a1992866cd6b0b82372283ed07d01411b063ea86c0a19736b4864c6111b191ac635887d90d191a7e04780650d3d431e3ea8720a117422c38b50c580ca4292861c09301e202a234fc20d0d3e4292860c1c3037242fe05b809f217b1b2c3e986bea1770ff46c2507f81260124054504f8cea2f7a389c46b209d1a9e23184671b911a6e389871b0d361a9c359876b20fd1a8e35190b98d9e02da85bc6171b0542d605b86cb0d9e1a6c35186b30ece41fe83f8074a1671f0c3b350b185220a0a857c71b0f4a1daa856c6171ad942ae03280671ad142a612190a7840a0a1a852c20d0485428e26a8d96a14311b484c80650ce6413c6c9909f8af6134c6c885c1074a0fa2827c0930ce6413a84ec5f71979426e0328675048241141028d77058a0a1a34fc7150d3e1c8413a509988ce364284bc3a5212b149421541b5812a06d281ac675059240d40e08385210719dc33d839aa06b36b481a82c90cf619dc33a839b07020e1418c832503c207646c6808f1a461854841825d1b5541c62338dcea06b40d483890491af1416e07d810120b634e2849c071000a053283ec6c10e571f543955037813211ac06a5035a06e0b24049907d1b5a19ec33b8675206a07040f081dd03b20e6c1c0831904aa348c6c69047210542463e186e2a11f1374691508d8dc6422e3e186cea107337403182ad01c634f4841817702021b447ed814ca06b0b2433d86770cea40d2398c6a70e6142060e581cf1a6141fe00483e4a08f02340478d38a06f0b24049907d00da36b433d86750c6a18cc14d903721020e141c4838b064a41fc06a9047211204546bc8d231b1a34f415981cb011a115404986330c62018c82180eb01c6369466e804908d602b47eb844707614226049903ca10f1f4c36f50819aa642046c65041816e410435950819b5a0b24049907d1af208240ee81c101a24202842c4dd02a9420e6918da900c611a405b5081812619cc30b8d231b4a018c840904f1b451bce3da86f2a1030acc047846304ea1c8434f86cd01ce02da81bc01b0cf60b24049907d0536092c81b80a8a0ff19ec33b8675017a40d283ec675042e0a1a83dc38b06320e0283cc1cb029941de164832e9fc70b5c7f18240a0eb1f4c38950738faa1bba838c67b0cea0a7c1518097058a41b2837c2a320db0854143506b8ce6110c21f8dd31b8e37840338459073e0fb48338de708e215dc2bd857d09a63f02834c7d30ec5419e22c8067039e02dc36586cf0d361a8c3ba8767090615441f150658dde418e3ea86cca0c31bfc0ff505d8202018c82e505fa0821bfa81cc6350c5201ac036832f2071417636586cd0d9e1a6c34f86a30dfe1bbc37181ff034a15440a7505b83b240c282cc0530151415e37287b50e3141560a680710dbe1f4c35950538e0241463ea86d8a09319d404b9048a09f10fc21b4fd581323f52826c6a70e35412e38d80b70d4e1b4a0dac6750ce606d2824c2c50505411e33a8673036302540d85045841a09020dac10b0369410e16b80b70e5241063e986caa07f03ac16b87290d361b2c05b84591ba540f602880a8a07711946e950398cea03240658388a06f19d43dcc0bd017e0e22355c6ab0f7140d61cd8384a06719043458fad9f5a198a818c6750ce63ebe04a81b4870719047d743818706033c1c04fef8a2611fc2ef8feea05f0f243a1c54d09911abe35787429fff3ffc3a24303822e087c181502d897a40ae3c286670d5b1ab43e75017a02e1f62814c33b0c4a14a2813c15f065d409632185dd0cc5408e3c282e70d5a1ce41835021822e062a80fc6410d194076183901b8f8e1cd63eb8734a0331f1c33350178d621f14333501585a20e3a809c49d0979404632783df09bd403e3128306a01b1904333500b8f0612f2804c49f0a51401e326868c8e7b1f6c39e500585e20c42801c4a10a5140063ec8fff8fb61cca7fec2e5060d3fee042841e9ff304e41884ff782960c7a7fac6930cd91f063e086268f071f2c3c146eb8d5a1baa7f9c79b0f5e1d2a7f8c77f0f2b1f6c3ca46a98d521d0418f47898fb61e2239bc7cb0e6d3fbe33184998b0e1f243e587aa891f123c06084989fdb19341b4831c9fd7127425d4fe9803200b41ec4fe786b60c3a712ce251c5a0fdc7134fe58d2219c2712ce291c5e0fec7124fe38e261f4c39443518cea0d641a84fe18cea0d427efc35d0d0538a620483f51c513f763b48fdb8f6a1b927ecc35705e20c3a7ebc0c7019a00c27eac47108753f4e23a80d4896b042425a4fd18a96113a7e7c62b0c6e13aa7e6c6930ce13f2e329866e8f3f1f4c3cf4fc9820604fa7e3c54b08a52ab6556835917493f1623684969f8719d45f24fc187c6120c3b187d30ee93efe160860889df13bc31684e89f7b19dc33c85969f77162c2c486829f7311b424b80bd0aed3ede671852519d115d611885b6847702641d4823a8ae315d406885709f6b01a407a8413010d08ee21e846b086508a6187823b045200c27d9c54b0d053ec632085d10baa175c2fa8faf8cca1a2c7d6c7c51f571f6c3ec4fa98c8a14143334fa7822606ba7d2c6470ccd3e8e25384a900613e86176836306713e7e10b82c304a1) (ReplayFast.packedGroup 6 0x445c0708149038202f4061806122f21adc6da8d11006600d401c803b19fa35546d780ab20b2110c8af8db30552115c82146bb82ee03840a49163038202f406180610cea0e2c35d8319070234d418d8d3f011a45e488b86b71b6a34440198035007200ec67e8d551b5e02ac82c844322be36cc1548457208201e2688d1631a7e04040a481e302ee03840e080610cf219cc33b80730d661f4c36f814f09a6165c2b846b7a2f2458c69f8101011a05240f1817701c2070406880c300c219cc68880730d661f4c34c86df0026053c1ce84d3087615c46d9857d0d6d344605e80c3006600d401d8cfd22f636ba35bd1631a7e023407081c100c201cc35986b70fa61f0c34c8703002607fc1d08d111b5d445e06780c30cea08141069116a2f30fac8be8db522f236bc2038db6a2fb102c6db5179a2c634fc080808d02ee03840e080d1017a01848bc814f0dbe1f4c35f86ff1a2207fc2be8491088e439c67e4d11817a030c0db81b91a2233f4028917b888e02aa8bccdb709b236c28bbc0e122e7018403c516d8ce61bc437787c30faa1b8c380814f22d707fc8a5c4d30afa15c269ac38b0cea1aec18c83811aca0d8c1b491631a6e02f406186790cee19d452081b7037207d46868cf517ba01440558d6f0b2e111c2448d67080e2eca35dc17701c2458c0e08061048a34dc046913d0dbe1b943e987b50d661b4435d80b71a6a353481ec03900e134d607080bd018601840388033006a33d482c80a91ac20a448774719806a45ca35dd03d1ae207846b2838d22963582122c17701c2458c0e0916f0e3234ec1228d35051245b469c424582ee03848b181c101a2033c030820720aa1aec15b87a51a961c6c1224719838245bc8b5817701c2018489e86df0fa61acc38c8cf9006a01c28b7c17701c20aa482a471980c205dc0e0913d0dca1ed438c86df0fa61acc07080d1019e45bc82a8071056e001c01c9171048b09148bac5b90c1545ce0dc809ca2e3362c1448d5ca2df05dc0e080e122db0abc82a516b80c205dc0e0916b227a1b7c3e986b30dca1ed438c817701c2070406880cf00c2415403882a9055e0adc003803920da09148a685b90c16362a8b5c17701c2458c0e080cf20aa0aa41578d3b229a34e28b4c2b1054e363a8b3c2b91b15424e1f983e48b93034406785c90c15415603086bb0f4a1c6c120800d000e415235dc0610d761b9c849516588d240ea845d08b048d2cfe339867517020d9459f505f816e417c1015163832a420a8b0c461016d457e6c7831b1a41457684886f0a2b73f0c5d15063802602dc831869ca2b31e94392515783ba0caa836c6751aa235dc04b906ca2a7454c6a54289842a0a228aac76707c5454e19b8d8a8ebf1f0c3af51518576357a8a7c7510ed945360498675051a0a0a8a5c45521ba35d48a4c2c10c0d42f685e80b6a28f1b3405b5065816e41940d151459aee0cdc6c75143812e449267dc1b920b233ea144c675012e0a241424d2fa1c207f2673cd2f19cd450603080d9013a01cc89fd0df0d8544f6080814ca2770cdc1395139894215442945137857e0e1289ac08f04e544ce1b2838ea2630aec14351258cea4492897c7dd0e8f1f5c3a3512d80c203840e281fd029a4244381512b8efa44a63a886c8a24f1c943d286c6a0b3024c077829520b1449610b82c3050d448e89089911632048c50b5121a24204840928a72a24327540948978a23f34c43438d329a5f05e40c18cd099cf34bc0bb8ce6a05b127c288902c8d5b1ab43c2511d8c82199288dc7dd0f2f1f5c3cb47c98f961f2288ac6d3016d1e363c687af0fc51e063eb8780a1f70b9c1835083a1f6420c69e91151b3d445e1438d7aa22b06d433d8677222a445c88cc3972221445e31a86290659445631a8629065a3f0e1c58675223244547e151118cea44645d1510180ca19d48228241214e34e2841d0fb0cea43fc865908321da0e12841d08321f718d43148675222243fc88b8d3d036a44040ec8385065e0b74127860321f62b2a88bd11121fe18d431886290cea2b3c16e8381070a077488d832ea223444431a86310c52445c69f911f05ba447488c511fa22e34fc88886350c6218a45678373153e4476195911b84a6096c2d85119a2320d8c1b98c2aa2332e441b28b54a22f06d488886350c520cb488b82dd159e446454f51178c6a18a41969111222e2d54615911986e6367a88bc6350c520cb48888d9f06ca0d8c5c851118c6a18a433a8fc3154e0b7416c8ba3222e34f40da832d2221445e33a838503b234f288ac3691689444e80d8304a2232d141b48d9ea21f09e439187c30e2e4436852910b8b721802884c1dd065d441e32585590d1944161738304a20736cc2318dbca20319d487f81d9071106d60eb81b4a1ff0b3487ec2bf219543ee2fb8daca1f30bb41b9833aa1ef0b3487ac46f0c0d1f663ed87d9203d1b6636c87d50d693ede7db8cd2a1e711d430350f188de0352877c2a70552357a842d0ab1abe35fc12382410b7e081c6c482631a9d41fe2dc8602a0b7018c6c38d7f20b6074c842503d88ca35a2685c0ed20fd33c605e80c3207933b66858ced036e33c2685c1bd0372342a876c0d10c0d435e17390d6a1d709d405b90630e411c7e3e9871ea1d3434c873c035013d439610685c10491438e3e18716a1c31c0c86fc7c30d6d43762338d68a1b7)) (q (ReplayFast.packedGroup 6 0x1c8434e836101a2032406186790ce618cc0f181b70372344c0818cff1b56345426483c3087600c41028013074a09cc6c04d15820619ec31a830f0289344e33a8d131a2e34542c1868717b936ae06880bd018619cc21b80ab1a0614946834cff848a450c3df91672276458c82381c100b201448c08cfe84a7094c1224d41a2c609148a190472276070403087bf22ce02dc36787c30dc61b343ea87710d961f4c37f8d41210636ac6c58d81074a46148bc8d11212a361a8bcc6cb0fa61acc2e48245228601840db90591a1e353c028803922f645e46be4dab8f7e420c8b182452286411c89d81c100c2459c05b86cd0faa1c8419b82730f7e458c1229143208e44ec0e0806122ce02dc36587d30d6617240038dab07fe01d28c4c3ff1b57096c6d5518180c246028c3c4dd1a5545ee05e80c322f534468b18245228634e40e080611a214616122914322c634e40e0806119ee06e48c18d871a23077c68f8177227a34441b181fca30719cc34385251505459e15891669a8344ec3df9163048a450c82381c101a2030c0308673086e10f43898d411b1635f415c9181a2fe02da6a0d13b22c609148a190470382018415880b722fe350467f8035218145fe36587d30d6601848bec03b22f30fcc03a513b8f7e119c6d650e982ee34426cdc43b1b0134ee86f87788b9309148b181c101a2033c03090e91a7644ec6c781dd03c240d46908d990c1617240bb81010b72366c6c883ff08ca13740a78fdd07cd44ee87480d1019e44ec84c86071b3945b60dc8a32a27709148a190e91aee0ac48b18d3b066e411c0e080612275457e158833704f3004413c50b580c242d289dc0b70d9a1f543908276a233137486d5117848a450c6bd9163208e082413a50e9848a03440678607206a43a41c68d9ea1d3091406880cf0c0e40d433b867b072e450c81d91630cea445c8749153174543a68b182452286411c0e0806121d1445e8b182452286411c0e080611b7a43a682190e78bf630aa868c1772259424e0bb913c8d4f1a9c6e9845f1bb541c66dc81df1a49417636580b6a0ab1c4c6d94aa1871a0cdc550503ba2d20aac6bd424581a2033c303824499f7083467848e5866e2f42363c4651b61091612281dd0d8e1c6638c82b70572359238ccd75056a36f2363c0e1048a077436391630382033c06180610cea1c646ba8d4b1b7a379c81d808d016e1b2c3e986b311ca362c14382151aba1cb40c18de291cb458c6a5808d0382018481d80b70d9a1f543908cfa8e33038412281dd0d8e458c38c8d711b7235244728d87066e41c44728d87041a458c6a4808d0382412e0308d35816e2cfe36687d50e4209e2472d1631a9202340e080d1019e030c03086730cea0a1c0178205087637642318cf10b82373a38cc0e1048a07740e080610cf619cc33b84690e320e5c69a88e5011a02dc36787c30ece412c59f8d651ad635843439054967f2cfc33b867b03ba0e5c06780c30ce619d41028207222e0a1c83686871b0241561c6852518352cfe23481c100c2023405b86cf0f861c5c33b867b03ba0e5c67882410b820c646d88687167e0e3482a86ba967f0234234867318362cfc82ac5251b25239633b867b048a07741cb846922c6070406780c30cea34dc69f8d3b1a721a1c1c6828711ca081459f4d358cee19ec12281dd0e320e5c23491630382023c69a8d371a7e34ec106838d167d1c66841846901c20704030808d016e1b3c3e187671a6a412c36887b50f461b2c3e986b30d7e09140ee80cf20ba1a1c82a85251b02453438c8d02a0bb02340678d7b229a1c6467e505581c207042b185811b0a033c339914d05122a0c0f781b90e5a33ca825c0d1019e030c03086730cea10ec017839d07520a1c6be8d5f1aa635fa69ac46901c20704030808d016e1b343ea8721048a077469a503d8b8242926a9c5c1212534d60468d0d1aca445c13a4d0d8cea1a1c19b8be499e3412c1214245848a348a363c24503be078469286350c520ccc7e1824503be347467881e11a4a0ad406880cf00c21b1c12185b90c1634cc2e08d2899e3033c0618675040a08341438d1e8d8f09140ef81e11a4a18d431483330cf619dc88c81df048a458c68c808d1a3a078469282b50e361e9438b87c30e461b1c6788d1f19f7083489d4cf1a2c6077c68c808d01c2033c8a6871919dd2d3e19b8b44967f0adc03080e3016e1b3c3e1871721a2090a3dfc0d1019e181a36fc7d70f7e189a35dc6730cea2cfc1b1836917ad1ade3398675169e306c1b98b9c848b1aec35b8d630cee19d41228319070219ec1cd81e102ee03848b181c100c234f46d4810119e2354c39686b30fa61b7c0a784d71b4d33c68b18d3d011a05dc07081c101a201841448cfb1af207f482e82af0e0a02dc3da845b08c2119436290e91b451cb6030903c8d6f1aec0bb80e122c6070403086b70e5a45bc6788d3f1b1e040489e912d0dbe06e43e9917919fa1acc039905900723552678c1c10d6e1cb40bb80e1056a4152396c6b722c61aec0bb80e10382033c0308d371aca040489e8d35225a1b8c67a81b70f8634343a78cf10e5a357c158833706ed1ade35d86b71ac51cb6030914d052235846a682ab00720b5c03890df0e5934d68b18d37011a1aec0bb80e1038206e40fe87050f6a1b148734d11820202348b681a28d6f458c18d8d3f011a) (ReplayFast.packedGroup 6 0x18433a86cf0f861b8c38b8d0d1b660e2418c8dc1227a35aa8c2cddb0c6218a433a9184a21f007c2928ddb22ca073c046910f01c603646c9914d1a05464e87f8db2a30b17548668be0a27b0c948498252a21f018433a8097224a0a1c6b58205056e43346784dc180c24112686cd0d1bb5366e139807521be1c8a363c45700c20e943634cfb80c21b1e1fc83e4803f007c6d4469ba08a41fc34d46a380c219d489282871ae2085415a8d0f1ab5007e363847923260b1c16582c1054a034c0628525039e007c04686731b3610dc389843d08760e746e0913b00c218042dc86a319f635a2351c06108ca1a8c887513b81c6036467c510f80c21d9c38b83e507e642946b34dc1839e0234030907b1afe35f406c803508ca37026cdc2c705960a9406980611b0235ac67dc20d221d1b1e8c982cd054a034c06285250ce61b1c6d88db31b6a10ec1ce913c8d8f464c16582c1054a034c0628525039e023433986c71b3610ec1ce83a9221633ea6e0c3f31a2133ee0e7808d19f636546e58dc101c611941f990b499f7073c046806101ca116c89e8cfb1ad1366e0308dd51ad6039422d820d221633c2363c525039e023433986c71b3602642398025087542fe269816f02cd366e29281cf011a1b1c8c6913b1afd1b1e6ea845b223e372200fcda9033a067c0468061003e366c23c9193054a0b3482a86c701b200d485f5067804a03526cdc01f011a19e43398d9b013211cc21b843b073a0ea4229809b23260a94166905520ce36c26cdc5251b45007e29286730cea0cdc8c28023003e009406580cd050e366a8c9c5251b4646462398606a31f0b3430351858a4a0cdc8c28d7f1b92463633a8097058e0a1c017867308e610ea8c5c5b919e1461619b819f227711940468061227611e4237917920f6038401a90c122f70a94303517988de45ae1638606a2771194292808d034219e43398675223e02642398437087600bc1ce83a908a6026c89d913d20f60b1c143513d811a419e07283f920cd44ee33a82a50556035414380ef1aed447e03086751b0237540708097224a0b1c14383f91ad6085415a8d591a1f02dc01c8d0ea1d3379c26e8d32a12f341c3898ddea12b34243898de0a0ab36e46da8cfd0a4a415283dcd8719ee360c29287131b01068607081a0a0e31a1c65e4dbd866e069a6d5cdd30d4e11740dc90d29a83450c6bc4d279b621b9633986750dab0cdc5ea46a18daa02da2e4c0b70d9a1f54390833704ed094e69885251a5509163e186a083c7459c6de41a19b42420c339867503422f540d0909704a6070403085c903c607848748d2483c7425c89d87bf22c609148a19047038201846d681e3016e0acc37281011a3d078e0f185c9a12e44ec3df819b0b9207843728d408343425484b825322761efc8b182452286411c0e080610342349c05b90710ce618a431984f11b5636b2693d09722c609148a1904703821b343ea86ef034a040469141a1a12a425c129913b0f7e458c1229143208e070403081a11a4e02dc372907183c236f66bd82b31b791b9612291430382034406180610ce636b41598d1f1b0e13742928d151b021b9421d87b5073a0ea43b483e307e635f2693c253038219cc36586cf0fa61f0c37f86e303c6153c0f0907102ee45ac68a41e38d9e1f0c37186cb0fa61bfc84b91630382018433a81e31a4e05dc0fe907b2279349e84b80d1018619cc69885251a5610ec8bf83a91a4d425e129913b0f7e458c1229143208e0704030814903ba41c46bd8dbd056602dc36687d50ee2447c84b8db2a23f458c1229143208e44ec0e0806104a61efc6de8d7b056602dc06880c30ce6445e21d917f075236ba84ac19d033217240f087bf0b9236b40ee8245228619cc314863309e235046d5c2b31a3e361c6a7c4dd193535062e481dd048a44ec8b19143208e070403080b70d9e1f0c3718d231a2a13746d445c984a644ec3df85c922c609148a19047038201846bd8dbd056606e405b8cfd0d9a41643ea8d550e42445a129c2532105344e82386730cea344c5eb81a70202447a689d153066e347c6c3868709ba1592688c0b71a1f1b2c3e986b300e9094e687825322c609148a190472276070403087bf22ce02dc36687d50e421bbc19b8d130345343e1298d4122c609148a190472276070403087bf22ce02dc36787c30dc61b2c3e987750dfe360c1fc8d111b0e160c2414cff836e343a129c25322c609148a190472276070403087bf22ce02dc36687d50e421bbc67f8d1b866e069c689c00d04e533fe6a09163048a450c823913b038201843df9167016e1b2c3e987750d6617246c183f9037233dc82c8d4f0072120c0f7807284a7458c1229143208e44ec0e080610f7e459c05b86cd0faa1c842e4819d04a633fc003803904e6353a67fcd410cee19e467f859303be15f4122914322c6411c3df91672276070403080b70d9a1f54390819d0b92094c6899163048a450c823913b038201843df9167016e1b3c3e186e30d961f4c37f8177227a080c18c8fc299ff09148a19163208e1efc8b3913b0382018405b86cd0faa1c840ce85c90d9e1f0c129819b0dc619cc67f81df0ae2134c8b182452286411c0e08d151a27347c6898d1a9a2b01840bb814e9a2708241394cff8b921efc89d9163048a450c82381c100c2459c05b8d41033a094c0cd86cd0faa))) (q (q (ReplayFast.packedGroup 6 0x412c6e98d911b7e117401d90d320fa3712825c46708b2371c84a906b007644fc0504d89813219cc238843b075206842bb843706c219ec33b8d7f1afa119c22c83f31b16360c3899191091233dc1608397037235dc6b3c38d1485357633981a108e215ec269809908760ea41ce802f06c2018433a8d5d224a46341438719057602dc36586cf0fa61f0c359876720d644ec03083e307d20fcc2e08d669abb19cc238809908760e740308d7f1b121d9c3e186cf016e0a948c89166848f007c82586a71aba0ae40e6801f011a018405b86cf0f861d9c12391431b0235fc2ffd143074a362423685ff2326360a6c4c1a100c219cc2bd84d321760f8a2ffd14308da360c36385bb04b63622123cd5d0572073400f90b10bfe091c0e6808d0572018405b913b8d961f4c3948d911b8b0ae4679c38d05ad091e04b82b9011a073403080b70d9e1f0c38b87670d961f4c35981a10cea33cc6b590cd0486091c1028011000e0c6418d828707d201c469580cb09a63712679c08d00c202dc36787c30ece068433983a519e64534069857b09a644ec1f1514d812e1b2c3e986b300c219d414382151a9a00e403a913b87fa35ba679c3a5012e018405b86cf0f861d9c0d086730cea17041f484d30af6034c143820519e117fe04b808d00c202dc33a82bb05122f2c14382050bfe1b2c3e986bf011a443c68045ff811a018405b86cd0faa1a7436587d30d7e33cc01c8d591ad633d41d285fe9ab301843db4cf38d9a1f5434e86cb0fa61afc04680611ab233cc1d280350bff17fc04e50b1857202340e68061016e1b3c3e187671b02357c6bf81a100c219cc1d285c107d21b1c2698d8308da15ea6aec01f2096376c3538d8b012e44941b08719039a023403080b70d961b3c3e987c30d661d9c6e983a51aba378e1fe8de29abb025c0d080610ce619d41f1807509a600d401c857b1a12357406990b0a1fb1b3c3e187170d961f4c3598d8b012e44946ba83610e320684030867522e20aec103872d050e09040b7802300560c6418d81651a65412e23a904b21a30b2c303504b9176415482590a9a12e37246bf845722f2372a84bc45f08b236048bc8dd4a0ab0aac15a8d60a09711d40e6808d00c202dc36787c30ece1c5c8258d7f20aa0b1c8ba505580c219d46b48d7f012e0b1c854504b8ce6068423a857b09a601846d783a507d20f8c2dc83fd0c160b1c6c24daf9b0245e488f48bb88ea45223dbc5c119e109e63db808d039a0cdc13c47b781b2039484b42799bce0acc6e7846700c202dc36587d30d7e09e46cc86171bbe1c4c3db42799b5e379c6e784670566018405b86cb0fa61acc36787c30ece1c5c45d86cd0faa1c840d082bd20ce377c13c8cfb0b76096c6f24279856609e245dcde70566373c23381a100c218c431486751ae2175410685c1049222ec1f283e706320c6c00484d31a6201cc6e2c16f02d536be3398dcf07e60fe46e2823b1bbd354e2dd8bde9a1b1754664c5c117bd2f2e15d914c803f007c6d447b7a21e341a2ffc19b0025007e0708bcb003e17fc3db8dad056645940e7808d00c202dc36587d30d7e332481a8d8f0c2e443c82a4cc9803e34342ff8dad03420af4833860f1b4917fe5e58d0d003e17fc3db8cc901c603640729055057e44ea664c01f1a1a2f2c2ff87b7013219cc069843b07520e741529165039e023403080b70d9e1f0c3b390fd003e36b40308db11aca354c6d747b7866e19d48688dac8bff038400f90cb003e459404681cf1796412c6d682b300c202dc36787c30e2e1b2c3e987751a1a068433a90670f6e33245f2808d039e0acc03080b7033a17fc6b14cc9999236823dbd1971b9517fe36587d30dfe06842ff858322fd17fe36987a50f6e0acc2e085fea0cf02643399066a32f0acc0d080610cea35b46da820d0b820e2418c8248a2ff19d46d8838507160802825c01f1a1a2f2c0e7808d0cea0cdc82590d18d0e2f92825d04b01b2039484a504b9aea083415891652095419e23580f720ce10ea664c3f90aaa120a5e5c1a10c5219d43198cc922fe450c6bf8d7b05920e241c28319064a0e2c68f84f102021374868819d179545fe00f8dad0c5218c42ea913da27a45f62fb904f1a0b06745454cc99a1a026400f9165039e023403086731a0a034c152843b075233248a182bd1afe35f46bb803b07e6038c6884cc99a1a341406982a519920aec8be80e301ca44ee89d87131b2945f600f86731a1a026421d83a922ca073c0468061016e1b2c3e986b320d61a1c89ec675227941ae0308dd322fa371a664c01f1992362a682cd0d003e45940e7808d00c219cc682906b228635fc8b380b7232a08ec8bf8d7ca32b450c6c19165011a073c0309167016e1b4c3d287b71b161a1c2ff85bb1b12096c8c9c6171aed341604c81a10cea035c07180d901ca41ec143802301aa11ac6ca914d1a0941ae00f83610e3234348b281cf011a018433a80b70d961f4c35f906b0d0e44f6548819d17c9443e01a80a0a16b170485a4cc98d0e007c31486310baa35fc6af85c1199141ae04c808d034219cc33a8d8b050e00bc10a84391aba41ac01c80a11a113436292910f2326149489e8d81003e343289ec01f221e149415d8d930c22376a887c01f0a4a376c8878d81056645940e7808d00c244f407080b6a27b007c2928ddb221e360415981cf0342) (ReplayFast.packedGroup 6 0x1a8c6d8518988b6373a351c6a30876007c8a49130a2fb018405b86cb0fa61acc03a800719e11a8e21d8db10876007c03086a322bd15963438564a2bf007c898c6731b9e41c46e946a3839a115404684731b9235a415a80b70d961b343e987d50d7e1c843b884250012457c6bf8bcb0142340221dc01f0ce618c431486a32292175421d91299aca35646d6443b8d46452438c8459011a01840e6843b016d42c66af8bcb19e910ee030845907f2452436787c30ece344c36687d50ee21bbc36587d30d66073431486310baa007c33990c92162026421d839d213a33ea858c4790cee19e42c983f908b2007c04690b119f610ac86650c988f219dc33c8593003e19cc33a8de721fa23962c188e4a163007c04680610ce6002400783e100e606940f78cae9a270f8c1f3839d074a46bc8668dda8d47007c33986310c521a8c6b28d13211b36b47dec5d51ab3170465b4d1381a6116400f808d08e636cc1d289fb19cf41fc36349fb8eca1f543b884248edb33f45e58d7a8d470fe422c808d00c207343b68719016e1b343ea86ef19ce134c4fd86a29a1b15f424149fb819a007c0d086350c5227ec195816c8d4702340e68061016e1b443da87a30d9a1f5437780d3018e007c0ca86751a2643a4351828709ba08146ac8d1c99cf1b3c3e187670d9a1f5437786cb0fa61dd435981cd07f2116400f808d00c20f8c004800f00e606940f784828edb073422c808d00c21db467380b7056a35c467fc4d51add1db623981cd07f21164046806119fe02dc15882b51b5e357c1d28bcb07c633d43b69129221d33fe03086cd0d9e1f543e186ef0ece091c1f14ce788e6034c22c86cd0d9e1f543e186ef0ece091c83f8cfa93f7073406980c7011a19d401580fb02060a1c0d381a5066e33fa123c1cd003e023400783a5034e0cdc6d7401f81c2007c4fd8ce7048e0b24879903499cf27ec339801f034246642bb806f0cea0af41238389064a3ef407b8ce7032234343fd819d0fd927ee84690c9048e27ec339801f034246642bd86350c5219d47e082bf01ee0e2481c832f01aa057c0498dcd1a02060c0dc87eca11b46646d6918f048d3f063398fbd0aed091e4fd82471b6136de05b908d029d27ee7e090cb2332091c6db91991f8244c48bd90b108be007c33981a10aee091c33d8607018a0b341638db51b661c4c21b8cfd053e12240dc89faa163466412390b11b6f0ff48c78db6a163007c33981a1233215ec269808d00c2070c05b86cb0d9e1f4c3e186b30ece42c41f151319f824664123913121a246946d6513187f211647e08673003e06848cc85770afa15ec2698247011a01843b58dad22fa44c40cf91ab016d44c631486310baa465a3b5c3f908b2018430382a5059a0b1c6bd8d65041a1dac1f1839d074a46bc6d9476b8ed61e9438d910b04853f06339801f034246642bb857b048e023403086290cea18cc7e0919d057a452c6d686a7234e0acc0e180b7231244c46d951b1864a0e228c4c3a509a6018436787c30ece46241f151a7a28619cc2bd86290cea18cc6bd913187120c942764fc1a33245246d68467011a06847e0913100c2007c82787670f861b3c8d3504f88ce19cc0d0857b09a60184827839d074a46bc86690d507cd46be33991ad813210ea898c2a505660adc38c8d5f1ada025c07b903901a9413e2338673034215ec269806107c60fa41fe85c11add3f068cc91491b5a119c339801f034215dc2be808d00c20fe47e091ab209e44c415991a7838602da827c0612332007c33981a10aee15f48a48dad07f246ac23386290c62175404691a7209d44c63398675219a170404c843b1abe00bc89851ab88ce46ac3654fc187f246648a48dad08ce19cc00f81a10aee15f42bd84d300c20e947e051ab8fa646a63ba8482a34f067c05b82b71ac5468633a91a0a333007c23691991b49469681a91a38c2e363a8d0d04f0bee2f928ccc01f08ea183c6d65197a09e170430b8d60a2fb0ab415b8d60a2db19e404d844f0cea2eea123c0e1048d434e18d8b44a12b11b46e54d0d80da0af406a45c98b9237824fbcd8b179634222e4c6310c5219d46868d6c848f007c0d08673048e0ac419b919908e215dc2e4909513ee46748cb4d9b88ba43446e949f7813219cc00f847108760ea46df8271011a19ec33a8d6922da45246cd90d301360a7c0dc89f69b37083401d80610806366a8b6c4710c6218a433a8dd30baa36ac8be8a40a12b172400f9199048e0cdc2338459212a2a8e04c867308e210ec1d481a10aee10dc19b82710cf619d48a48da50e26122414f8dc31545425604c8673003e11c421d83a9034215dc21b86751b8e42546f083f3091245b28cfc4030905467604c867308760ea40128437057a419c06a80ef1f8d466e6e6840b0905370e1fe83f31b85466600f82470b92462c19b8455232e4524353519786c219ec33b86751b22464e1cb9191871a2e8a8c5c673034211542bb857d039a018422f84590d4e43546ea90f51bae0b040c18d93071a45fe03c9167a1c2080a8a5c2bd0c0d44ee3008061231542ee03090b1801201d22e4c247056202340e680610b9141f636687d504ef1c8419b82b1011a09da825c47521a1371623684751bc13576030867307f20f8c8a58482848f073400f808d0ce619d4123809908e210ec01783a91aba36248c682870576)) (q (ReplayFast.packedGroup 6 0x13c46a78d2c83c7158c12482bd2286007c04681a100c219cc68b860703c602dc36687d50ee240e469185ff04f215dc8ce908d21a9348e04680610492450c15e85631a2e181c0f180b700da007c0d086730cea348c19b8bd7116a1a1c06a80f71bc1345e2b18249228602340308d171b9a078c05b90711b6a11b46dc50718d9a1f543b885631b9a09248a1801f011a09e42368471211a37526e6c47508de377a68bc56304920af48a1801f011a06840308d1703c602dc36687d50ee2373481ccdb520ce429a6e6c08d00c202dc00f86730cea1b54691c01f0ce641c487e4d178ce619d42378db50daa360a2b1c1c30ac609240d082bd0cea0e2419283191a2e450c6918dcc8ac709242b18db11b8f450c6e34dbd8ce619d436a8d868ac7345c1249143003e02340d080610ce60fe42b1903903c602dc36687d50ee217fc6dc908d0aee46746d945ff8d9e1f0c3b386cd0faa1dc437782492286007c04681a100c219cc13c857b0aee134c8ce83e30bfe003c6de4279803e02346c38279211a37622b1cd170492450c00f808d00c219cc84781e3016e1b343ea87710ac642346d98099222d158e36887b50f46153c00f90c90d0e160c2b1508f9a2e40e68a582489a2f345c6d04fbda12634a2691c08d00c235e415980b70d9e1f0c37190931a45345e68b824903420af433a8389064a0c641c2838b0386007c04680610ce60fe481c8dad211e36a42388fbd056602dc36586cd0d9e1f4c3ea87c30dfe1dc43b386e302aa134c2b8857d211a34ac0bb820282ab0f8c00783a502aa34aa847c01f0c5218cc2a784f1211e19cc64d503988ea36a43198d170492068415e867507120c94314847509e211e433b86790b26007c3398cbd1962156464d4de38ce619d45eb8bd10ab22f2268bcd171b6209248a18d171b8f007c33986752071345e68b81cd1b3d345e12491431bc6078c00f808d00c202dc68b86cd0faa1dc46e38db908e2429e6d9908d874a10926e3c2492286378c0f1808d00c202dc36687d50dde1b2c3e986b31a2e0fe400f8dc7066e422e0d3800500e9371e8a18d8708e217fe36787c30ece450c87e85ff1b01345e6f18d9f011a018405b86cd0faa1bbc36587d30d6611e42a7847707f2031c00f86730cea422c19b8bd723022eb40d386871b8e03ec00280ff075201cc68b843902de01641e4813ea11711e48ca82489bc709248a1801f0ce619d423a8fc11bc636c481cc6d51afd3f060e681cf1b71378e04680611bc602dc7de82b11b3d3ef66a082489bc711cc12482bd1b7f41fc214c6cf0f861d9c36687d50dde1b1c67d82471b6509260d08249085211546df9149057e36b42338dcb20ce1a9a6dfc45508f211647e091888853092400f84291b7e0afc0d090390ce636946eec0f7127203526dfc429034211e47e08dbe9b9b181c6d64429885236826dfc4790cf219dc2c98da9003e19cc2c18cb08853070c2148dad1ac6068412482bf0cea0e2418c808d00c20adc2e08daa885311bc2148da49b57422c05b4429885236824fdc2af208910a61248473057e41fc6d183a50d8e007c04689fa8493092400f8429229210ee21d8db09a2719cc49c443b9b5a46946b24429885209246da8d65003e19cc318862908de42346d842498852007c1248455087645246898d578ce611540d08577003e1a9c6e58099086e08ec2448dbf1b5637342038a589a2719cc22a81a10aee007c0ca867508ce1a9c6f08099086e419c11d84890576370c8a98bac887710ec8b28de708ce44c221dc4552291092612484290876073404680610342452438c80b70d9e1f0c3b38d13209e1b2c3e986ff0d6619cc2bb857d1b9a060c0ff872d0372355c82c8d009a2719cc0d0857b09a601846e98de31a2510ee00f86730c6218a423684751b8a42547de8d6c849310a400f81a10ce619d41249149087635c46b68d750d0e03dc5eb893d1282035419b91508877073404680610492452438c843b016d33fe07b90ba97a706e48c1443b803e19cc31886290baa44c46ac8ddc849310ec38c915f039a023403080b70da21ed43d1801f0c6218a42ea82491ae235d42b2ccff0ac909260e6808d00c202dc36787c30e2e034c063801f0ce619d485a85c117a632e419b83730d0e361c8538248a16b07340468061016e377600f86730cea1b5487e443b81a60734214808d00c211cc2378dd51ada372c1d282b5016e1b3c3e1876720fe0f941fe8ddc885342d42148d650876007c8cd91491b5a36c48d2c6730c6218a47de519b803e023423a84711b6236b46d985c1074a27ec36351998eca465e3ea8770885310a485ac45508b211748a48dd2885310ec21491490e3242d285dc0970576035285ac673034215ec2699149011a073403080b70d9e1f0c3b386a30d961f4c3ba85770afa466a6aec099086d1a8e03083f91a2510a60e6843b011a018423a84710e3202dc36586cf0fa61f0c3ba8767085235a46b583a51ab910a604681cd00c202dc36687d50ee211c400f86a307f210a46e446a3811a073403080b70d9a1f543b886cb0fa61acc31484750c62175423880cd003e1a8c6e490bb08491a8e04681cd00c202dc36787c30ece1b343ea86ef0d961f4c359801f034219cc33a86a3066e069c5e980fb001e001408085c107c601cc85f8d328d4702340e68061016e42d487e443b8876) (ReplayFast.packedGroup 6 0x349c03c81c3011a018412481e3016a450c81d80b70d9a1f543b886cb0fa61afc00f81551b6a42346d98713221e33f20aac155048f350405a4155803e1b9205ac1551b6205546b481550386023403080b50e32092400f8673048e42746e94247816e1b2c3e987291b560c6435d82d682ab070c0468061016a1c6405b86cf0f861c5c0aa8247066e359481e8dac848f007c339867517a9055631480b50c62175400f86732252007c05a81c3011a018438c80b70da21ed43d186cf0f861d9c0aa8d751abe091c82785651ae1091e069914c82ab02d40e187190c5218c42ea801f0ce6356400f807902aa023403080b70d9a1f543b886cb0fa61acc339906b047642346ed41558c5218c42ea86731ada35646f040b580f2070c0f1808d02aa09e41239169084a02d46b24425811a018405b86cd0faa1c84377801f1a35091e03c81c302aa09e48b58d7e82ab091c0aa81e322d2007c0468061016e1b343ea86ef0e42109468d8d64884b1b3c3e1871708de0184886415583c645a412480791ada36d410681cd02a9091e00f808d00c219cc214846f22f245ec6bd81cd016e1a6c36683f30faa35f437787710476091c2128dae8853092403c86751ada360c6da82b5012e0b1c14381cd040a0552124c1e32196092403c81e321ee3652124c1e31b22078c6c781cd011a01841248d9d057202dc36787c30ece01e400f845d228610a222ecd9d1b2a1b8c236904e849301e40f18d9508de007c339867522d60922214cd7708520ff46cb407980f2115422c845d1ba6366c8c7845908ba374c22a8607058e35fc300801f0ce618c431486751b62174419b847b0bd62eb20aac08d00c202dc36787c30e2e007c821824106321aea03cc0791b4102d6106913a80f3078c00f86730c6218a40aa8079206a36b42ea86171ab2358203cc15500f2450c00f81e30ac501e60f18155016a007c04680610e3201e405b81cd234636b203cc71907f2068433986cb0d9e1f4c3e186b30ece1c5c35184d30af61b8c30b90e900d6134c0d080611aea43a403a8079000e05bc120831902d51b8e31486310baa19cc6c78d611b3a36642ffc6870b8232e20aac0b5231e02d486881a10ce605540e68fc10af6134c3b54155816a0fe40f1808d034201840aa9169016e1b2c36686cf0fa61f543e186b30dde1d9c38b85ff066e35948be904500ea01e42dc8319001205bc30583e30196134c0a5816b1a4910a6046806103c645a405b86cf0f861d9c36687d50dde1b2c3e986b304e2007c0d086730cea451445981a701f6003c002810107c601cc85f8d2082ab078c0aa842920aa0aa46b24429816a0fe40468061016e1a6c8c682c722ea10a234dc08d1abe442c8be415583c6363c6bb918d1a2d02d600f81e3016a450c0aa90350ac7158c30b8dac8bff007c04680612115158e3398675049345145ea4155816a034c0d0867508ea05547e091b1210105562398475016a450c06983f903c6007c0d080610ce618a433a863304920e2418c832509e2158c0aa82a70bfe326a0aac3f9011a018405b86cf0f861d9c37181551b521d8c8c345ff9b32137469045639b0e360468f83a520b61374374914f07c5092623980d303c602340308d1308e602d48a180d303c602340308d7b1aee0aac2ff40b583c6432c06983f903c60684030867508ea092405a81cf1f8235c46cc838507120e2c18c85630d36361a2b1c0d3018e19d414382051fc5092623a81e3011a158c1248d711b320aa4687424983c609241388ce721de0abc6b04ce78492068406986750ac60e2418c8473011a018405b86cf0f861c5c3b18dc11ad51d8e0468061016e1b3c3e1876719cd092633a80d30ac611cc06383f903c602340308249050e08546878d4f055235ac6a6803900ea1acc3e9876319cd353e06981e300c2364c83683a5007201d435987d30ec6428c1f14d0f81a619d40d083850716018405b86cf0f861c5c82181a101a619d41c48319018e426c6b042499aee357c15482488ac711cc06980c707f2078c04680610cea353c2b18287042a345c6b28d8f1aaa0aa46874d1788f2078c00f808d00c2415468b911e9a9f11cc06981e3011a0184689d1690bff36fc05b456381a6078c0468d771af6357c1558249a0fe45f20f1c01f034219cc124806d057a078c22a85630c0e45946d684631bba19cc6ef8dd5233a15da2b1c4550ce6116422b91890aee46746e441e38386158c12482bd228601b400f808d03420184339867503c6344c1c2838907160c6419285ff0c0e36b46de82b3016e1b3c3e186e31bba353a6dec1a11b06347c07b8177020203548968093037233da2ffc08d00c235fc2ff82b3016e1b3c3e186e31f79353e03090931a59344e0f1856304920af48a1806d003e06846a78dc71b6a03dc68980d49a9f42546bf85ff1b6236f4691c6730cea0cdc3438bd68bff374c13cc46f1b95078e12482bd003e02340d086730cea078c1b0838906320c9413c91491b5a348c08085ff1b5215ec8d384d30566436a13cc1e30492068415e867507120c942b19143003e023403082791b5a348c2ff8da908da11c46c18dd50566345a2ffc6290c66153c27885fe9a47078c12481a1057a19d41c483250ac6450c00f808d00c234b468f9067056634ac68bc0b7211a465c36645ff8ce6353a13cc6730c5218cc23a846f1b9a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c855808d0382033c06186350cea109419985ff03c609c41448bcb050e081412382531ad234748588d4d074a04040dc803f01b6004c122809c84a70c6c6948cef0b82036c6784247803e094c1238d6919ae16ec1328d72848f094c12382651ba1094e33986750ac5091e00f8ce1199e17040dc8a2883c718a431885d50cea078c123826504a635a46af8d73066e354a2ffc6290c62175400f86730cea33ac6ba8d331ba6099418d8de90b7e158e5a18b7d033a28a2212c62900f219ec31a867703be0cac1ca869b084909e619986d51a55094e18d86bb066e347a123c675169e09e20f1c01f19b20cdc2b140799a7a078c13882470eda0a246aa803f1aca019403c91031b66023438c8675012e0aec14382051b620e941298d250202072c009869d0faa1b3406d80b684a7359403c8dad1b62170431486310baa007c66f81e30cea025c15d82870056008c5e586790c6a1b94195871302ca113c0c38ced14cd091e0e6808d00f219d40f1809705760a1c01186350c6218a42ea85ff0666091c38982531ad634ac6ed90cd0dab0c6c5c542538cf22f2c2278097057619d414386290c621754855820504e2094c5b28d630cf2113c18d8cef1a5245b42e0837318e9094e0468d331bc227dc8b88dd302021bba123c6350c5202340e685ff066601e431885d504a635ac6958ddb219a091c6ec42538cea078c04b82bb050e008c1448bcb050601e404681cd04a618a413285ff0c6a0ccc37186d50e351b8e31486310baa19cc3718d751ad235c46b985250b762df2371c6330c5213c433986e316fa2dc46e890e91ba51b8e2928de71ba22e2a129c6a721561b8c38982528bff18a403c86310baa1a9c855867503c6025c15d82870056008c5e582890cf218d42ff8713089e1b8c07980d5065605940b681870ad633b46d687291ade35b42c28a648e5336846d28da70b821614542471381ee11b406a45ff8cea078c04b82bb0dca0a1a129c6290c62175400f867319ae33ac6708fb70bfe33a203cc67503c6025c15d8287179619e431a86290c6602d4227825308ea01e46a48d431a7e34dc37283331a3213c418d84dd16c101e60f1825308ea19e45e580b5089e19d404b82bb050e19cc314863300f236cc6dc8db10dca149469284f109ba318a129c2bb0c0d01e60468079016a078c04b82bb0cea0a1c5e58271117642a437282531ad634ac6e48dd51a06376415a831b0202137406f90da84a722ec3148635066642ac0468bcb016a19d404b82bb050e0814141828904a6040438985250e370b7421247139bbe373c6ad8d070ddf0e9401f80df0142004c122c2450d85094e33c844f0ce619d41298bb718d60dcc5b146e58056008c31a86290c660cac273816c8dc7007c66b8ce519aa333c15a803f01be10ee85e80a083c718c4314867503c601e484181cd1aca36b42ea8db1087617040cf8bde80f31b8c69f88bb00f11b8e45d8fc08dab1494129831b1ae11aee33a831b1a5233246994563803e19d466b90d319a109e631886291afe175413c8b8a83c735e40f1856321051ade6f386790cee1ada2b1c6290c6217542b186750d760cdc31486310baa19d413286d517be37446b485bb1ae51b5631486310baa19d46ba8dd31bd216fc5ef46b78b261adc6f046bb9aca36c46d685c1087634145ef45c98b92372a35bc6730cea2392351c58317a1158e00f86310c5219d466b8cdf19d60cdc2ea8cc919c111762e8860283c702d40f185631a8e03a422e91488ac7452405a8d7903c611d422e85630d6e1a8c0748dcc8d6f03a46ea46a3866e159633b86790b2618a4319852509ce378a2b1c0e91b69078e0f182b1055e35920f1c1e31af51176855847508aa02d482380b708ba158c2b28d3d08aa42ac05b86cf0f861c5c23a801f0d46337c6b28db104ca42942df8dba8d470c642128da30d3714946d4456588aa42ac05b86cf0f861c5c06382c10aca440469b456588aa42ac05b86cf0f861c5c23a86350c520cac8228d651ad635c429284248ac719dc33d839488bb1b443da87a308aa360469c8d7f1b06361c29285830ac213546c24437871a07f200fc01f210509e66c585c11abd091e343831b1719078e15a8d5e836b41a435940b588de452203cc1d103aa34c40da8d48803f03840f190cb003e02d422a918e803f007c3398675048e1b5403c41a1871a2e7203cc0b50342459403c8dad04f236e20d0c0b503420b2c22a8606834306846d8801f03c610a633d867708520e4c21244298c6a18a419541a18852091c05a8455003e0684339845f08ca11746dc8db30aee0264389823b086e122467e8dc30372296222ec0b508ca117c03c81e3003e0cdc22e8aa323151176138867b0ce619d46ec8713053e2a92214c24700f236d46e580b500f2117c2328dd51546377a212c6bb0d6d091e05a8079048e45946d684671aae373a192c38d0d6d09e62338d56849342646ce4247816a05546bd8d7f08ca425c6c48d8682ab11548b540b583c6432c05a82cd00f2068433a838904920554153824721ea0c640468d6d064a434469682791b9a04040e59118848f09240aa82a7034202d433a82cd07120c6403c808d00c2411438d87a50da602dc0e78dcd0c0d05561248079016a0b3487b81a10cea0e2418c8385071601846c18097224a0a1c6b6820505523f8a05ac01f048e) (ReplayFast.packedGroup 6 0x7c66d43e9803e335a1ccc01f19a10e5e00f8cd287230b348784325830607fa167cd2f00e10a4604680ff036e068a144c585081645fa142c44709250a0e1af829a84f3068439142778556039c67942558e561c82129d0910e9d09262bb8579095614fa123c3990cfe0e420aac079057e19d40aa838901a219cc3188629048e32f404e82650c0e17341248dac848f420c03c82bf0cea05541c481e10d35055603c82bf0c6a18a433a832f03ba0e140aa82dd2091055604e80790c5218c48418155117617546d68673227a094a0aad083057e19cc318862904ca05542e68dad048e1494129ccbd049317dc65b42479ae2361c6f282af0b7a1a7a122c7510ee5078e3e986ec83431f0c3868222816f03f40b8814c80f3458c03c8d3c816b096404ec01f19b901e66cf867b00f2027433b8397016a095412e86310b6102d68a1801f0342336a04ec079003e02d404e807904b2007c675801f2286336419b867b0cee46841278395016d027603c82bd21e601e400f809d016b096466f409d80f2007c04e825919c5027603c809d04b2078a04ec079228602d412c801f19b20cdc04e407980f2420a075c04f1f6901e603c8d9e819f0b1c30540b78cea0cdc8ad407981d601e482a867b0c6a18a433b8397016e033c6b58d9300ca0e3407382451bb2077c14240cf816e19dc33d8079072e18d431480cf03be0ccc7e19110819f01e41298424816f19dc33d8079072e03ac82a81cd011a007c33c8673019e338c6b58d931bb601941c680e70aca025c1228dd9048e09242bb859704f21c143da86d121ce02da124c4550505091e1248d02848b376c0e6808d0ce619d48b28687016e306c5d386cb033a1f4c37f82010b02375a067c6770cf601e41cb80eb019e091c129827704890a16199911084ef025c82a81cd011a007c33c86730cee0e3407382771aea335c86e82850aee165c13c87050f6a1b4485580b6850b35d423690ac84ef039c1c681cd011a09dc231828380ca410a13bc06501ce0e3404b81cd011a007c33c86730cee33ac13b85770b2e09e438287b50da202dc22f8dd284f315f4076804900d2080c0b780ab0912021a13bc065207e3712122d0550ce60914069857b09a60e340738277049233d213bc1cd011a019452881b91a12118c05b86cf1a021f0c1d285c10ece0fa2129c07901d617fc12986770cf60e5c144838d0c6218a42ea8dcf0b823092129c2891bcd09260dc8a50848f19dc82a81cd011a19e43398d61049236741448d99048e094c2bb859704ee36442e090a1215e090a13bc0970cea0814103828505223542121c0650485094e03280970cea034c23682871b2a364410280e90f6d091e03281cd011a19cc67c80db016e1b3c3e18767048a034c84f4245812e19ec33a906f0505033e33b867b00f20e5c0759055039a02341678245019e06840348247012603b406a846d2156094c19b85c920fa158a129d0b71b15091e33b867b00f20e5c19241a1803e19d42148cd8819f01e407586770cf60e5c12380cf034217fa067d05504f2033c6b84245a0aa19d46b08d77228a367445e8be517460da413b87d50e2a43946c841558c6218a422e40eb81d601e482a81cd011a09146b58d9300ca0e3407381552085091603c80eb058e43b433d8097058e19d41418287042a0a8c102802320aa0734046801f02aa091423a80d501da1a9c66d42458cee19ec1cb9055039a023433c86730d461a9c07680d508de164c85582531ada09146b84253811a073482a82530d9e1f0c38b907f04851a9e00f8cd701ce01941c690428d47007c33c86730cee19d466d8d9901da149406a846f0b2636542c18c1517a20d9465a40eb8f7e03aa2ffc2891ae1091e33b867b00f20e5c6af81a1048d03ae0758da28acb360419b8d930cf619dc33a919281d701e433d86770cea0e5c0758d5f1ac210a619b919081d719dc33d8079072e03ac03281a108520cdc2b286752321159603c8d8c885319cc23785770afa19dc33d839720aa19d46bb838d01ce10a45d181cd011a067410087050f6a1b4485480b6864b19ec33a829f0aca35dc67b81b9071a2942139c6d1016d068603286770cf601e41cb8675034209cc1928337232210961448d98864b026c33b867b072e11e482a81cd011a35dc6c3907b01ce0c9423080b706321b3c3e18717210909ce33d8675053e09cc19b8aa10ce619d467c8d990372149451c42738ce635dc67b8d8703720e342928a4a8343007c339867519b2336c7db8337034103ae6b1807920aa07340468065084a03ac19b820d1b1a09cc39287a50da636942b1c45721b103ae23a86730af6134c82a81cd011a35dc6c18d8501d6158a2b2c337154d158e22b80b70d9e35fc3e183a507ea4552212c06520aa07342128337041a15946ef8457011a36640758d34884b361c144c525085109e603281cd011a091c19b820d167e094e1298d951bbe039c8b0425388ae03a405b42478cee19e42c986731aee361c6c18245871a14942c18c1480f301e484141e3803e33ac7db8ce91a4633645e58bd3199d033e2928d230d6d027633b86790b26007c33986751f6e33a43518ce480f3367c314807901a2452431885d50c6a02746b58ddb219a09e406891491bb6433431486310baa19cc0ef8dd90d0e461465c819d1519027603c80d122921c6431486310baa)) (q (ReplayFast.packedGroup 6 0x51425184c902ca061c08b88c102de05246bd8513059d0dc61b98940859f024c04b88950eae0d8c1b88d83066e39441678e069b07024c04a8e411bf6360606d803500e644fc38c489591220f2444a47578c8e0bb41838757063d243e4878509126935fe44b8509114135f624488949af7025c04a8ee71e5e0cdc7a8439b86ba0e6a6bcc1b91cb135de04980951ad135d632a8ff49ae739cc0de8e42916b155445a4d719dc235b672a81bb1d1135ae0498d6d1ad635be0dc8e549adb02547708d6b86c60da44624d699d263b9c0dd8e589acb057c10dc4a309d9086610c821b0c79358604782a72229357e07b84949abb040469e4d5b82f6054a056c0ef051a02b26acc1d9068e06b26abc6490d15013602680868fb31f643e24d5580d613ba6a9c6ab0f992dc65b883e29aa3446c2944d4f8d221a0a3c9c0450f25353604b82c501a9352625c851a8db3101c25c86d900e5351e1a283808db31b640964d4182223eba69fc6790d6934f60318db69a6b196c31e4255854e0b5c12a91349a670a9c104827487cb119c2dd83e49a63075c085816c9a5f03bc0564d2d9f561a22695c49d09e612f2694c6d10fc50e6e16e839a9a4f08ac1874d258d261a0a691c54909913486255853a828f04140d64141828e00640a04d1f879616ba68ec4c90c6e16ba68dc4a5205d346616283869a2f12942644d1580aa110c1d483d89a2719ac31585b09a1f18e42da4d098d2219b2683c545094a132a682c2f11fc114be2ae852e9a0712743c084ba867b0d9419e4d01846e0c5267ec237062d33ee32e84f099f319741964cf7879a128c2664cf584620c5a679c2e519e30da418f4cef8946132a676c35b0d0533ae177831299d30f442da4ce78e921cdc87d4ce58cba057c1964ce38cba057c2754ce1879a16ba66fc5a100611086042842099bb127c66dd00b0f313366162838499af16842cf803099ab129429c4cd386b21a0a668c129037d333e118830e99930b9c19f4cb7842a0a0265ac2dd072531ae3e4866698c7127c2964be58a8e14fa5e9c05501552f466ae91ad07523f1a5e5caa31dd52ede3608764975b06f404f4b9d808210ea5bec03b07e60f945b8c1b500e52d8602480aa8adf15bc25585388b2b075c08581ac8acb14cc2b2458f8b2a19f42c74b4f82220bc40d6414d83a20c6c0a64b3f8956150c2b38538954b064c0b24aa3835a06c4089853895430a5c3414a8d857e0b82373c08f05620cdc69a46a38a96112a110c2210d461b9a52cc31b01fa181c82b814c91670c6c4594a29894613224fdc6b50d32088a4fbc2ef061d239622d86ee8bff17fc03948bd83be059245dd08720c122ce03280b70dce41343034279808e09e23d6c0d9006a1eb23edc0d9006a01c23ebc54d0d05068e19b81cd03451f5615f81e10e251f4e0f087b48f9707fc34e80128f8704fc0a38107061d1f06251902e8f7f161424147bd873e0f8a3ddc10302d90e460ee806b07211ede0ff809f0d821c02167c03503720b3a3dac2cd1fa51ece36d86c28f6345cc3d7cd3b09051d7686f86db21221d74039476181ce06f401e87608f5b17fc03841a183421b0a3d3c3050e6a1d4c1c747a58b0a07fa3d1c0bf017a0e123cdc6ef20c11e4e25c812c8f230bc417f813c8f17053c8ae81a48f0b0c6486d477da1be01d23b9c5ad04d91dc616686088edf0e7c1f2476d820605923b5d0df22e51d9e86f80708ec703c422380ac8ec3027c89382748ebb04b427a814e84f3082413c82748eb3073c37747578e7a1cca3a8c6d10b0d17fe35a86c1013d0cc60bb85fe86530ca431783308e9f42bc1f2428980c20a2221dc08b08751d360328cf08e83036c860473b81ca467a395c09121191ca604591408e4b175c71240b7838a02da391c1c51a291c860e2916e8e37116467d47198116443a38bc01f1f6d1c3e2058e2880eb018403a407180c201c203bc06100ed01ce0308072834702340d1424180ca0902050c08b014109d60478274834b02340d241a7811a069a1f2c06707c9109e048842687c7019c1f143e780ce0f9a0a7c063029d0546031815082a7018c0a9414d80c6053204fc08b013d028e04580a288570244215470d8f961f02385c7cb0f611c163e5878a8dfb1f2c3a046f78fae1bda37dc7c30f211b6e3e186da8ddf1f4c82e460b8fa6182a376c7d30edd1b963ac87568dc71d643a646d58eb21cea369c7590df91b463d787ac8d9f1ebc3cd46cd8f5e1e12365c7af0df51aee3dd87b28c4f1f6c31346b78ea21e9a353c7510ef91a963a887608d471e94387469f8f6a1e4a34ec7b50e0919e63ea86788d371f543ae46998faa1c2a313c7bd0c4d004e35280128cf31a74009460b8d32004a167c0e100c20b3a303c06513f517fe080806320f10a460e182908b931954336459386ae4012219c099086502be04980ae815b024c0564435813210d221cc099087109460368250850f025c1434281812e0a021a6c675069914ee339853a8a7b19cc29e453f8ce614fa29cc6730a710596035816482d701ac0b5416d80d605b2043c069010d02ae04980aa8153024c054416980d605a20b3c06b02cd0d4e33a8352869f19d41a7434b8cea0d2a2b2c0951f4d06be04a81ae835b02540d641b3812a06ca2a0c6730a81055621181548ac701b47cf445d803e33a222ac01f19c510a600f8ce0884b) (ReplayFast.packedGroup 6 0x15f46d2806b00d236fc28985150322205a6dfc47f1b7e0fac06680bb00d2373e24b8e2c9b9b16742d84dcb8c6e18ac2764dc9909207d446f4741811a1d026e3c5f70d11371632c8da89b87125c7c245d38e6a0c2a2e7c5d30c56173a6dfc47f07d6033405d8dbf08fe0fac06680bb07fa125c7ae4dc182ee3afa6dfc4971ecd36f61f58d7c8f6706f43d94dbb837a06dc7224db982ee39b2550c449154136de32086889b6b12942b94db386ca407a6aec1cb1ab936c60648021035d1ece04f87b3025936b66d68e0e9b5f1a6c35a4d9b80d601a46cd4dad87f2100c7ab4dab8d6641a41f14bb7976e027a468c65711a11e9e17287a696fb0e7c5be4da980d6086a6d2c0691b4238546d08da49b4f01ac27780cd0176125c7c98ec71f0e0ff426c88ea9b4b01ac277806d1ede3d847608f1907fa13644758da30ca6249c2df85f31ee9368e2f9866e9b430334064806b0af215dc32a84ab09d9367e03580691b3b384c0bc8df69b3736546f7806b00d236660b88df69b2f008400a813e9b2b05dc0be8e689b271a346c8c7510fc5363e06580c900da01ac1948657065e234417b83849b1b0da48038d8b871e1b943f249618e6a0c1a419c83312c13626409880107be20226c3c2371b0b343c1874d8380da35fe2ce85d09afb033405d84969af71ae43b483f907c600240394d778c6e18ec10e4d7385ee35be1ac834c9adb0e7c1f783e2856f081c121c2b704851df6241877d0ef135ae02480ed010d2f2e22183a9086514ce2998fae92cb02ec05c83a900b200c22b7c547085e15ba3c5c1cb020206dc0b8878a928325043a549618fd6201409487f090672584410812510652586091812110d925260358167004e03524a0c6cf0a5124ee32186629273128c48fc65d0c79244e34a8fde9057187c310882a92171904331489b8b3a226a483c2f502660c521e7c5550a4d0f061e083cf006123de7ad8e1907e63d8a473c65311a31a4c33548ab9156217a418c093012e20c2455c093012e0b74451c22b053922863c484e09137178c2d74897874a418a448c4890b2d22360428190911339c4432c1b91c6d218618386d50fa2199a42dc22d0539214e1728121060d214632c84ec90971524677484786e60e0a41ac7c70e6a4412403c49f09790b3e04c80950a8a0b3a3f9c835108e1fcc0948806908f048c090886e906b1fb44118125106919463288ff6905712f418383718daa1e1a167c4a50a7d0a7e04980970541092616780c50186092414f8389004e030c0b68d7506e2212a2a0c54f0a510b3e14f82491182009c061816d018a0dfc167882b10960bb404c80950a821b8c19d819d127612ac5f289068a8302543f28541127620f60ce8ee08a83026404a84ab0a8225942a790069057031c06185c90cfa1a444a085771056211c0ce8938905702547748eeb0b022522167c027018605b445285c90d220b3a14fc8c1103e0924460829f0d2620aa14fc0c3004e05b412485c910c20d740498097053d20ae452837312c9207e42d88ab06ca2232124c8c1049222244514249903e092406180c5071220aa14fc2dd053d20ae340867d0729207e12488c1103e20ac446483184560a82415c6810126025c429829f05420b4410f838f0ea61cd4882822b10c9207e124868111820524049809705da191c4158831063e1bf43aa838f05a20a7c40f482b818603141bf8371812635bc04a8ee0859f20ac44681f511410926061802702da250446080c504920b3c41e838906e12106323896086e3030c013816d1282226c1b880931ada2102167c0c3049223040628095059e0dfc428882b111a067445583651dc12146428885b86c6239a428c847033a210604980951ae50b3e061802702da092467788c10292031442086950b2e16442a7838910b621440ce8891059d214632382ed10a20dcc80f86a98d521f7a448c093012a0674448891f06e635ca448c19d093e1434294879d0dc643e447b84891215216e4158897033a0b3c2868d7d11212106061802702da092467788c10292024c04a884110b635fc6b4485b804e0524061816d19de2104468891306b60c5c115885a91a3191c176819d0292234401380c302da33bc1b98d770a12247a420c82b108220d42848bcb06c235ea5e5c64705da2582167c093012a0b3c73b4913812a21044898877033a04a47384961863e199c35787d091a30cec3548748859f06f47244249818603141c480270186045c0b689411182052412488d111360b3c1ad887306e21d5a468c8c111a2258441548d1849223040a488d112c306744b048e786e6239a4b0c0c3004e0594460818702de02546bd8d831bf60ff477148d1822e2344418835b10461d5c1b9885091a30d8c3ab882306be207a124c249013201e434142cf9136234441e424984920b3a468cd6b11a10b3e45188471ad6237434a89488493009c0618165022e05b44a088c1059e04e4124882b112e226c0ce849f0a1212f43bf879512c2243e2aa8528849315f44a08093012a09244878371107a3ba40dc8e609283026404a8895895614fa124c24911130dcc4b042498492067441a85091af509262be809900f2031c06180951dd216041248bca859f15f404c8079004e030c460816d018e005c04a8145094614fc167886510e6208c0ce888904920dcc2aa8bca859f030c013816d002e))) (q (q (ReplayFast.packedGroup 6 0x2d860768b609baf012c0818187027d3756252853a9b43076c0a345a58b4a00c26c3c6411f5a1a2245dc3a10855105e07a8417010d0cc60e5817711760cc26b0c4710a6a15da491c35f1b0d180e10982508c031804069860292233a146f7825f1cf121d614680550151203e0278415010d1f9e3f3891109fa24323f3c50909ee248a3b3c80f00d613cc2848809102e368427742438b82090a396c54d099d12ee24f84ba884b405c34443dd8e2a09021edc535035d0d060e280e71a7908fe89a91591ac105ce04580911c9d017e03584ef019a03246838576803f007c034805f047e05cc0ba8e12847f0d0403580691bee0ff475f405f884a01a402f8341047e21d4709423f803e01a402f83eb047e37ac01e806b1bee03f41ed81c51b9e134c3619091029d0f6e034806b00be37dc1a0801f022e06246ea8e12847f033405d828480bf017c06c834107e60ff41f580cd017610942498e59088e3d6202fc01f006e01c43b386b3210e1ad400f803706820ff408b83eb00da01ac034805f03121f9c1ed8ebf1e2e1cb405b81c501fa3d9422f83a5047d0f6e034801f022e01ac0c487e70d66421c35a834107f200dc036805f1d7a3c5405b81c501fa053c1ed83dd047f08fc33c4a5983a613740a7423f847e1bba3b3c34107e60ff47ac472d804a00541a1c43d0476341c1ec4341884a01ac1a081c51d750d061f580cd0176125c6ed801f02fa038401b83410ece1c0a1a0c57d1bb6007c0be80e1019201b4035802103fe06f43968e4d1b7638f40d68dd706820d0c72f8a591ca5375e00f8ddb0e5a06f40be811700d638f403484291f76399c0c58e651aaa377a396c1b7019202ec01080150156111c21f872d1bae37740d74ddf89ae20226eec069085202ec00a80ab087e111c2a580a9022e01ac0348fbb0a72062c268863b1a0220ca6ebceef080e3bca396c0bb002a02a40db817d01c200dc064806d00d6017c010829305320d640d68ef11d9e3b6c7778ed51d620e8439680fd1bae1ad26edc0691c1d373e0de8dce9baf023c10686789b9f036c04f4dc59aaa24b26e1c6db0de11ece01e80db0f6536fe31b84ce8e2f01b432c85d08c67153c06680c900d601a401280210c6618a43398399235e40c427884dd0e2e24826dac31b0e41369e2ce85ae9aa7354c30e4d9f840e09026cbc5f70b8936260358fce9afb17dc1b48d56929721d470784071ead21d61fe83ef1c19162e3228666898f19fc2c8417b8c6e16d200fc01f0a9e3554035806902f6383c6fb8e13032237520bdc54f1aaa01ac03484c71ebe3aec26b817b03222022263c54f1aaa01ac03483fd1d7e13740c88dc11011109643a8d7d07fa103e1fc8f66880b0ff41fc83ff1f29007e6c48405081e252c21283eb07f20fcc1fe84c70b16007c06580bb00d601a401080150d0606442c482e106b604f22c4c021002a0d7c09e44c7898e3e0c2c48f80884b103c4a583fd07f23d9c207894b07fa0fcc7ac840f12960ff479c840f1296109422383fd1cb2038c1fe806b006a028436190df1b8201c24a5c40f129635f67af8d6588163d724a5c94b1ebd34b615790c49297362420783eb00d601a42038f570322365c1e88ddc928719746b2458b92860fe41fe8f6f0b163d9a4a1cf5f1ec2102c2c58f5c91fb0e341c1440f881e21d244ec7d92239131e0128015098e152c1ec487580d2383c70983f51c21103e202840f00da01ac034858b1c1e38046fb8e130322367c1fd8dd50b92206440b8641223a14343e288051f56371434485c1102510961f58ddc82ab01a40aa84248b87191c8678ffc8923008400a8144881f01a470a4155819a01b40348025235e055422a4405880a36fc1f580cd0192103c2e183f907fe0ff424889431b8a15e46d3449187d601b42488d7d1e4d170e2078dbf1b4a252c03485c3113a250c2ee88751c6522766d2894b07d6033405d80691b8a248c2808e33092e1c922e1c40f080a36fc06680c900da01a42eb88751c62380c24889431b8a15e2248cda51296170c2e086630f8a34b44a6440f880a36fc6d2894b07d6033405d806912221434248840f1c420fb46e7440f9b7e36944a589110a1a01a424883eb076635f4392840e892336fc6d2894b1222143420283f307fe2444207cdd70cd110166df8da512960fac06680bb00d2227420289110a1a389c7be84031b85101644e8069081e389c70e840510e9103e44e83eb019a032405d840f1f163df42018f850922153426484a31b69103e2078874913b36fc47e83d11b4a252c488850d1ebd21d66df8da51296362428c8501101e248c09c8da910ea253432e911d113a37663e38db18e6a3ff2206cdb1081610347c64db19f0a103c7c44d899b1201a46f88db11d3e102c7504dd78f8e36f63c084c29b6301a46c48df11d4601ac73583eb019a02ec6de8ea1031605ec2038e9b1bb2202427a88051a0e36c41428dd69bb301a46f8806b1cd63a840bd818b004a0054425856707b236c42238dd79cea376471c4d899bae0ffc1fe8eab1bae0fac6c48d7d07fa0fe47534d8987d6375c1f983fd07f2376c03580691cda062c0bb85e51b11377606680bb0925376e754884b0ace3a9c034806b004a005474e8e6d03160f640bb84471b6238ec73b8dd983721faa6ebc0691bdd37560bc84d91011374e034806b0315374635686629b7f) (ReplayFast.packedGroup 6 0xda41c744e18c9613843444d518c9615742508d510d1115ee060857a890f122c24380d48d63153c35845a58f822ada2d1c5a30b4940ce1b0903289c31e342704e458c823912635d10718d61f7a450c8a10f89429632e9026a14744ac24150a18f2a402211fc2a7047d4016323900486e30dc42605097a12e1cca84fc46d0ae5427632584a10aba35443465095872e40047ef5093a12630d427f89ba9883425462084f9137d426e28a8c3c9abf357c07b80d305c112b62f885b2876312b41d845b3846216ca84cc4ad0c7941468288764a12f1e54294509589ea143c4ed509389f614544e7508f8ab2371a846c3c10b5d34667f08d1906990aee15d834aa11711c421a4ff98a223fe2842c60b0eb60eea815c647205612ea840c6f300250f6600d802f07b11396272863c9a6b167469a490f893e243a83fc2330b6d41f61e285b4a0e341c4830507b8a12143428889bea0f3193434550718a16143c626506f991e144c61f506d970e141c5af4d4385ca191c18e4b09a0da302257fcaff16122cb42838b1a95ff41bc6a1851315fd41be581850d162d41b62898beaa0cf2da42868b5aa0c327b44e1850713ad397e00f88009ac3419c6b08e5f20c13e6e03481909f2b3e542c18f9aa0d70bf41a55067a0da41ac833506d98f632342808c38a0d713dc2868c40a0cf313427a8ca0a0c331fc27d8c3ca0bb190432386431719416e2d082250b6941562ef8b06a0a7177c581504f869a0d3c04b82fca09b145c27e85131379412682485050a323102824c9bf0a02276a823c0c10ae50bf617e82ff006141162d0821c9f0b3e14228412d825a414c0ff503f875210d281ec67505fa168431e503b8c3e14b23a8c4fb0ea140e62ac84fd1b2236da2e6c65b049e16742f285cca06714a40ca834c9b17362c3454de186f23782818c55909fa361a473c5e911cd40b62f48fca9a2f151468b4439875210e280dca9f10a6261a80cc4fd0a26310a80bc55d0aaa328280ac08704dd403e7f0834d058a0a02805c5a1044a16c263ac6410c8631d224cc49912151e9e1b487a6a00b0b9436f90189f9b093c7e64ff9824a3a7a7fbc12313293fd62ac86888bbb0f7c2ee85010cce1f3435d85c499bf16dc2d883d519bd3fce1b090149c6338c46954fb58cb63ed27f1c0fd06810eb61d68fa49fbf0b941824fd386aa0bdc1bc834c9f9b196c6f04fc38a123f060948e9e9f7b0b4414d4fb78a123a7a7dac24f0ba13a7e4158e9e9f5f12cc0d5853a9f5b04a47d4d00f09813a9e7538b329f4f08b414d4f9f89ee327a1d6c2e52225044e1d681131fae46b2669c67519a53e4e06091ac8bab19642ea4e4386ba390a2e9c5d30ccd3e2680d86689f0f1a2430785869f0b46b423584529f0703441c34f7d8c3e1a327bac1f512f11d263a48c6b8c8231aa692c35d1a493d96082813c9eaf144c2808c9e91e7007c4794f2f803e2322793c1d907093bc61b0831c86130b941844eef895a00c2775c64d06d21a2a771c3af23593b867f98c629db743ec80d911c9dab17646e38e279c4e1f7a49dc5d912753b3e2ef86629d8f0f2c44d4ebb876616ba758c5f70bb240ca755c1d71d53042c0d74ea786d22b5a751cfef160d3a7e3338d458f8e1cd43c08d449d370ecc2da4e738c360e3a735c5e10b3a399a734c5ef1c0d369e2f08da69bcb0b746f24dc78c92371a733c6530b9530962fb8c249ccb17dc6484e61825204944be4d4b8a16352a72fc4fd0a2630d22e9c5d30f8d0f3e24f83ce9cab00c417f840d895e18f2202c4050819394e372838e9ca333042aa8cba9c9f048c8164e4d86ca1a2a3ddc7bb032133266648fff220939163ec86669c870b741514e3d879616d271dc5e50b6138ce28384f3188537666ec8fa49c631e1c36a8ffc9c5f0f54714c2390b69389e3e4911c9aaf17dc6ab4e25824a04a44ba4e1d8b7e361a706c22d0b6921ae00f886a9c0f08b42db4e038a0e142462a4df7845a16c26f2c22d0545373e27d8c7c9b2f17c42db4217842e0b0c1434d7b820a05126b0c5070a1213cc6224d4b8a0e13cc4de4d45a01e12f26a1c5070a122c2269cc5090a16264a3bec0e50ef92a9606d87b68dcf077c55241cd839a1b9a144c0e505110cc607083309a6f19246cb48bb81ca35ea43ac4ab19c50c9607083248ec30a9c3b044e38c8a138a3dac0930f691e1601f80a08e57037c04f452f894214ba38cc45f0e5518ce22b88ba88bb076c6b0445583b60f6a214c0ef10e9017e425805e87d300f46e7439986b63fe21cbc369200d0e2607880aa816f018c05b415581b21c62012c08d012235146a1808f1a72450c69b918d1a9618c43148de4804719d401180cb050e00840649031208e01ac0348399072e040421480250ce603348d6845508be055403683e9055218cc22e857b09a6072c03c80e70f0a0e226eec2f11bb914ce0ed853290630d7c4184df18d2217222b2c1db0ac937ae046808f199137a605f80c1050200bc21a4de788ea0b1c06a4de58b8217544a84de38d5a3ea224dc08d0122126c252852d1265378617b832a9bbf17cc7e64ddd86ae0d2a6a9cd530cc5376e31d832e8f7705ac3dd81929997015c0a244e389ee127427147258a92132a327c64f0c8a192c665470f98ae17dc6284405880a1c92206c4051c5e1c3c7194405880a1032299c1130a651ed603480ed0f69)) (q (ReplayFast.packedGroup 6 0x156427788708cb7142c06680c90cb6134c417857911b20c6431f86670fa21b94036806b00d2222c1c782d11749222e036806b06c20ca2417c63f0cce1f147d5888b105e22141cb8862905f222c4a2863f03ea20bc0358069121a209a445c82f0a1618fc035806910ce222c486c2e52042218232dc50b11b2196c4a2863f0cce1f147d581f5104e0e5c426465b819a032432e890d0af2196a70acec102ee3852417ce1d0a1625140f781f9105d38764a2850b0fff1ffc0fa87ea921b197449745cf88ce081c3a7450b921a033428580c90af2173c7b74919803e23aa32dc06d1e523e2c70e89270cb6226489e8e44921b142c4868918a27b01b40358f2906363b2289cc3611c893b2e06480211d960de40d64ecb80da01ac194491b833a44e2486c94509fa1f9a47cc1291ff922c600f887911d51f9e00f88eb0c5a1f9c43cd02f11f117ae173833a8b9f153c2e789190a16248443c892f121a22c4173863f0c5a246c43085eb106d246e06480210fce15140d6853a921b251428588791242173c48c863f106e243443682e50bd61604430490d80da01ac89e48799232251427e858b0f8e1e04285801f12c6156449085cf0c5a213443c8d2b123640bc4844879822e04a4683891a8bd704a408b8d071219173e4a2850b10e203340648579110a15647b089450a1621c44428559019a03242bc891909fa01b4794863f00da387443c865b10c6228426d85eb0bae173c2fa84248bd701ac76585eb10d538762e08e1c9143391418d88a10b15454e035831b1d81454607081fd127b43840394921928a24f42ac85551241453640c8559101124662858945003e24646d28ddf12c723ac2ac88f49233142c4968945019a03240358579114e23a67b08ec109b23dba453c9630ab224b2436c8990ab2229a285c62d0a1624643a1850b003e21b44744919803e21b41e888e890db03340648d55225a15da285c655128a01ac0348021002a142c441886d0a12452c48c87f0a29701ac8a4c069004200548a6450b928a142c8a584d3071601ac0348021002a06440a188050a12007c7498e131d7e04a48a4514d828a063a8a5c9450a1601ac0348021002a05bc28b8919828636e2285c655128a01ac03489190922374c40b850b1b71452607081c503fa1c0c86f909100e600140a751458a9e1f628a1cf1109ba3c628a0c06d00d618e4315832ea27b0de4194513b9c0217047074d3f9a7e01d289ac4dd09ae3c8a898cd030f8d44b61e68d169bcb0d746f248bb88b222ea3dac17122591e160f087b481bb03743c24d998a8636623aec1750eb91d3e2e0874f048544b60e290d2a253100c01d807296e305dc45d83f91fb61c8c007800516e135760468d5ca24f15242cb5125824243ea693c35f1a4d447e1ef8f5ea23716bc80583c0a23304a487d511786be1a0a889c12110c14446042910f82be063a3ecc7d912150b6e15182a105b60a1a886c555200d442e049809908a1440e04a80990a7d44060b084eca1fb0584197440da0c2103287bc157065d3ed62ce8fb4a1eb18e4315832c843b1684112824b043943ce197832d049a0e12878d0730d6932963208ca4a1df153c2c8499786ca265a876c1e10709308607a826c96b32d6461050178b42089c2d84c9da02e327465950998ae211da5c9cb931859329e17b90a498b7197484c464f8c9e329a216c42d0b19301e28b8c5a97db301c27b850d17d936662b38d209b2b36546cc8deea1d30f1c25384cea1cf025404b8fe09bf302646fc50e583c20d3286ec36506754366236857895b70d8c56d45d18c5a174286ac1d702cd434602d85ae8e5701043954df9875200c25d7cdf9175e14345e04df98a1243426dccdf91b7237ca869c0fd029d37e60b8817d1bf1419e162828696b3419c2898b588af702f42bd45238e8e1b7c291833a994b193c6524cf38c9a33ca5c9cbe706c62e4a860c4ef1ac1247e177891ea09b10c42254fe39ea23dbc3438f729e97422c29f434182020d0247ec8fd1e952d7e04884631fc52d665ac8b5b0a122d7a5abd0c116ad41268269048a1a3144c5d450cd865e043e087863c881b197420650b185e60bd4018506185f2418284dc06d019642c23b1c0550ec541c60ef8190a0c30bec0184f3b9e7626ec28b8c389e77144428489be884b19042124ba59e32385479d87211d812d5e5d2837316ad32762ac8c9c929b41c4830909b191924f64a6893d0aa224ba864c3c1218b197425782fb0c7941be250855d202141b686490c520dd1eb670987ad1cb12cf61b28369167930868368b6c96132c245fb8c0d0a0e3082584cb090a1a14245f850c998b232642838cc4a18b14342848c4e968f3bac5a3868a975714345d550939ea20e3479c49ab86c626aa6a5cd4b212527862a889e096972e641b98b4aa1830da45a3c365168d42fe08381090c7922de17d832a916322dc2ac88b0a16f20d488e50b180d60324857c3850651329e3218ca69c4f08b41504bd19c4e36da287d0b709ee14444ee44f9a16242bc28784f9188910b62278bd1085a3f5285ec54f0912163a4e7c50d0a32273a85bcc7d0a0a275285ad0b50a1a13dc62150b59876140463e4c0797d6140460350b198fe275c2818c3ca15f270c27a89de917b13b445e84e6830b0fcc0c24ca58c923292856c0bf017a0e1a855c14b1d7d42a62a78396a14f) (ReplayFast.packedGroup 6 0x2d02514c111035925565b78bc706c6303a4a9cbcf16f20d8c609402990be08b419080290bb2254a470c2310641230e24e84f7097922962a683d122150b3e1e68a28802f0b3c0138017027d225e04980970cfe0a8242dc1771d710d4632b866e8333117c44b4197832e0664831402990b600a42eb835111a225721a8c0290bae257406280b90126025c71f867f1c4e0b82014c5d7005216746fb885e8053024c04b80950bae217c6f28df7045a18e431582a106a219fc33580c501860dfc0148251114a2384461895506c6309a6cdcdbb1b35216e42f8093012e216a835c5430a7d36fe0dc81fe9a0b453c6d84cb586ba32d21a7c097012a0d641a74357812e02541ab8d0497cb15341e88dbf19d125ce01684b117ca25cc29c504f86b2413c13f906aa09f00c40d5904e9c530f5c7145065854203bc055503f8b42089c674502b85d6046c1834d0b851a342a810d13f02a9083e103820f06093fce32390cf1fbd3ef6834878e836b06d44244fb18d820fa27b7c1b500ed3d86834875a9ea7111c5e94bb781be2edc4244f2981ca44a2765c56d0b213aa67548d189d9329d40928a188fcf01143f34ec39e363b0c18d8f529d83041422a4ddd85363fcc6ee427186c63e841c782711f7939d66d08538815f01440574e6f822e33ba720c54d07a21322206c40d006138fe32b866a9c77076c87242e985d20c1a100c583040138e603080e304e70a9c1394e3582be13b26dbc5551b6d04b607e81c50259073619b8463039a2e8c0fb89a69c3b128c6714e098a1240aa6fac84b0a92375602c84c89b9311d48c74dc5820a042429d4d11837a34426e0c1bd036e38fa613cf4d0b7e3c325a9cc2717420dcc5a94db989b21ed26d8c1c701d21a82163c2c7050d36762a684d09b37366c71c4d139a2638d26cdc1b91ce9344e0dc8e6e9a2306dc720474f87de0e7c10684670e9d068601f81a101b91cbe34e872e98d736740c18dc0974b2e940c181771d6d2e966fa81791c112a16080814e936310f44d84a4f89b2146a4fec03500e526c6235903e92ef0bb419d497383b606b24b1c05b12af0f1c018425584120952497c44716c124b60dc803f013d249e21e84929243195c6d1490d950a25dc0fc8a4e8f4b03a43d249098b3a17842d8416b8216435200cc16b02d202f400c8086920b1564474c8e903f207d44b948e9936207bc52448e391c6308c4dc81ef14a9238e4718a8903da27ba471c1f903ea25f23dfc3f50f7d237e1d4908a8643167471d406580c6019419048d98bf6156c34448cf820605a2356cfeb0d5a162a466c12113f9232632a866e9163186c6c648a78462229c187867f1a25229e31c85b0914313f46354899a16200c4097831091270d5c18a43af8c6e14ec29f83af2115222e2b081a520e61e82423c5f70bb2211a3f0c6bb0fc1221611889f69107239c2f788d10ac609a243ccfd509cd21c627b9131201921b60468001000a4192354c64d0d52401a009c3a1008e004a433c0611a21135e01b80ff036e03840d290f100e5074e0e984d721a5218e2328d6c909b116426c8d6c8587025c16180d49093117c1d283e2906f03fc0e181a48bff101c2ff48278b02072419248218216115236cc0370db11f9e1cf83ef09720ee2219c0f108d610fc055801d0865196e2a28dd489b73c5c18d8f5086ef038c03a42538792200a0e8c0cd019215e44a2806b00d207440c7825306ee136c40b850ba29a369226dc4ff1b710dde0358069031e366c404425380d601a40c782531012145c6dc425380d601a40c784fd1b7245347b741d183a224bc4a2806b00d2094c27f81911031094e0e8892f019a03242bc884d04a507460108015028a0334064857904d601b40e889211b4a0ddc438892d09b6226428591531e31142e08b901f1b621f7226dc06d00d63d8478c832922820d8444e8fb10b7e249a1bbc1d112420334064857904a701ac47441d1928a0334064857900da01ac25285450a76142c6d2865b0c96074444184fd1f163ca476484db1142218c4108ecb03ea219a0e8c4a504d625140e88da511e640bc48241d18c9612942a2853b022e0324036806b0042005427e8f8b1e523b2426d88a10fce07d409e81ad02de0cd44308e4505d60ad40e8814d04a60dda3f3c06d094a151429d80c900d600840d6882705ee44e4199465b894a22c2285c9450ab2129400f887912c509ae1358da50cb616044a2426b8cb6142c4a2883709fa1424289826b119e233446487c1119509ae4a2865b106e13f43f389450cb620dc28b85130a12008400a865d04d604f402f880484d735542a7806b00d2008400a818b028a2124135888f0f82224a424c8f50f822422135c06d00d20da46c6889d05a2175c135888b043e425241bc50b1b922512417d00121f5196e285865b106e36944a2882f03ea212241bc50b0cb620bc4a280cb0192153c41b8dc50cae19541c3886d125e0da47a848378cb625142698837114d21360358f5f09ba3afa41bc9450ab2134c036865312ae007c4b185f31ee23d7c2df8f16905f251446f8da50caa20da32dc50b105e196c2a789451aaa20de467855911c520be4a281f903ea1fac4a2865b105e18fc0fa883705ca218408b8dd2906f25142a788370ab2213241bc83700d613bc44c48378cba20da417c65b105e2212445c1f5104120be2a7894500d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cac0f789908fc70db459585130edf35d459845e78a9e2ccc32084188b973b1c82a44259d9e24ec5838ec7165d10661b685cb09a615c45998e07160e1064598836d165613f42c587cf0da2161c1b68b2b09fa162c3e28789084a17f42fb85fb114221ec43f8b0f1a362c6424e887109be36c48a7876e8833381c583836d0b96134c2b885e70fba1f8c3c086d11d4611e420c45e796660db4595908f0bce2cba20cc36d165644b458c84f31fd60ecc2f784189d470db42698571165644b458c84f30b0d381e1b685cb16562ccc7f78b310ea22be657c81f5142d1d461b68b2b08fe1d443f1908f23251d461b68751165533de2fa8bd08b972c7c599836d1656194c59885cb0bae33dc59785e31d4533de1b68b2b0bee361c2848b1922822c3a2e5c65316622ccc1b68b2b10fa22042e58b2f22b217dc6c385130a12145c5838b19132233dc1e68131026e335c2d745cb8cb216746bf904b0b95194e2f788c886db194c1b68d091661194e1b68b310caa2c7c329836d166235be2f98fe48ca72c1c1b68b310ca62ccc3008b2f0bee176c1ef85ef1f21194617686508b9b17c483f436d966642ac1b6854f113a173457383652321173633a8fcb06da153c5e885f7165e22742fa8af90b9a3a9a350c5f707050db61b68b0e8c3b0f2c240c5f11c0d0db68c58a9b0c3a08b41b6847b8be245f21b6ca9b17c22cbc30c860f16661a4459886410d2a2be42be887b10fe2c1c8ce847b09022c642868ecf1d62361c3e387cd06c20db4753836506d61e043cb86bb15ce451c35082f7232e1adc6b781951f32158425d8c63076a109a7cccbe1165e3fac1ef83b3233518768c58b330d222cc430e8ec709122cbc30091590bee17c47cc461da33a187458c519d953623f611686ab99d218dc720461da3161a445989055160e2a6c59986410d2a2be42868ecf0f9a1aac5f08b2f0c0217dc30e82d111f9466e5f0822d165e16d42cc8d36a32b17dc8c9c8e7165d464657c8e0b1f972a6c7e58912a31f0ecc44d50aba15645628c6d0551d8e45628c5cfcb0b21335668b89b119a942ae5f08a9aa10714148554fcb8a962c3a6f1c1231bc6230a7d3c5490b21382e50b86750ce6420c573819d1649179e2f38fca9a970d7416e8fa691a31784468425184a2158c1a54c7b997e06745494c418bee331a42dc85b1c1530d62378496939f1c5436080dc937b26f428089ce937b26f42828511186926f64dd84f7137930e66a58c411872274c2818c7aa1d7023c87547e189da040c45e45c78bee355c3f085c6a3133ad40bb8e00866f3c2419b8f0ca30f099c128c2c904a146161bc90dd85ee339236fc2ed0dbd1e2e35487dd0e6a1d1c87d878b21b920d641a900c96e311645b85183838a07fa8c0c17f0f4945fe0bf879289af05f426b4cff82420494523444d87aa08e4053844d06b206a41508cff054545f61e585b6a053407c73fc7dd1be71d1c3cb90289b6b3a5c7438e6d1be636d473f517b835a06cc0ed85389cc3118c730444d88a6151c8d6844ca10311942c084d507c63ef428d425581ce0e3419b8254834702341049081034536be6d783bca2f311842c085608db303fc36c4daba1ca11646d54199812206628bac24b21493bbe0848eee819f033c3b8834aa2e716bc2cf8f849ceb39d444a517199ae08dc2da516f80a202aa813c659049e409c0af916d8c7613b25a6cb3d169945ae64e8cc4a2370de47e9810b065941fe88d900b19ae0f0483f50019fbe4004775516986be42c418a516586b60c5a8b0c67d08a50c4e17781350625457e1778ce4a2bb19fc3408eca99730bbc8524b818c82190c65c86471702093c31f85e51afd34061af8d0093ef0d7c11589f69f8f00b400e813c962b048c0928a12939b27345378121162927360918125142127262448fc6938b27144e485091399456e316863b065945662ec8b2ea2ab03dc7e2515385ca444a8a0c4a31c811cb6094902309850c0e311859907a233a4181872ca1ff19d487f8384a27f0f246ce513d8c56338289cd001200d44c60f08578a25318e4315832a97c308b41904439888610e24cbc105035d180e4cb860306d20dcc4d048e581d22392449c2f11125249e3bc8482880700ec2018be0882311ac20844938926244c24b44118822249a872c3f917c127ee103803913f62f823b7c45907da1dba86ac1c721a9124e249854b092d43561c6820285030a1c6b782808857465c21550d38d7a1a9c39d47bf88b21efa83dc45709053fde070818300e53e0615982749edf0fb43de4f3b8d4e120a10cc219050d3ae626e83e687ff16ec1ff8f6f07cd219e07288669d0b07740b64e618742109a087c10d021d38b60e382ab0ddd388604782b12171339e0ef8166801b00341204be181ca01d25a9cce70bd52d0e5a18e2107f23e025a1c3ed07e638b24a6c94d1e7641ec28c851313a526e64b889750a1225ea444cd11111126ae5a98be106c62e324cfcb5306d20d945a14603932e26ac4dc426f8c0609ba4cbc997133d2e4e5ab8b92973f2d441b98b9e9c7f142457a850902522932713cc0d14a604a457d4dbb96f2276266dd06119f1309e1c68d111d09054e0bb815298273f6c00943e5873e0f92607c05102892f3e02c81449333003c1f1453183b614c40d84997932e26625bcce611fee286a5b7c49f19b6149a5a0c36506d2) (ReplayFast.packedGroup 6 0x18f42d5829c83d30d74528417786b20ebc263856d0a9e19fc340835d06be25ec4b6857d0b2e07a42518d230eba212c07581170b1204f40138103020e05dc87d87330daa3eac3a287d1201a07dc2e48a5283ef0d941cb89911c360cc47624177946207dc70d81771d8907de1c68369174a2874389865d057a0cca0f4c56d0362153c0a087cb147228c44168a370f1607a40fb849f097a3a5c73b8b6f0f0e0dac75086d508be0c1c174886d05d606623e5c7cb06ca3d423e5ca4b148e33fc3e5497b95062904173897b14ee1d744258117027a0c1c08186d50fa2086c31f86550cce2a4a4bdcb790f9525b64b5897d0b9225b44bd8a45a1de26f20cfc0e7033d285e54089d714ea1f2c51f4a0d83da26523e5d023100d067e19d8339033e08243e544c78d02131a4ebc9d71d92048c0908b1a93af275c4bd81291325271656d8aea935b045c88848519b6644bc4c847d999b20a72273c36312ed0ebe27383af12422be42b3854f06b2139c54284ab06be0d7450b89ad0fb22a6c53589c502be214463a8a45141a2fec2848bfc941b175c33287c51f5628346d98b08948b2ed42848bb8941b2b846d98b128fb32a6c50687d917f607d45314a0d97fa29145dc47d98bae1f647e18a0c935b285c1d78af90ace153c1ac84e70cba2a14255868122060d7c1ae9017160e38d44d64b118c720bec84649ad935a271454d8a6b8a22301a4d6ca0d153631d433387c70e6a29ac5cb89ad224a2bba583c67b113634d46c182fb078129ae52281f51771291658889bd1611285e30e83ae912b2a446618fc3192d0ebe273865d095638d45428681142e291414c8a6b112a34541d74a6b86b2139c32e84ab160d29161ae835906be2a142738af90a9e285c33f85c90ace253450681410cba12ac5838d68941b28d45228a0d14da29ac1738b18942f1a041ac8af90ace0d7c273835d150a197425585210cfe13b42ca8895028217244a68ee71d261dbc0db86f3142e1b1458f83e91cb12c7e6b5843f1a2a183a58cc641137a21845da812914692c4657089bd16252c3e0948c94961331c45368fc318c11f665778ae116262c441b287d8875f1a041d785b48e931d244c84af989ce12ac1ac86811a42165467d4ae78bde37da51ec1f903da28ea3c5c78b146e04944b5478b825204844d144e786b20d742738ba30d022c3c3c549fd95f20db23c5cbd903ea28f2273cb1906b20d743408a8506be1e2c61584e706e62fec5778a4513fa04a42a7913921f5139e58c835d0f1630ac1b982ed09562c243158dcb15ce139a584c61d150a0d641ae86810f162c641af8c2b06e62c3c17684ab164a2c241168df70b6a175c1d98b1f200e1f643ee8e271b7a3032592c65509ce13b4573c54f02921aa23c5c3590d022c6459284d30a4227f42a7878b0ace2b9a3c5c36305da1e2c1cb4b2586be0db258fc54f13f92c661ae8b5506b22c640fa8a2a96331a045c28b0f8ace27f2583c59509d92be651e812917852b9e66181f515212b5e053813c953729ac60181f518dd2a16255868106b2345c1e383d119de39d484589fc85630ad41588f08948709ac6d444198832307c54381ed13d5285e4b78a4303f2296a4fec4ab1a421654274482f905e36ca4dec3651c8926461b285ea92e718bc31a863b043124ee4bb8339029a415c696492d821a3a12485d17b0a7d229e08881b29143327465f489181a2034c06382fd20c20dfa440c131026e00c21f8c1c307e121fe2a28cd490fb0bec88d44d78386135a43dc4651d71054e0e2815290eb192c7fa4431886225ca438c08f1c71218e06d892c8ba318dc2e8483781ee30d23f1c4591edd074e06c89fc82eb05d40e947ab89aa218a3b7c1b7106d0b0e03682c28b9f19842e7475d894637d23a8c5ef114d1c760788f528d0f1524268468581fa1d7232cc2fb21990b6e1ae82da8bbb19142ee428983060a22327c5472099173e320864e89f326f427c45378a962242089c537022509be137826c87e3036c6df42b7827a050402c8d16829b072c542400da122438c006814c8487081c12187150d320fc415b800904450fc630b8f38856f170415b871d229e173c38d83f71c2609947b843e587e20f92328c62d1bb5183e3078b4307fa0fd41f78e1e8c1f36b47ae458d8a921a442c645e78a9612241e5844a883310640f781f914a110667ba89b686db0db4595841915f1172e2ac8d928b370d8c328444d8caa368a20cc36d1656106458f859b09fa1134598459b86da2cac20c8b1f166615642268b31161e46346c3856f8c1e1262226c419163e2ccc1b68b2b0ab21d446ef8b06884b166c842441988321f8c583842516321f04587442588320db459585090edd106650b8b33084a17dc5978659161e179c59284ab0a8e1064226856f1a4214e459886850d0e065421885cb0cc61f1c54d87471c1621f4440859d0c7a38bc17182fd06762b9a20cc4250bee2cbc2a784188bcf10942fb8b2f06da2cac2aa856f0833179c20c8b310c9a234456b456f961e10942fb8b2f0bf617f41b68b2b09a621ec43f844d166219043d58fef0b96161c3ec8db1229e0f9c7c5444da32a10964388d7516622c3c32085e706da2cac43e8881084a1f147d58db70d162a6c59283610956151c2b78d210a7210c42268ae706e621d456b444d889a413a3d5c7ab0f9242ac485487186da)) (q (ReplayFast.packedGroup 6 0x3aec26040fb91622f42065c35900c637c40cf835f022e212c06583690c9a03ec164868b07061f94372861b214d0b261b484c70a9e363430a889c81f72ba407d8a3e833f018c1af8197075e00cc6f8819f06b22d120cfcb9106ca131c2a78305033e20bc5168b7f033a0b244c8419f86ca0c142be81171096067a182cad3140a066456c419f833e04a45b681b710a1067e1738365144a20a44128a2d144619046d98511093e047c09587dd0fbe1f9438687350e8e1e5c37283050a4e44cc1d3819e85af0bb439a8747060e25dc08b819d1096079a164c74b0dc61b3c3f28f7d0a510af6049829c851f06746438129164d079e64481291651065e1ae8359032e45740f3819702be19748b641f194ee143453041cd86b20d7489b87d8832f065c0318033075e0d7c340867f033607dc0f8828f0b22153c0e6897d14ee144454941cd83da279c4ec81cd13290a3e1af821b96f236ec53b8121163907c61af8063032e066c0fb81f113ae131c2a78365203e1f9437291330c3622720f8c19700c60d7c1d78033033607dc340867f21de0d9410d828f03e214440f68a0e851f28640f6899284370d9487d87330e6a3eac3a9868f0c2244ca0fbc65d0eba212c09e8103043507c64b481991319066e33f85c8832f19fc2e483591182065a0b0c6390c6e04560b08114832f1a0433f8ecb057a19741af835906ba426c0cb875d10963f1c09e9061020643ca0cbc67f0d020af40198359075e06c4031835f02820ccc0fb8e71032e37bc2cb8061011a0d641af833303ee05040f881ed0372268c4d489a51c6e14340cd843305260a6438e8e8f1d0239e474583a10412011c69f419786be05041ac83af036207dc738835d0cfe1a042c8909b0ad6165c07a80d5032e0124432419780661a0433f859701ea03ac037835f0282018c1ac8417010e122412682d90712065c134821f051e0b5c16483911a22344c6cd8e8b1d021d3c74a433392d628dc2888a3e85af05041c68c2712221e2c50342c982823a246b8878b02fe25a215ec65d06b20d748ae815f22da079e67290a505920e12031c67b06ba0d6403181e7057a0b8c33f868106be0ebc2e4884b022e1d7416b83070e661b543a287d106d6118c1998a5288c70c1c36a87d10e661e5488e8a55183606742c8854f0a52187c80e436b974e447455642e385c60b941738939166d0cce60c8c2d033a17ac5ab8331a18a250c09e42d78bae0af46fb42cb9702407215ec06306ba212c3ae88dd0c5636a466b81031b95079e1af835d00c64504577406386ba302c33f85c900c600cc1ae81e7057a143461442bd86ba2fd20f3c35d091230020e6c19d093e425c87d41a3833a127c4a089768333067481441978cba13b48ad82c90ca105560629061032d03ee0948bc4806700cc03140cb95d629040948bc680c719fc340859680670d641d7915d03623b9c340867f0b2200cc72c80cb02aa070c2b5856d02de15f41d7835f06b20d74049843305260a6414b871d01e20734034804901aa0a940318c0f031a057c1c0909303ca3a1c7a28f3f1e5a3bf47a180ff008606dc033839f0345018e15281c302de134c01680fb02b2063408381970702424c0f28eb700c606620f2c0e705ae1cbc10141cd8322064c0ac8c0e833302347968efd1e923d0c75b820918260532019c155019615f4019411b9fd22f3a019c16f09a600cc08d41978cba41dc66d403386be05bc0ac81b903862a94019803d028a3a4a0aac0cb02de0d6433f884b1f4e05dc6d0871d02aa061c7738e5903721eb20aac67f1f4e212c6d08ee702ee1c7472c816f0afa134c08dcebf02330534848870307e1032e269835f0d0219fc08c875d109605dc09e80fb020604140658eb30b2e03ac38e8dfd02aa3922065c11901961a0433f81770b2e1c746bc411981960ebc1af83590d0219fc0a084c70ada15ac0d881cd00d6046473b8ea1011a019c2cb8d6908660a4c14c82970e3a070c7528e831cf63a1c74e845f074a0a9c104804701ce065c11f411986b206c41af81f704aa0674779806706b20d7c0fb8255033a1fcc0d8814106ba1a0433f85971ad210cc1498299052e03c406a82a51dea3b7c76e8ed101ce010c104811b03ca04640cc411b80ce046c4c4898b03ce04740cc411b80ce04a408d89af03ce066212ac9cd13a204a44c641cd86b20ebc263856d03620d7c0a080cb09a60d74340867f039a0e041c282bf06320a9416685971ad210cc12a81f7066206744e689e484ab39dc7368e871d5a3a9404681c30202039c23190da839b131c2b6856b01961a0433f859706b20ebc0d8835f0282134c1ae8d69012610cc1498299052e03c415e80d5054a095416583331cee3a5c7368ead1cf63a94741806304120732199c1b7066107de0fb89a686633acc77a8edf1dee05c45af425584aa06dc7598ee91dba22cc76b42559cee3a5c73d8e8304aa3a1a15ec14100d201b44198db483ef04840918ae282ef128c69141558e461b84360815481970d7c1ac835d0196286c33f8a07141205dc2e48a1882ef1a0433f8a4481970ebc1af83590cfe25ec263854f02ee0d840658e450b9228fa065c67f098e0d641af83af12f6153c0f489bd0196212c2e48a1681971a0433f84c70ada0d741ac867b06be05dc2cb8385057e032c06283810cba33640a08fc70946348c3ae90610e3a) (ReplayFast.packedGroup 6 0x18c289850914160b3c5074063875e0d7c508803314260d64503835d1412134c0318a0506c60bb47d288410f8e1f3c3e881f903f61d1c36886e51f4225dc1c782a71aba154c23e858680c70d7c0198a1306ba28240fc896902be018c4468a0a80c70d7c0198a1306ba28240fc896900c6250c507406386be0ebc5088043100e1b343e7902517c22852021c0fb00660ebc1af811d06ba0194021802910ee21cc43788230a1206740cb404381f600cc1af811d06ba010c0f3806303de047e0fa898880c70d7c1ae8a0903f225a2021c359075e047c0d8815f02de04741af818b10d600cc33080fb15fe018c08b84d3031201f40218a0f141628442ef8669045a1f1c3c084bb076605842da40439a2206dc14982991d5e3b6476680fd02a2010c10482208363229c0d881d919c9065e33487c70f2e243c0fa8afc831703ec08e83af06be062c0f4819704aa28420f4c35f0066047407d818b03ce0d7457881f91315065e1af8033023a03ec0c581e700ca19841ae8d3903d226244b48197141907a608e835f0cc200cc07d818b03ce34e4032835d024628240cb8a1a83cf2c5c58a898e831726b408fc11d00c60d7c502835d00662b440fa8ad4823b045c3408cef06ba0474605835d023a04a4528411d823e0474340811719de062a08fc11f025200cc340811719de018c0fa8b688317045c88891208243178c0c5411f823e045c3408cef023a018c09085090a2e288c8888970824300cc08b868119de04740318a2714e24444712411f80ca0b9c01983af023e048441f8a8906ca19044de900d0abe20d43a481c30f8e1f443a385230dca0ce41059133054e039c875418b8cf6405c44d859d2191048603283af0066047c0cb8063145e047408b803306ba4444471411f85ce20e441d8a7d15060d944de900d0ab61d240f581fb0f8e1f4407f81e70349047603282e7022e00cc1d7868119de0474090818b0252047c44a8365137a40342ad8749032e07ac0fd87c70fa202340d2883903cf1d1c37286f3067209cc899416182c2335a0d1c59d0b69062e090811d0d02045c6778065075e062c5378a77032f15544de418b83ea0486340811719de019401983af0242062c641819d14e1062e0198129150d0486019811d00ca1d2409081291511048603280330d02045c677811d0e92323a08ec681022e047467780630cc200cc5ac815f0319047608b866100661a0408e8cef1299047609081f9023904864bc81f5023b019401983af023a278c4ba819d0e9227ba08ec0331c4a045c340812114e2128c26783d114c9019608b868119de0d7c1ac89fc80c700cc1af835900c604740328509147604a45724065823a1a041ae835906be018c0328033031604a40fa8ae483170ebc1ac803306be28ec51c8a071c12127c1d683b3200a087c093c5990b690476340835900c6045c08e8cef146d0476340835d06b20d7c0318065022e00cc67781f51781019608b8a3115ba04a46778b9880c7191c01983af06be0d741768063031638fc0cb83eb0cce1f1c3e287810e7a07a4032811d0252049c579886915de127c25d8ec70dbe0e8c2128af6832f0d741af803300c6062c71f83af05da191c33387c70f8a1d1c3c0873d00ca07a408e8129024e2bd4579886915da067424f84bb1fde25dc19f86df0746154c2ab836f042207cc831418b80c6045c340835d19de302a07dc6811cdd018e176864709a60d8c07d8fa510821f1c3e287b50e8e1cf437080631f4103ee08b803309a60d7c3408cef05da191c1b181970e8e25dc7d0866102fe06dc4dc818b063e1abc37e87d10eaa03ea0c5c735022e05243da818b0dc21a640428aff1fbe067e02182090445065e1b186470ea61f1c07dc38f0197186c3324063863a431c157820d04e900ce1d7835f0066018c6f8819f0196065c0d181e706c61a0433f85910a9e03ea0f3c67f0d02045c42581a303ce07c42cb848914d9079e08b884b06da191c1b182d703ce1cfc3a987c7033a350c1c7866521ae08f416885d7043e09a20d1c11710960d8c33f868109a60a3c5938a19163643bc0d1428f851e32640948a92851f275c0b7836305da15f42c8854f072e363435487dd01ce07143da8747212225dc381828f03fd065e0cf806301960d8c176867f0d020d6401981971be20ebc269835f060a0ccc18387330e6a3eac39e87450ea63e844bb8deb18f619345a3839719e644cc23482b302f20d02199cb35164e28640ce90f90dc61f948778396860b067c03180cb075e19fc340803309a60d7c164833306d6191c1b182ed09a616442a78db30d5205e42ec830486d70d8c50d8b29033a25dc3a387531ce50cce32383630cca1f1c3e285910e8e3eac2a789771b66286c0ce8b28860b0bb43ee87df0e8e1bf418e893b063d0b26323836305da1d5c183901d0e661cf43a28d4302f2176449d40cb833e0d6433f86811be2018c1af80cb0666191c164830515d60b9480e82cf0bbe2eca182c5910a9e0da480f889d0fba1cd42ef82cf1ffa2b7a164c67f0d0243bc1ac835f075e018c33f8681033e37c40658333060a191c5eb8aeb05922f1a182c35f0cfe1a041ac80631be20d740cb819f01960ccc1d7830501f7227430680fa86672f9c5748ffd0e6616447d590a8860b191c1b489c512aa2f5c164c2e5093e3ff480e87330e72175c31386cd0b32))) (q (q (ReplayFast.packedGroup 6 0x1f1c3e887470f021b9409f87eb0b261fe40d6838f118606dc6fd84e71da61c84757414380d635546e5854f10320c7444e85d9102504ae1b7833b06620c7c03580690286045c095818f060209ac4a288170ece07441cc854f072e190440c43978cce1f147d5839710310e66035834109e236243fa84ab075a202c10f8e9b1c1104ae0958129022e0e621cbc06d00d639141cb836107450e662be83eb00da01ac6e98817073220246aa8dcb0a9e206418e88130bb222741b0836907470ca43fa439980d601a427b8ebf1c260714070893d03fd050e18084b706de008400a83990746452c404814309ee3a4a1d1c33106de0c0425b806b07450e66198836f060212dc03583990747452440b43999aaa153c0358dcb060212dc8a4806d004200540a188191d1a39f418e88130b8216fc5e8438989b63afa1c2c16f00d601a40108015028636521b7c06b06d701a4635434180da01ac3288cfa867f01ac7cd433b80d601a40c88c6b1cbd0ce61188266866701ac03481891b2a397a198c3310bde363a198c5ef063e3f9446489451b4a0cc40fc914c8663232406480690f750c7e79780690be210741e588ca863b01b438b85d50bae33da02dc1391ba622ac09c9165073218ec266805b05ea255c1798398860b17b41e6866b0cfa3472176c12311850b9e33a903d1ca9084e2d082130b610b8e3518b6085af16147cb42d185a23d1c1598f2a85a30a9c1568f32859f022c0488e468593030c1ab8384855f119c1f3429986b20d2a147c6e104eb1a6c1dd40a188ae120c89580a084e73e8c267426998b6103212ac4b92101090e25c804507790886339863d042312cc2588030841b131425a420b99962f3c2da41fb88922f4a040c08101f1062e3b790f1031507c61af8cfc83d7025c6f341e9811a1d620f3c1d9068a28a20d9cb5b17060f7c5b941b1817a034424b419b8b023e520ccc3811e9d065e7ee814c831700dc070817d00e105862699049189a13fc4e141519ee63bfc7b38f5f04863c5a08ecc41199903ee38c91991091032e82489df188a145465040638a66368429884ca808712a456b40338336010c547803300860ebc0cd8151023a0d640b08bdb0d02032c64680fb022e018a07dccb3033a03ec5c381ed128627b2065ccb3033a44643998745019505860fa815186ba010c0cd8c288243067488c858121421cca08ec19b0239047e0ce84e6823b00cc1af804306ba286457d81f5165903ee7fe8fff09cd032e4c881f51989018e6778c8c808703ec03180cb008600cc08e811f1db6330a08fc5df01f5047687d86d50fa2144c2ef866881f7018c065804309a61a0407d811d023e04840fa82cf144207e44a1896e8243047407d81f50086018c07d8fb714e5047e87d86d50fa20b247d2411d86ba03ec03180430d02047425182cf1c822fa208ecfb7181503ee03180cb05ce010c01983af06ba1a0407d8bf1182a293446982cf033a302424f811d16a243ec39987390f2a1d1436586cd18c614a419d81bf098211840ea836f01b62e7208ec35d0066032c46b894500c6010c0908c1d0c860b9c2ec901c81f700cc4a2806301960b9c02183af09a603ec08e819d189224d45c0901d10c20b245bd81210bb232ba08ec0630086032c87d87390d9a00cc1d7868114b629f41678a71093e13041d9848081f7018c02180cb21f61ccc3a280331322047407d8a88823b018c02180cb21f61ccc3a282e706760d842738033128a0ebc3408c49126a2e045bd82cf203a218464185d70a22405c4f18b1119c903ee0318043019643ec399874513221ce43658033037e026c62780630086032c87d87330e8a0b9c4c8879500660ebc34082cf16121a041e5917308a2175c211903b2039032e1ac803317b203ec1ac80cb0086018c019811d0a122ebc30e8bb4823b0d6474f81f5146d03ee065835900c6010c1ae8fb71731032e1ac804300c619ec340835d019603ec45788ad14622f845d0864310c20b8c0f789a119de04c409b8cd681f7144c5ca87c1172d032e1ac803300c6010c0fa80cb0a2628cc3e08a34819728f44b580cb0f8e1cd418382e512862872065d00d14810196310896080c700cc1af835906ba018c0328ae503ea2b72032c033075e0d7c330804301f62c8c0658b1700ca1dfc4038aff0c3a2c32032c68106b20d7c1d7803300860d74031806501f62bd4065811d16462c5c24f819d0f2a1d14631852909ce108c2a78ad5023e1f1c37b81bf01361144586411f823e338c2578150823f198457f811e82a321dc4a285cc823b2c8c58b849f033a05bc33083b309821dfc3c387950da6318c29481bf0846153c04d8b0d089e04740a881b31cee2bfc2868d81082637b20a8c4af02b213a208fd0530cd104765e784af020613a2065c06300660ebc1af80fb164606741ae8af500ca1a0433d84a319de04c409b811d023e1d4c3e3838f02a20cc456a86470195054643b894519ad047e3a3879712ee0cec56a86250a82338a08ec36312862b5207dc063075e0d7c1ae80fb03ea2bca07dc06306be0d74021819d03ea03ec08e8af10a12201c7f89008823b0d741af806300ca03ec0fa811d12862b441b98afc823b0d741af806303322bf207dc1f50aaa2bf2032c06300660d7c1ae8065023e263a032c06300660d7c1ae806503da2bd2032c1ef00c700cc1af86811426) (ReplayFast.packedGroup 6 0x14fc33187c51f5612cc00c860d0a7e23842ab86630f8e1e0409d8ac105da261c24e853f0aae198c3e786eb0f8a1e2439e87c70f02052c271864d15660f7c0c281170a4519361a98aba85db0bb44db40198c1a14fc47085570cc61f147d580190967328c6088d7d1955006609d860d11c214fc2ab86630f8a3eac34787c70f0212cc00c864d136d12ce25984808d1f302c6488d7d192d19364f88d7d13e90bb61768a508c1b0db409d860d16d63fe44ce460d8a7e19a43e3873506da04ec8908ffc8bc7158c13343538be208c48be428185020d4a0c2c185097d00662f180192105178e84188cf09b504ee29f813b0be23dc22cdc0cb04fe35da291c593194627c42cd8bde827704ec291860d0aae14fc33187c70e6a178c1b6426b99d222941354523827608c442f8abb19d209ae2918be4827704ec116860d0aae14fc33187cd0d760db41358b5d14562e2c4ce8b7707be444c5c886231a6d09ae6ec811717ca272c3268a6882771064116883106be152409d83c707ae0ccc187413b86be241c1c2813b04d517fe06c85fe884317c421045ab8be216aa342c0e90f7d080607482008cdb03845b843ab8bda44f2106c3ab041910c62a38430899b167c26642cf811a0b3a333c32312590ffe23383fe8bff01042ff41cf839e222a328c0370d090fe61fc8daa8c9b191c8a9462d839245e20c0c1810db1189e0738e2c87470724472420183920802009c09100250e1641883a2869f0d3c1c2460d8a7e17947b845e3a036280a2eac0590f850a0e06482828b9b07b4534428385ba07c409d8282898b029c150c2a305420b64143428384560a0c10b8d270456099c6b58087114602fc4b944bb897610d4068814709890b2628c850113b9031606282c88b17162c62384f7187d162e280850d190115062c5803086830ccc1a0406d894e01b229fc53f0bae17642a08ec71b9a16fe1168aba8a831504639418f831e0e8a2d9c2dd15750d061a0802b00d9108624484208b5718e417982f5031e16ca2d1c2951a5d08be117813522c9165e34a853688430f2c210458b8326040c0c845898a1213f463e418b8a4a062a11ac235026a224a2b5c99f1355155e32185568abf30141b18bbc8ab718ec17a88bc8aaf19143238b748a7f177c29f85d918a105660ac8dca8aa712ec6834487878e0bcc243453f97c2177c55945278206339a27fc4af09fd12a625485268a6314fc2ec8c730a6217642a0c61d159514fe2eb8fb48a7b093c6bf4533842214e2298c5d90bbe3142293c233044a00c2291c59f0b42121a285c0bf01a6125227fc65d220113a648681ed03ea27a226dce1302fa3a4a266c3c50b5d07462db83c503a1131e2a18682898b196c23884ba8983406462544bb894a151448581050a7d12d668187dc89670ecc7f544b186f60df4066449380660a82243c13b090d0f0e2a683d3099613241e183ae87a7153425380cb075e0f4c26844919baa132a243c133006111f606583af0e4911a617d90f688c70de47e64433814e114a212c103065d107e0ab8030883b1864306903882e308bc189412d82e204b220bc373221a15540ce8e7e881b06dc87c43e7825240721e0c54b222d0ade6e282b6877b0b6416f80cc84e709b41974015802a09ca0f5c01503d5088600a8220842300541084269802a09a2173c01505cd0ebe00a888082ab00540aa43ad802a22421d3c01522d10e8e00a9170873300547774397802a168a1cac015206d0e3e00a8cda870b0054827436f802a335a1b5c01512c50d0600a8898867f00542e64339802a37e2199c01521610bf600a848684db00548304229802a0bf20e8c01519bd063e00a83c082cf005485d4161802a3532087c0150fa5035600a87d4819b005406a4031802a00c2065c0151f4503261788d2681772a8c29e406d802a08a2035c1610195008e1e187428043040c0b3401f821e059a00ac023002a02ec00f8df11231007e00f80231b4a153c4a280bb002a01ac475865509e212ac476855511e90056035836b09a60cfc01180150a16251200ac0c900461a4c00a826d00d9005603684d3067e03240118693004200540e8866d0c5a04f4392406d80da02ee0118ddf019101b60118751067e007c1c288008047032401182dd067e0dbc3f74069873e0ee202fc6950729008e0c7833f00da017c0648023019a02ec03580690042005409e85f1092636543f7406d80d201b419c4309846e0a8a136c0230a9233b20c7c06d00d209b2095c5f1083d017e02f806d00d217c4136405f8256017c2a480c90d2a165a02fc33311e604ac0c7801f00be045c4a2806d00d2200413682670a2e175c10f8341111e3e943e38735061208c4435418f8256007c0e8806b00d204e46358800825704ac036806906721242095c06b00d2063c095434180da01ac194834106c2451447a412b80da01ac0348d95100209b413385ad0c1d017e095805e84d709ac18a433b8c761c92198d0750d660dda18fc10106010c7622c83e2860314840d2426b8c76133a129c35f1bb9050e27b86ac825704e452140c9867601a41b7833f0256032420d8489100503261b7833f06760324129880482570dbc19f87ff1289032619880c906de0cfc40b40c982560dbc18f806d00d60cfc3f880c906c20ca43fa83691031032625b80c900da01ac0348021002a050c40484f70b16)) (q (ReplayFast.packedGroup 6 0x5c48af815f018a43b41cc84f085c30bbc197915705c10e1e31b836321ea1654673853a86c73c9c876853a85c30bbc19583a719d63f6489b832f1bae099a0fcc1f905c10d2e861844a85c307b4500424984922d045cf42bb803231da0ecccb706960e1c1a581d91fc103de07b8a8d05760b82043c04f010d0c5e83887ba80af015c1b98369172d015e59c83651691005e3a883a7002e0d7c02b430f81a63e0a17ace65192d094e2f48e6684932f746118363171108de05f80c10c1105a6131860e8277254c5a68373167a2e6a03dd065053501b65b085e2802f005c1d387510032094a026c95516960d941b48b3a802f08c40268017061e08dc31c84ac809b08c4026405780322b32026c017061e18e42f88ce0802f005c026807b00ae08c41f94057802e013405c8316802f193c02b83a70702154400b8249012a31ac30187fb0fda20f4406405780ae121c188862f1a12121c188806d074e0e040b48d950c0604ec27c8f5082d30bd409d8168890f01b41d383810ea208c418782370c7618bc0d180190c021f845c9811d09f23dea1abc673098d0cee300813380322e4c08e8f5480db015c036833b062101b602b8549026601b42648487199d01b631d806c80af0e9c02b80b906ae03140268551002e092406380c30aee155c42d8e15103e22e445a88c48aaf1fdc408881b0ff61fb420b880c8aa3092404980951b2a180c6b887ec80af0c5c67a8057009608c43e14057874e006402b8c6b0ea227ca02bc0570276233a18bc231062e0c3c31c84870b69145627489b489cf33042ac8ca889a304747bb44c3823a3e721d3c231074d0f2e64e916b1142154465643a79fce016c45585aa86b74174332404d809a021c02583168683372c2da411f874e0d0202dc35b023e08c47f3831700b6217c24382311a1e3f9a035c3cb00d50a0e3a188a50195016e08f805b05050f2e82483ca881f1534228423d929608f21a0cf5f081e384a117c0db20bd086685a8ca9192a13d462a411f86b608c408f82371b09047e1ad8231115608bc1a0821915763f9c31786350c760d6c16e811e87e71f0c18b430989862b0210cc3c51b09047e18b81351fb2047c184829b015602fc10c43e781c2080a1c9d18707250f2e1e5851509f6277a1e5c9ed0a0632821d3c3a71c220fd470743a787fa35921c2c3d1091d08f611e8f588667277c65081ef14f50c5608b859280af0c3c18880571f910b5608e818484e309c46218c3b09e6312a138c2711c6613d464f42719b9e322a129cacd023e31da11ece1307e63d7a11bc5d5062d07c61b7826d1271063e2bd858e81930214244841a803303245b2818f0032047c54f418f819228ac0f8836d0032063c1e98b6b1f8214342108b5c846b2644107c1b721f507c60648b55145607d45c2418f81922d9209cc8a517ca33a4098813706dd047e1af8315106208dc491830f026a0cca064c11f01920064107818f03e204e4323853f0cca1f1c3c0874714062b043278aa709ce06540ce81b7158a230c6cc8ac2841f0324323853f06da0b940f88ff3203a087c08b8be5140604a456041f181922aea08fc0c9031e047c564418f81922aaa08fc1f51405032632380190a7e047c0c7835f046e07c418a80c9022e04bc09a838507660f2c10786650f8e1f443a387810dca09c45e18bb10a1a130a107c1f10a7e302c5fa850d1ba2166a0c7c11f0c8e006429f836d05ca0f0c0c78665203a1f143e88fab0dca083c0948557192d083e42286470a7e19943e886e50f8a1cf47d587c70e6a0b945488d7d1dd6429c6798fed0bfa17ec16a81c5041e1d320c7c019023e0db41e182e50c8e14fc52883e71815047e32380190a7e300433287c70fa21d1c3c086e5023e0d7c0f88831046e09c462e8bbb0c9a08d444982530a1a04bc13f818f1861047e08f86470a7e19943e38735074e0db208fc6a30c8e300429f86650f8e1cd41b68ffd022e3fcc10f82e50f8a1cf43a385491a0e1c9426883d714d2240c11e8c67023e2eea351cc0114d207d463643a794d223e462e401597ca0f4481f823900290c5611b8315074e18e483e459b822e04d4097859b09850e9e11b8831062a0e9c31c8e2e827304e4347c3d11b39193e1188fd88c9b0d5c4498117026a04bc261836f1d3518361e283d5006117365d48501177d0f0e452903f07850f4e45283d11c82416c1e9459b87660e120f8c13903e1156e7d7803086670f1419944b3894a3d2c32d4019803212cc4ce85050a3214445bb8b5d16d61f045b244b38c8e14fc25989b70cca1f4437287c51f5627d42abceeb0c22429a259c0190a2212cc60581ed14e512ce2ab80190a32156c25981ed14b912ce3e084b28ab72fd43e08c008aaf00642828c1103da29e211ec0cb0c76166c13f823d1de20a62291c2270b69138e1e2864e87f307bc554412387a2345a00cc01916aa26740f68a2a8033048c00c88e10a7e191c33187c51f560fe46be8a9103da27d21fcca8b03da27c200cc0190a7e191c33187c70e6a0db47fe81172242212c20c422b873e0fe2091caab136e14fc32386630f8e1cd4528885306da1e0400c822b09c6302c7278123182e130c25583b30b6a18e431587e11a01138e115826b180112ce2e689ca85db11fc55c41858c023dca09dc62f0ab5006609d801916d626745bb8de31455006630688e10aae) (ReplayFast.packedGroup 6 0xeb4099815b065e197489b835919a63ecc2a384452131056e16e830e8267096c16e830f1c5e08b42da83c505ba0eb40688079064e19647eb821d04fe3362089cbe10c0102d66b0811f0625027612d82650bde2f8404e84731f7d027603c822d0b6a1104341828b006618745f08443087a02641e28ce91c5e027431790450062197c05a81570652056c0e640b589f2054204ec079045a16d422086830516334c16e8be10b6a110c04c83c51c5e02740e6838103ba09ca04ec5b508860264717809d098604ca04ec033013216d431e9045065608440898019041a04745c98a8f1d323bb40dd8e6280f318c4339867b17c208b46fb86010b6a02d403c84390546099404e40b58c6a18a433a838721fe0e0405a9108854308b415045c18b8238641968e5c8b8344ec1968e570b82392a2e5c25b02a1171e0e386ee8b6715540ce8df28b5703843cd459389aa164a281c503202115462ac841d0aa1168e2ac8d9110e9166e00b836c8b270fbc3d587690d3e147a2c4c5210ae1073e07f8525039d086e0a08fe304363a4a1c1c53f070515d681f80cb1c8113862a5859089bf1a4c2f78670846b1b543718234881f199488e864318a50f86074848286af0aa46cf428f82de24341ab81ef183902de24e86490ab213cc43a840f09c21f743ef87810e0a34ac26f8045016e0f84147405d8c1a017226ec4570e750d161a28d4088cb421c83484dd08ca266452c456f807601da2b4c9ef13360da44d9447b91d2276a1e0c691078110967e3813d04da1092036c47b00d9155e27c814113ae3a4a291c3d10b6d13465f2806c898b433c18543cb8c0215c41e584d0896b3c442328f18878f14c41c143518bde0d4211cc57104710ebe29180cb1a45017602e85b485b713241e383ae84d30dbc2d484c4822b0f141ea85a704da00c41349163022908e61e584b48037006c11c80a705b5148e2d08522819718dc71480ca8aa340c427e856e8a7b19cc2a38d248a6711fc62a438f8cba0e3a28bc6490b8d14466a5887d050d11f62a4847d01960f1c264439984da0e6208ac2fb0229133603e8031099a0f1413185b489ef1e346e344e993ae13e40a084e7823a180475644878252337424344a980461aac2548e4089cb15642c38d291b8d131e32b85e10a79017602e836e89870f141ea826c885f2c3c547438f85f643f20b1c163071d02ee2b4842f017512d630084c2881f12d443a434b8a9a0d2c20744b389ce3332257c2f922e9122e7b08068822b12bc08a40818916029416f8080894f11a4018415b82b606420c4c15b03110af60ad818c8193025c15e4043802e0f24817913f13920324021448d9c2e0cb472d424b8b12092a243c19d121d0f662a589128757280c1b88ac08237046c150431b8bee1772141c3d105050c162a284b2801b0c6c0064023894e008a127c3ab060902d687f80d10cea0e041278771016a40d21abc38b09d10ad632585ca8337153c0cd400d856a003215bc545056e341a19cc50d06e108c611884fd0a2e2772170cd0507c503e6246808301f10a6e0368be1157507de2e684f7175505ee315846906dd04fe19c8532824f319427b8c5c8143037c050411b80a20b82036c11b00da049c09f835680db049c08d806d002e07dc0bd8c650a0230c2093c12705361a8a093c11b024e05ee1e6817b1a45049e63c801700da046c0fb829b0a7e19a43e287890f9a1aec3e387470e6a0db46398abb180229a46328c3107b208d41ef8bbb1a6e049c25283590a920f5c1e3848700f60d1c1a744c19eae13021eccc3118e6319c8378c6483ef250c0fb411b98ba144408d84f718c9046e28884c700da2aec00b811b18ba31cc240853f0c8619943e387810e6a005c1b683b31f5204a4534411b80660e9c2da85b107b2046c272910f16c20a82288c0170a7e31741b6837114d113c617a850d0e1d1396653825d221d136e2fb8a90898f317428889ca89770f5c1e381f0895b154c6838d17075212ea24cd0bf04150a6e2d9829a890f41ac46f853a853701b455d835d05360a8c5b08267042e0de41234453916e339c19443f3842e419c19543a782be372a1ccc65d09ca33e21c3c2dd21950dc6094882b1a8a198a1b1c12906e223e2036c0191576390c6a58be105ba01b21abcc310a2631b21a9cf8911f10cce0a084da865b40843ed41e585560e340f243139dfe3c5c7b389fb1c25068677f8e5903423ce2184c20703410b8603d916f017e0a1a135c69506ad04d605e9046825f04bc09a803080a7014c2d1424d8a9243a2125cf9f191508c664f850513d5005e3a88016818b0bf47e84017802e27dc0628acc82ab0f7c199413f879a365a062c0c513ee005a062c8e1046219841d38017110a0bbc2988ceb1fb21a0455d835304d603142ba85b5221618dc315859f07320b84126825b06c60cb42ca81030a760dbc2a7831300a20e1c2298d9908f225348498aaf09322aa2062c231157609ac1a980171fb233ac02c83c5027e0c240af8cb902aa092c06243098766045c29885cf0cc20864184413f8462005c6758abb04d6016409f810306a63f641d383f30b4e43d43d18a8d20290fce3308231002e33ac55d826b00b20bbc09f810907660d4c08b88850cf614c431e891f0c7e13e4184c6630f8e1e0418443999f0a014486180a908960304771417180724392062c65d074e)))) (q (q (q (ReplayFast.packedGroup 6 0x3c640788f1501de3c2c001815501da38040788f151e320574067800b1e1d033e22d803b0ef900be26a8f1680173c4c07780ed1c0203c478a800b0ee638040b88ef8801703c478a86b320d2002c363400381e23c5422d815d01ae1ebc0788f1508b6057406b80030905002e2dc8236800703b4700806701e23c5422d815d01ae1de43ba90b3005e0e8c00181e9001605bc8c48ed307c6134c0b5402f81de3c2c0768e0101e23c5406082ad054e3c747848163086a37a4017839d05260b1c38d85b9019d058e0768e0101e23c542218162834306e476941899fee3c5a0b1c4031e1d057e0ae80f11e2a035c241400380c21de43ba90df0746000c039415d81e2056e78a81599e2e0fd478841579e16055630b8f1c82a339f407ac1331e2503c607a8e0101e2044c78b41439ab23b4a089c3fd1e2103c608980f51c0203c46c08e4a826706e4769810507b5047e22a8ed2822703d470080d183063c5a064c3471e11031e0108e7c818b0fa473e40c39c0246240be876d1cf902ee4e981f512e101762f0805c816b08b414d406b83be436202ec6570ce6369c2ce83d5098618f411082130ba100c6018805d1bee18ac3358033045a148c30e8be1043201aa04ec22d00622f8430e805d006637dc31585230cd63584035cf710a7e331c2ed8c5480bb01e411680310b6e01747d9806b08310206147851480d708b401885b700f21a0c22480b50a8e0a7c7d9805d07aa37dc31580810cd601aa040c16f0a7e00640bd8259091901ae116852317c207446fb861d018901761ae82dd016900c630e822d17c2005c03c85ef010200c4035835d1bca1a0c7d987d7053e029c2a3836f0176056402e406b813a08b401885ef17c2331c04085a70c5618e42cc85d70c3a01e408e860100d6151c341803318aa333465280c30d161f7c38585c507be32a2061c36117260cac18c8217018501ae2f78be101021804018811d045a331c2d3859f0c3a01ac34080331f0a0a5c1498c5519520f7c7bf8f0705a209e4799406b813a08b40358139006202042d085ef0c3a2f8403c8fb3053e09a4062c1590177358411c409d99a6151c03c83591f6608b4035813917c217bc01880810b4e18e430e82d51ac20d040af815d1d5101ae2f780310c3a08b403c806b1f661aac01980170aad01ae00b85ef17c200c466380810b4e18dc30e809d0d0200cc03584c90282275c62a81551d41027601885ef0c3a2f8400b80790fae01760a089d7129a139a018c0810b4208b405d8033053e00c4134805d09fe006202ec5a11a96419c65a4031845a02ec019829f01021684315861d17c200c46f282dd1a96029c13e836f013a14441c9403180f202ec019822d053e1f5c040859f0b4218e400c80310546029c27f836e806308b4019829f002e099412d838f214a00c40a080a700b902ee11686ab0175030e7ad8f311e023d8c1048047073e088c384871120ea1a9430383bb1e3a097447b40bb97c218742f780bb0c0208647b940bb97c2187404085a70e1e02ec132823c817702042d0862b0c7208b405d829d054637941ac83f3003102ee11680c917c2020430e870f0b4e18ac053836f047a02766b5825d08d20e6c00c40818c3a08b45f0807919d216d404e80b500660d741ac8081088e02ec30080c30e1e13c40a8825d023d030e2eb86010b9e19943e28fab1ee6162c5f68e4d03ed02ee11685b500f2027405a8ce90c3a2f841d985ef017600cc10c40bb951e331c1ac8033002e315488f8c7f179a1cb4590408197c208b404e829d010201e42da80b50ac60d641ae85ef003218041c08b93023a3c0c7a08e6306123c7a040c0c3045a027414e80bb00f216d405a835906ba00cc34080c9078a33a471785ef0c3a005c06284f90102031c5e781030056150412e83290b220b1487640c78192031c12e82bd02c20334194827b083d031e133818905850316116829d03423bfc10382171e2d030e11685b50c3a01e404e80b5006633a42f780171ac2068472c8eff040e3c5c12e8e13065a05bc19940bb80f208b42da809d016a0d640198681019233a42f7861d01a6030c14e8287040a02ec6b081a08177034406982fd017610b2061c22d0b6a111c03c809d016a0a4c674861d01a203040698be106b20d7406483c51c5e17bc061880f04ba03141bf833a818b0344069826d043a13340ab90ae818708b42da8033076617bc08f8c4318aa050c61d40b58d061124151409d80f208b42da8aa105b2027406180c701a20314099811304ca33a42f7861d002e02d43408033089e35848aa821b1cb2384c0b7832c816b01e411685b515420b6404e80c3018e0344062813302260f146748e2f0c3a1a0c22280c704b608b413282dd0bde2f8423b80b5073206ea062c079018a0a5c7d940c382660b7c12d822d04ca0b6416e80170bde33a406183bd02ce009c049820b0926257400c832903262522061cbe10c3a08b42da83c50266044c16f825b04ca0b746748e2f0bde01e40ad8497016a00cc34184490376030c0b141bb84b6006466385cb0b8205bc4a6415b8266096c116826505ba33a42f7861d17c2005c03c8fb3006613840ef832903220064274413382260b7c12d822d19d217bc30e813302b607740f084e1092e43040a8415b826608b41de8093039a0a7a099c113013a096c16e822d0b6a0f14717807901a2) (ReplayFast.packedGroup 6 0x3ec78c87690a4211b42bb8fdb03b60534769404b836a074a01acf1107de310c26c84d51d6a3c640ef909e803f1ad434d80688017090c73e400987da3c42003c0bf000e39f40bf8f16800f0344700816f0096040c00b813c8007005c0a04001817202f4001862f0012392c0768e01000205bc0be80c31cfa0bbc02884248003002472580ed1c0201840778f0b00023c640e480f11e2a160c003845b0006057406b80bd22ee079435986b91e1a1a741a282031da60b4c0f4400980023c640788f150b06116c0ae80d709061ddc36080a3001239f400380bd03720302004c0f11e2a000478c858308b6057406b803d037a428c04f40078a42001c0048ed3001606e4725400b8002000c31d8521001214ec2a386810cb63b4c00381b71cfa041c0578c0f061a0bc4179811a801303c478a80011e32116c00180bd0222079c0d68f0d06920bdc0ea8f090012392c07680ef1c023c2c4388583071a1a741f3816f0185002600181e71e1a044405e81ad06923c240008f1903aa03c478a845b01ae002478580f31c0201840638e208013000c0038111017a06b41a48f09011e079c78682b100023c640ea80f11e2a035c0058e010b0600241c681bd040639f40b7804b0f21002e0788f1500023c6422d815d006a219a003c0f11e2a000478c845b0006035c05e85830392002c78680071d6a007c2b086b70e0e07fc0bc8f16803f00048a1400b80023c640788f15001208041c68f0b01e638044138f168013000478c80f11e2a160c22d815d01ae3cec3834007821a0724333832309a605942b0816f0d6e1c1c0ff4001800605740788f1501ae00240af80011e1e001c70080f90ade00ec35986b50d72078c360869d01063b4c005872b22a207fc725857d01de04d47858521071a0694786810102a9002e00f8e4b00023c3c00380f90015020e0008f0f02ba03c400380f91c0215bc35986ed00063c5405e8111035e115407a401f80023c3c0ae80f1000e03e4700856f0d661bb40018f15017a06e40108ed31e2604440d785210c65001e0008003017a03b47258007037206f47698e7d02222d3c0d7804b1a2e0512003c0011e1e03c478a80ed1c96000c004815f0e561afc0f180070cce079c2bd8eb5063e3b4a003c0f11e2a03b472580011e1e1cac362869d01e63c2c001800902be18e4317815d01ae02f46b18f0d048e001c1c68083149207f400f84531d6a052c50f400180023c5a003cf0b1e1a091c6b3400182a238040768e4b01e63c2c001800902be05740788f1501ae02f42c28153037200847698f131452115c050833506920004003823f1e11054e0a980030012057c0788f150f4a1c1c35386851e21057e0e381c51e1a05563338eb482a7002400186390c5e02f46b1816f02f2007c75a415181e23c540a88eb51e2e054c7884021837a00820a9c4d90cd9054603780090006043467381930006002405e810d02da0bbc17c82f712ca2f3c2a9857a81f3002400186390c5e02f46b1816f003e462207ac5210c663c4a004c0f500123c4205fcf1702f23ad2004c0091e1e03b4725804101e23c5426987e30eca465c36080be81eb134c0048f0f01e23c547008f11007608aa004c0f11e2a002478b80f902a238040c180f482a3000c317863b09da03b4725804f09a6000c317863b02ba03c478a80b90646043445e8f11030e39f40de803d176e3c4c1d482290f7103d607c84d3000605740788f151c02161407a8eb5064604343738f1100b222ec34f851b096e04ce00b814481eb057407a8fdb0d7245da07ac1c509a6000c0ae80f11e2a035c0a98723029a0c640028ed31a8e0e2c07a40f99e1a054470080f3009e091c78b81511c0203cc785838d0556071c0998e4b0116134c001815d01e23c5405e80b90b0a03e40b7817f02f239f475a876d1e2209b4033839d05c103e6045822f11a6231c07c87fc82a3071c0998e4b0116134c001815d01e23c5406b8061006a3c5c2c2818301ea3fdc35986b9210e1bbc34e82b106ce0fc46ad8ed31d6a0d242ca413381e23c5407680ef1c023c2c1c681c705123c5a07ac5850306459c7fb400988b23c42001c0f51c9603c478a80ef1e16055478b80091c02060c0ae917701e23c5407a8e4b1e2e002470081830b0a03bc785800301ae1ae434e8dc921aa3c3207ac0091c0200d478b800302ba03c478a85851fee1ad435e86c10d4e05740788f1501ae02f41f4809f090639f422b80f4804304cc73e40099e2203c478a845901da392c78b800302ba02f434287790eee42cc8cb86c107d239f405f800907c6134c26c8eb5030e008205fc0ed1c960fa473e80d7017a027c05f80cf83721484060c9971da502fe06b80bd07d2027c38c8150801703bc78580ed1c0203c478a8f1108b2035c06080bf16fa16e430b86051e39000e0788f151e32000c2bf8f1680073c6478880031c96022c03380f11e2a116c0ae80d700160e8c8d4400b801603c478a845b019e38040798f0b05560a9c7868f0902be1ddc36080d701ba3be410a82c7068e068405140cf81e23c5422d815d01ae249c063c03502ba437c0c4400b9e3a002c78580f300ce033c0058f0b01e638040788f1508b6057406b85f9124e057405e90b321be0abc43d81d309a63ad40b7817d018d033e7008035011603c478a815d07461acc0c4400b81e2185c78a40039e22)) (q (ReplayFast.packedGroup 6 0x39f400381df03b63ad476981b72305007e7948d3b09b9000e0018f10801f18bc684400580763fda001c00f1e1e3c5c001857d000e0fbc00284b70a921324084801f1d6a1364527878f20d2421c2328849029a3c6408f8f12803f000c0028549001e13240848177096e3c3c1cf8f1707de001c8408f1919ce061c700803b01c2007c0394005800a392c01080dd1d69008601080030a963c5c0078f0f07de001c26c802d1886122478a844b00ee3b4c08284550b1d00b678b84d9029200040028e4b2112003c7878003000e358c27785670ada00cc4cb8fbb1da601dc78a400580423c5c0078f0f07de000c2be8007007e3c5424480051d6a136462184ef0ace15b44cb81191da500160108003001e026c2a5800508a1008678b800f1e1e0fbc003800122de392c0108f13005a3ad46eb8e010bfe074c05086b309aa1bb478c871903be033a016c0211e26117c000916f1c96003c7878041073e3c5c1f784d90f7a09d43b24021800245bc7258f17000615f400380051d6a136401684b502323b0476940059e2e003c78783ef000e375c70081d30d6641a43d58f1903be0084002402d9e2e003c78783ef000615f400384d90f7a1da47ed869f029a147c769829b020a00b201fcf17001e3c3c1f780030afa116406f806f090638043bc8dd72166213475a400f9e2e000c2be800700023c44033800f1e2a1c74725808b010a3c4c22f803f00b238040e980d901421acc35c84d309aa1364057869d1e323ad423681df062e0fc47698095028e033425882a50b8e3c3202cc03f1e220214789845f001e3c5438e8e4b1e2e000c2be80070826028c75a84d901b6009c62181b9167e13bc2b680c0807f3c440428f1308be003c78a871d1c96022c03380591e2e000c2be800707fa0fec7008f1b014603ac1318eb5002e3be426c81c5007e2a940dc8ed3010635ea042c00f13623c52007cf111e2e001c000845907ea021405e87790eea437c05c8f13017e392c0e98e011bae3ad426c81c5001d02fe221916e817b3c443428f1681733c5c1fa80030afa001c85990df1092134c0638e0103a6034472540859e223c5c1fa80b9017a3804072808501ca3c5c1fa84591a1a000a05ecf111e2e0fd406383cd188502e625b8f111e2e0fd422c8479000615f400384d30a361e3c37d90690ef22124789858f0ace11c45e58e4b01be120a042c0bd0ef101be001857d000e02fa01ac44301ad009e0e2918309b2003c37f40058082001c2038728800700140378001000610fc8b74003804e00d405c8e01010a000a05cce4b0172009a016c01719950016002802d1c9503760818017181d001601a80051bae009c70080b987d6001c6c0404b854a0332016c051006a00140818132800b3c5c75a80dd1d6a3c4c003802707d63c4442487691fb607140a78005004e0fac42487650d3600b478783a1077500b6037802707d6001c2098f171c023c4405c8eb509b200b4789804b00d31c74725402d9c023c4478b8eb509b200b403440dd89b23c42007d069210e0f8c007814e81af41ec78940d181d2001c000916f08863c4c22b87b080df009c01a806f111a000a037c06f1e1e02e601a8103017102fe8698f2880df0ecc013803500de3ad46eb841a80df009c0378e01010a00d4001406f829200d40378191000502f670080070ed501de0cb87e2804f009c05e80bf1e1e3c5c70084070076001c03b86b50d360efc7018c4a817f3c5c01a80bd129a00040c380bf1e2a3f148608f16817f3c5c2c280271e1e100401a80bd129a061c75a8f11109a1164859877907c102f678b80271e1e00d400080bd0ca630e47e28f150802310c05f80c71e2102fe2b88521000e380479486b30dda18cc789847120e215e205ecf190cc23c5c0138f0f000e16042c98f10805b001c223843d1c9602847894027804e016401a8132804f3c4401a80070056009c0168109020604147f48eb51da6072c05e84d3071e053437086e921221b0435387031e2e13bc276854f0caa2d644a6906d025e2bfc3428f15088e392c43181b901b642540fe40bd806a040c75a8f111e2e358426c8c4307f617bc78d40b9802e2f3a01acf111e2e00d478a83f50172161462540b99e2e00d405e80b91e22106c05f80c789b202bc0c38eb4817f3c4405c8f0f07d63c5c01a8f15096e001c3f180bf0ed102e605c83eb1e2e00d478a8001079210547008f11018e45bc72540c7800e074c35e80c38d4e1a1205ec03501723c443e084d307d63c5c78a84b7000e00048b78e4b017a3c3c20a8e01117602fe34f85850a3502f63f18041091502e678d80350c323c52057c4d509b23c642938eb480d300040574035806a000403480af88d61252034c06907d600d40008f111e2e12dc78980af1e3211b424a40af874a001c840406b9f7a1472034c48f006b3c4478b84b7000e01a478787431a2e0fbc1cf84a3210200d478c84850ae607040ed81df1da63ad408084d9029e1b8434d83b680d33c5c25b8007088e10f47258f13074a01a40518e0107fa028484084d300d63c62051c18701d502861fe804a80d310f4789845f088e05cc72580671e2e12dc0008eb509b201a41fd8f1b01060ff44078e0081073ad40e280db000e04c40c8826304ca3be4785803f01ba1b0c35f843b2122189c153814d1e1a050c784406989b20e9400390811092) (ReplayFast.packedGroup 6 0x123a01bc00b005a3ad489a80031cfa03f400e8f1308c207240488007006e34f2016c027005a38040278ed3012a075c0258f1680a7025400082a5019a11bc78e82b905660324786404b81c2018400e8f13001611840e48091000e00042c0809f009616aa027ce01000639f400e8f130316002a016c027003a3c4c0058461000639f478b8581008200b40e78ed2805b0254788800b1e2e160401a8027003a3c4c23081c90122001c000806707f63c6c1328f0b01ce00b43cd8f0d055a0e4478e404189aa3c4201acf17004e002c0e480070b0200d40ff803781b601a201ac7010d8200dc0018e7d001607240138581006a24bc7004037800639f41f48e4a806b00dc7fb90e10649009e0018e7d037a01a2005c01d1e26002c22f8f108043000c73e8f170972001c75a818d01fa35ac3d98e4a8017002c0ad80351e3a3c5c00581131c0201dc0278f0d038e3c6400e8f130122000c00080211e1e03ac0c681df03d63c44158806707f6445478d873104ca0102010cf1700d6002e01a8f1d009e3c340e38f171e3200747898091000639f4000800b1c0200dc0708ff700a61ad435c82ab05621b0434e8f0b03d6016401081db1c961614769828d1e2a06dc0c087631e1d002e01a8f1d009e3c3478b8f19003a3c4c0018e7d000201dc038800b056207ac0ed81df1da6063407f81b7004e03ac78783a122fe090c35286dc804f000c73e8f19006a3c74000804f1e1a01dc038800b056207ac0ed8ed3036e077c75a8f17000e3c542c280271e2101de07480db01ce3c547258f0b04ca097c38e85b680173c6401a8f1d08ea013c78681c71e2e00747898091000639f40009147222a1b0439880591c96024c00581b71da6076c06682c1008309dc785400b838e007478980910dde1bfc85c875f000e1e6c02087a50afa3c2c78a88370826002c787405980060312029c061010900d601a8e4b000639f406d804f1e1a0ae40e3801d1e260244788806700b100d60298f0f006a056403b4085a0823fda01ac0531e1e013c78682b91e2e3c44033803500ef1c7478a4035803a3c4c048800101d216146d886a7006a2f4a029c05300e3019c78840539e2e014c035c3ef1e2101667d8914680a7007478980911e2e013c78681c705720014700805301ce3c2c1328f1b00161d6c83483e51e21002e00e8f130742000c0054053803a3c4c04881c705720e840018e7d0972011485c875f07710016030840701c24104002404f9e2e007478980031cfa014c787804509720e840278e01080e36bc002404f800639f478b80531e1e12e478c80070002013c78e8785021e392c04a87b301fe3b4a027c0031cfa014c78780451e320784000804f08da058478482b300b2035404a80931da6222472587e90e81016600e8f131e123c3c785805904c63be46998727048a398202ccf0b0c2a3c6a029cf190002013c0298e0100b23c6c014810f01aa3c7430a8f0a80b3104c0f0800108da0584784826304ca3be47858209000639f40008761050a392a029cf17022603840018e7d006e013c78b8ff70d6a1b0438e8bad1c95013e78b8f19003a3c4c0018e7d000e000478a803d01d216147258093021e3c740278e01006e007c2058ff71e1e1acc35e861700aa1c7c3538f0b006a02b40298f091df208247c0404f9e323c5401e8e4b0002024c0878f1d009e09943098f1a809f00f47258f191e2a0004049810f02ad00f60018e7d037a021200ec03d1c96013c024801d1e323c5c0018e7d00023c4426a80ab087e110c78a8f0f0fc63d843f3404f803a3c6401e8e4b1e2e108c7008071009e038c78a8f0b087e014c78883fd09aa000c73e80070e3a0a6c78784b900d61eaa00ec01d007a392c2218f0f087e3c5478b80031cfa3c443f3875f0ef21a1200ec059003a422a02cc03d1c960004055404f9c020394038403d9e2e000c73e803d01b606f404c80851e32013c769853504763c3c25c88211d6a04b42be845c809f026478c80031cfa06f40428f1701fe070c02c81df00ee1b6c8bf804f1e1e1c0411d9073060101de38180768133000c73e803d1e2e001c06d81c9037a16043db40719e2e3c4c0018e7d1c0200dc00380711e2a102c2bf845b0f5e01ca038cf171c0200042358071092a001c21f843d1c963c3c2038d8080e33c5c0018e7d1c0200dc00380710d6641a4843879f02ea3ad404c8f0f0f563c4204cc57d1e2e380411d85210a9e02640018e7d006e001c00084111e363c4425a84d507fe158478e81d507223c3204fc0031cfa00dc003846b1e263c441fe84d5036a01ca042cf151e223c5c06f80031cfa00f404f80c30d91020e1fa8f1680df000c73e87b51f621b82027c0031cfa06dc07f80071e2e01bc3c98e01009e3c3a03bc001072a11ac0018e7d0de20a4403b8f0b02ce0afc19b4077800639f407f81c30de206942908001072a01dc78e800701ce07fc78b857d04763c3c0018e7d01fe11ac00387930b021b5c78c90690ae6134c78884671ad901de00382c1059a3c2c0208f0c809f0ea40278413068501be0018e7d0386460478a80e103023c3c11d8f110a420ff426b40598386000c73e80ff1d6a016470080e10ca206043788f0f034a148411d40598006063475a8e7d01fe001c0758f0f0f261b5c8438db91e2101060738436807f1eac8288792805b001c0f240218006))) (q (q (ReplayFast.packedGroup 6 0xb61e4802c80bb42d402d80430842049a02dc24b002e14fc02d81170982019c02e821f00a5019e021813112560cfa02ec645098a0db202dc05d00b631b202ec51309fa310c89f8c6480b744fc26040438462143c164804300b6141440a803f130d016e495803f1585010e4e08505188500b6343804300590116022896712fe07d44c2404583f20fe44fc4037817626ba013c027006e01142f68d1f0c5619ba022c027006e3b1c1f58551198e17dc84787dd0e8e1e0403586011d8e154466385f70ab2134c2be80450ae23dda022c123192900de013806706ca0dcc2a88559006e11fc02284fb0b46161c3d487350f2e246c02e805b00d20db488c90fb220a045c10f868f12123242034c73506da446487d8acd192a045c00a405d985223746128c1700ba2d5201bc02700ce0d941b985510ab2192c2be80690fba423c34485f500da00dc7358bf280db2d7462a88d10e1d01a6013806706ca154439a8797123601a488c90fb220a045c10f8be500da2faa034c02700ce0d940374067a20e1f7439a874700ce07d415a847f00d201be037801715d901be02d836c80d3083c2f54067a20e07bc3ee85b30e6a154427984fb138207d4033805b00d201b661b8c3d0a7a2ac2034c13907a2087c68b91051601019e5f7812317d5009e0fa806f00ce01a40368be908fe13ec01385a280db239c034406780de019c0368ddf03ea2ffa036c06f00da156432584f300e21ea43ee8f8680e31e048c78fea80df154463b406787d617dc84787dd0fbe1d1c3c087970f92246c033806b00de31a48968c5e80df0fac2fb908f0fba1d1c3c0806b00db377c12781f517f501ae279849d016e103425e40698ab201a40358c2f1daa07d461984df17d101ae0228c7280d3299c0228a5680cf192c27e841d0cc5011627d804480c314c433240598a7e199202ac121090d014e355829a809f0dcc83c404b8942157427b8502809319f42e4404588fe1392011c691004500fe1e683ae80770c840364015914a005201cc8a5095100465ae83510022315401c8ab317c20f441d98531081e1f1c3c0873518763eb452e4039956608b414d8c5480232d74022859d06a200fc3878601009616dc027801104ba38647ad8f0101c6011c03a86b50d360eec1cf8f628023004401c80011e020d5c4e78e5d012635ac024817a807337fc7118e0506ae011c38a869b07760e7c715401181c600447908efb008e01d435a869b07760e7c7924011855200e4782803b00220dda01cc03906620d5a027c59d0bae18ac79e825b225237841b0804f081e0e0c3e88e5317f1013e62c8bf70026331a025c59d06a208b42d486010e1e3de42988ab4808b16d42d785e504c2095c131870f0c02000470c8f3d1eb600ec1bb82a900231acc35a90750d36090400883ba807f0d4401f4041843e045c020403f98aa00fc52e40418642134201fcbb118ae14fc85b8edb043e045c094832109a230ea01ec22d00620a6a01bcc4d14be07d45fb40358a624472017c2dd1a9608b4441402d87921f042448d230a6e4584252818f211100562a68014804f17d473540238d260922010ce430d2d007e86885b0803b0f7c7b140138c92362a005c59f0b690026209826e800f1a3c1e8854d026e008c1e18f8501523e4c1a5400590fe1632001c19b05ae3e52000c0710016001478a80e9003a3c4c23081c90122000400190b88003004c75a80010007001478a8f110106007478983a52166001478a802d06390006002803d1c96002478780550126002c78a858301d207242a7801d000639f400380010e0607fc10181b705a602a40fd8ed31e160a3414a810b1d5604fc6bb85388027001401e8e4b00123c3c0018e7d00263c2c00f86e10d3210a482c8f09033e3be200fc0031cfa03f4005800714b23c42009c0031cfa03f400580051e2a160c07481c9000e0b4c10187031e22424452c40098026001401e8e4b00163c542c1801d1e2611840e480031cfa001c1d0801f1c02002400b8045076603a424187790ef61d7c34e83b903fe04a41718b0280273c441f5801d1e260e9400580051e2a160c074846109061de401690b306390016009801d1e26009c787800b08c2072404880031cfa3c5c0028e01005e3b4c01a8521006e3aac0104037803a3c4c0138f0f0016000c73e84b90742001c1f590811e2100d678b801d1e26002c0138f0f08c20e84020862d08561e82017c0ff036e14948bf8dc30edd00b6017800a8027004c005802f1e21004e0588027002638040168e011e1e002c0018e7d000e3c5c0c985810972101c4df8687137500b60018e7d004e3c3c022800b000e0fac03986b90d3e3c5c2c08d488027007478980271e1e0e8400580031cfa001c00983eb1e22095478b4013805a3ad40018e7d002603fc76981d700a61652009c02d1d6a00d4785825f1df202cc05880271e1e002c0e4801d1e26000c73e8007000200dc78482b1056608247868f1d00260e4441b869d012a024c2be8dc103fd00de0168eb5006a3c2c0138f0f0016000c73e80071e2200dc01f8f16806f000c73e81bd1a16392a01ac00105560a9c1568f0d1e123c7404b8390805b007478980271e1e0e840018e7d001611843da86e1232e00742138f12804f00b475a80031cfa002c89a87b521221c0c0138007006e02c48c1857d006a0fac0378e4b088e) (ReplayFast.packedGroup 6 0x1c402e802d17c200445e1860121ba0bd4648801d18f901c601d805d8b360174041807080f308f403e825d094d0176560859b1576017421080110a1a01c42cd402d807600b2038c53f075501be32d800e80db0c6402b855e80d7333484e8ca880cb010c008405996a643ec0ca87330d6214ea029c12916a5013e5c78be306e6333200cc06100310106307841b002100d609280650ba500c67e3824c805b08b400c4025807216fc00c4021880a004200cc05300320a6c0088021004a01d403b8ac0804b004429f8321004201e43e28fab05ea417400c838b19222dac64b8a73122a211c76a806d17860d840ea837506aa017c645847f11b2354c0f9807080430c8482e853f0022143433187c51f5600641c5801706da0dc45158a911516210c26d85c3009e01b46e389fd06c207541ba835500be2a1c23f88d91aa6039c038400f80820084012800f158d0086007804100421a4465d402180d6003c0188c68801f016453f8021190a14c42cd80411f8200d4286821f00220a6c00785e70c6e18ac2cf88790059008603788fd00de0a6c11380210082271c47d802e80df2adc01083d31305008653f81ed0042305a035c5ef1fca010202cc0210031010653f8021182e07d46584021958a010402c80210d2a0de465a40598042005c03b8b0b09be32ec01080770536087c65e864100b100860108cb080d31a5465a40218082008417b83791fa63aac67c84df197632f42a88c9a8043137c65d859b008214c465e8021216e087c14d8edb022e15f45f2806a8043008426f8cbb197a15445e440218b3615f426f8cbb197a190403780111fde153c0348041004238744ff81ef130501be020806b00421692035c4df00d232ea028c6491056331c2838ec70021010626f8cbb002e0db402080b500a2010403b806880a3010429f88fd0536087c00b8b0b1fe62d8a020c0170082014454c8a9d13fe2afc172806b156e177c2cb801080a3014400885df011201d454e89ff06a62afa028c53f00a20222020c0170a7e2a740208a9880db176435040118022022c036801700de2c12045c06d098e022a036c08b00da239c5fa8c5716ba01b4045808d1212087c04780171529023e80086110f4d02365f0806d80223142017c54900d900465598011005e022a008c59b00222acc0468735011630c45ae8a5d1cd223e41e88c3a811b1f740088c5716ba35f45fa4011863200442cd408b98aa022c559859b186201dc037801880833fcc02085c281172acc62a801711e2312c6188a5d011615d461d407b84fe089c03d408b9f860db203ac50d00e9022600b8a98810b2e3c654842f1c61020e5648509158101e6030835a80ef152c03c891280c314c4030802d0cd10186030914100c20084298911d157901d62898c8a80c301d403086430a6219a488e80771926143401d8c5280ef2f8403ac531223a2b3a002c3dd000a19e2039c0050c1501c6002904280df0c64008406d81960b6c2654003800606ca035c129059501a66588a7f1f86321202cc53f0cca1f1c39a910517a9014654e89ff1fe6170c094821f022e2afc89f829a807708b401d403582520c2c5c090ce801f38f414d4005800a01441c5801901120234047895f006a1f1c39a8747067a22fc33a82f700b2217400b836d001e211448b81f5004240fc4a38929019600fc69a830311de0c6c4a84059800a0a6c116885c80a301440028059000a190403780050c82191c4548069000a190c4a888db08c622fa034c08d011e332410f80050c860c844a8405190ba166c3e386f7011a022c4228cd1037e045c48b80151201003e04686f701160db46688844800b0144007800510a9003e007800500d207d442c406992b600962f78fe4801f2074002c00512b60234048808b00da009449f884f129e01a448e8c630f3a1b4c66881bf110e045c1af800f062101a64ad806d004a253c348884f000a24fc04680910116172449884a10a5a1e7436981bf022e01aa012c06d000a256c028808d0122211401288d5126601a464580710df21bd437e87950a5e14ac296849b124a153c30f86250caa0084275889f029233c2038c06d004a2114046808b000a06fc08b80691916005447f4069926601440468091011612dc63180690f3a1b4c66881bf062a0db2012c95b0d220014012808d012224dc631852b122e153c7d340258f3a1b8c4ad8691004a0144046808f11b60cf445f83591f662402002c00512bd01be00b8886800b0014036c84503ea014446d400580a201b44ad8025011a022c0478845117e236c4a3833d06ca37c43a586e312521b2c3f2864b0d1a153c48083c106da3344002891680db240402888db12b6151c01283591a9e21140fa894680d7152489386870e4a1c7411d85910aca0b3a034c08d0122023c46a893317b2322c770833c80a3137c4ad4025a2c60092024c02122820aea019c3cd0901008603c80490066128c116806907ae1d740358683099e0144010406b809219f42a6803d18ed01a6019822d053e01a403c89390b3e13fc0f840499286012467784a30922005c27f813c80d318e470682fb00d2024c31a84ba80d30be417b80330541019e79a838d1e9901765608ff9130d016e2b284911eca132a021c4f5202500b602e8043005a0f4c632402d8a02016c02e8043005a30c41e18ab2805b00b4481803f1575)) (q (ReplayFast.packedGroup 6 0x12000c0050026000449080248003001400680011ed2004c01e807f1ade113401d8027002e00dc003800b0279009601a803b004a180c0cc400d800a00047b480131ade113401d802700de00da000c005006a00a401e80131ade11342f9803b004e00947b591310af23d3c0e081db03be3b9475e81010056180c19a81a70de2003400082590c363cda015c0051242004a014c0050026248401a8005002600f403f8d6f089a17cc01d80271ed600a4012830f1e9e15a4301802b11c624147b484751eba3db42dd8081072e094a015c0d30056002c17f8280807b04ac0094037800a00d400b802500760db40098d6f089a0504748847b006e238c2ac8e248077001400980398be63fea009c0051ece3d7400985ef1ed500be8168004804f00940178026804b00140b78f6702f205fc75e8e91004a0d44467403589be0012017c02f13c227ba017c55d005d00ce6518b830ab22e32018c00509be0112017c55513b500b62f78004804f16247b44021804216b402040258ca6001200ed0ad061e125a00dc3cd0709001e01a8007099500461fb801080330fd4008401588120042009c3fb0021003e27d8010801706ac00740078a8a003a002c039000a006c0038049004d001e02a801b00a20074325800b000e00941b2868d0fca08d42cd4007800a001c2a284a50072006c01d8cd30d2e005c00a80310026390402d8304802b0d6400a400b89a600140038545094a00e401d854f00be002c1ac8013002b0f4c017849100f5004e0028007002e0ada005c005000e153c32d81950b36007400d8051004a0d940038039000a2d4c00a84ac800f00740078005003600e401e8049004e00ec01f8011001601840258063000e00b2005cbe10071001601c800b001e006c028801d002600b434b8547000a334c1b28024802700b4005800f0a86006401d8043004a0bdc00283611ae60a640d4827d05fa138c1a783d50865001602a80190632013c00d8051003a00cc03587370f061c2c00b836d00ba40ac7d4830706160ba41d986230c42087c02385b70346175c03080590a2e171400982a9073e0012021c59b003a006c028836500aa00b4005800f009e017411a80530f0e1f940ca8d99004e192c021868d217a004200cc019009d002e005803d803600e434b809d0059002e01c804f0016006601e801b00a200741b4806b00aa1cdc47c859a801701a4012804f005a166c2a585210076005403280191ae60dec1be82fd00d61cdc3c1830b1f52087c1d9800b08963f542c7406b803a1f7c6ab8be100c1006602a854b093e148400d8051003a0654755801900d614a42a780710fbe07b46ab8063204e0182032c01506b20bdc2908361069a0654755806519f2009a038c7370f060c2c7d4821f07663f3c2da406b8a421e643ce87370f061b4c1858fa919a2087c1d9809b00163e12032c01d0aba400c6a8879900b21e0c763806480d30154027801d003601441b2819d00a6166a00cc01900d5018e00c89f280c30064663405f803212ca02ec019085d016600c811c80ab00645474051803230a2027c019192900f600c8b8e807700644ae403380322562013c0191951009600c8be2803b0064666401b803200e401380190036003c5478025003a2f8c01c8ccd0066325402a859a804b006401c8025004f330403b802c804b0064547801d17c6006c666857d004e0094654401d8032006c007801d192a127c0278ccd0cea00e401683d91ca2330400b836d151e00f418c835d12ba3ff41b180850e660ecc3ca803b079e18ec317863908460ec471782e6803b006433a8039005a0f646608a8f07860072027c01918ee005c1b68015007100f600c8039171e0de401e89f3151e07bc0348cc0807b00641bc801b00720d748c2805f08c60f2a01dc7951f5640cc80340158032045c00a842e8037006401c835d04d6330400d895d18ee151c30e8de5045a352c5f08533014a029c005827f023a18047b68fc50ab5007600c803c8037006401c835d199a25745f1803b192a2a3c00b836d085e31dc13584310a8e006c00e8cc10956014402c8361009e09b4672803d83de27ca01dc019151e00ec66081ef13e60f4c63b403b80721514339891280730064566402d803231da012c0191982003c008847f199a0cd4547819d082e2e3c00b836d00aa07bc64a89f31c3a018c7dc8ee4803b00646668cc1004e32a2005c3c50015006600c801d004a006401c802d003a004414d848f007616b40b4403b80760074016848f00220bb42988f6a805b01843e387350076006400b802d0536215c54b821f044a08cc185847d119a260201dc02d016900d6252800e805b00e400c401d803200e401d8aba8033007400b912300ba00645f082f50c0200ec008802d0a32005c00e81411d59006602e803b002200b428c822d00321f1c3c087350a7e166c0928339006a0c1c174862505d612fc02383b504461c244218072805b00744ea805d007614fc008801d0b360ce44bc401d80ba005c116803d005a0a6c33b8897003a197425783a71bee383424c8114803b017401d801d0a7e166c008833914f20174116803b007a00643e38781003a0044286802d112e3fac1d98e0d20b616dc005862b00f1007602e8071002208b45f0829b003a01dc03a82f50309007664b805d005a2f8400e82f5078d0076605836106ca) (q (ReplayFast.packedGroup 4 0x402c0178005001a18bc33f801304a2011c0148017069a34c40058003036238ec000400b805e1802001c02d000a003431780270cfe004c31580490b62000c0698044800700b40238005001a18bc013867f0026005c1a68d31201600bc128862b009200a42bc80010086308424b4001808e003431585b100520004010825f0016006400883890005002e023802900ce00940058f8f07123e347c58f230b7a00ca005c00f002a3b0c0054017802600b4006862f004e19fc0238005002e0774698802a802f00b4013800d0c5616c40148005003a00842d78037010e012433f862f0026402c00f900f21ce005c0c6810506d635ea004c50b009a0022009c005002600b4006862b003e16bc8058029004600f4141801b000200d401f4023805a00343158049000a00bc30080230052004c006862b008e3d441388d1f1575008e02380270046010401d803909e63dcc7af85bb1ee100fe7a680191ea100d6025803f16cd007601a801c809b00d46af400586a20012025c03500d9008e011800480932b9c002404791920012022c03503b1010e01a80f6808300d409d403f806a015a01ec24f000900ee01a856a807300d40264037806a42b2015c0351a3100a67f28004804f19c40024025806a3042009c035070100363378004801700d45a840078072) (ReplayFast.packedGroup 0 0x14016800d000200bc014862b009216bc68f8009000e00c2000c02d004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30848 : (runProg 6 (evenMask 217) (s30848,get4 s30848 0) p30848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h56 h64 h78 h84 h92 h99 h108 h114 h117 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s30848 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4002,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z782 16),(R (R Z4930 u22 22) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1829,(R (R (R Z5604 u38 38) u53 53) u117 117),Z1829,Z1829⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6808 u28 28) u92 92),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4300 u53 53) u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1072 u117 117),(R Z5034 u78 78),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u56 Z2049 56),(R Z5760 u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3209 126),(R (R Z7108 u28 28) u92 92),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4539 u38 38) u53 53) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,Z5355,Z1288,Z1288⟩,⟨Z2250,(R Z6076 u99 99),Z2250,Z2250⟩,⟨Z3470,(R (R Z7530 u28 28) u92 92),Z3470,Z3470⟩⟩,⟨⟨Z561,(R (R Z4773 u22 22) u38 38),Z561,Z561⟩,⟨(R Z1601 u127 127),(R Z5487 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u16 Z2461 16),Z6472,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3708,(R Z7808 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4058 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4954 u78 78),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1870 u108 108),Z5636,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2941 57),(R Z6859 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4344,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1127 u118 118),(R Z5222 u22 22),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2095 57),Z5800,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,(R (R Z7154 u99 99) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z452,Z4590,Z452,Z452⟩,⟨(R Z1365 u28 28),Z5388,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,Z6192,Z2295,Z2295⟩,⟨Z3519,Z7611,Z3519,Z3519⟩⟩,⟨⟨Z618,Z4813,Z618,Z618⟩,⟨(R u1 Z1666 1),Z5516,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R (R (R Z6544 u28 28) u92 92) u99 99),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4096 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R (R Z4978 u78 78) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1955,Z5673,Z1955,Z1955⟩,⟨(R u57 Z3019 57),(R (R Z6922 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4408 u53 53) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5848 u53 53) u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3373,(R (R Z7254 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R Z489 u78 78),(R Z4648 u127 127),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1476,Z5424,Z1476,Z1476⟩,⟨Z2347,Z6264,Z2347,Z2347⟩,⟨Z3575,Z7704,Z3575,Z3575⟩⟩,⟨⟨Z705,(R (R Z4845 u53 53) u117 117),Z705,Z705⟩,⟨(R u114 Z1741 114),Z5544,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2632,Z6612,Z2632,Z2632⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4248 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1009 84),(R (R Z5001 u78 78) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1992 7),(R (R Z5716 u38 38) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,(R Z7005 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4464,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1232 u120 120),(R Z5329 u38 38),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2212,(R Z6004 u99 99),Z2212,Z2212⟩,⟨Z3424,(R (R Z7353 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨Z535,(R (R (R Z4720 u53 53) u117 117) u127 127),Z535,Z535⟩,⟨Z1553,(R Z5455 u38 38),Z1553,Z1553⟩,⟨Z2423,Z6408,Z2423,Z2423⟩,⟨Z3641,(R (R (R Z7751 u28 28) u92 92) u99 99),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z751 71),(R Z4875 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1779,(R Z5580 u127 127),Z1779,Z1779⟩,⟨(R u114 Z2694 114),Z6688,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4014,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z4939 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1835,Z5610,Z1835,Z1835⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6835 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z194,(R Z4312 u127 127),Z194,Z194⟩,⟨Z1103,(R (R Z5041 u78 78) u127 127),Z1103,Z1103⟩,⟨Z2067,(R Z5767 u127 127),Z2067,Z2067⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7128 u28 28) u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4550 u38 38) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5361,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2254,Z6100,Z2254,Z2254⟩,⟨Z3488,(R (R Z7568 u28 28) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4786,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R Z1605 u127 127),(R Z5493 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2482,Z6488,Z2482,Z2482⟩,⟨Z3716,(R Z7825 u99 99),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4063 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u114 Z899 114),(R Z4961 u78 78),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R (R Z1895 u38 38) u53 53),(R (R Z5648 u53 53) u117 117),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u121 Z2954 121),(R Z6867 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4367 u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1135 7),(R Z5240 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R (R Z5812 u53 53) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3333,(R Z7167 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z459,(R (R Z4607 u53 53) u117 117),Z459,Z459⟩,⟨(R Z1388 u92 92),(R Z5396 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6208 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3545,(R Z7627 u108 108),Z3545,Z3545⟩⟩,⟨⟨Z641,Z4824,Z641,Z641⟩,⟨(R u65 Z1692 65),Z5522,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2590 114),(R (R Z6560 u28 28) u92 92),(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4114 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,(R Z4982 u78 78),Z943,Z943⟩,⟨Z1968,Z5680,Z1968,Z1968⟩,⟨(R u57 Z3029 57),(R Z6928 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4422,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R (R Z5865 u53 53) u117 117) u127 127),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3380,(R Z7287 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z493,(R (R Z4660 u53 53) u117 117),Z493,Z493⟩,⟨Z1490,(R Z5432 u38 38),Z1490,Z1490⟩,⟨(R u126 Z2386 126),Z6284,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3593,(R Z7719 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4852 u38 38),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1749,Z5551,Z1749,Z1749⟩,⟨Z2646,(R Z6632 u99 99),Z2646,Z2646⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4263,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R (R (R Z5008 u38 38) u53 53) u78 78) u117 117),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u7 Z1997 7),(R Z5730 u38 38),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7043 u28 28) u92 92),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4470 u38 38),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u57 Z1244 57),Z5338,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6020,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3430,(R Z7366 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z543,(R Z4735 u78 78),Z543,Z543⟩,⟨Z1560,Z5466,Z1560,Z1560⟩,⟨Z2429,(R Z6424 u99 99),Z2429,Z2429⟩,⟨Z3647,(R (R Z7760 u28 28) u92 92),Z3647,Z3647⟩⟩,⟨⟨(R u16 Z764 16),Z4884,(R u16 Z764 16),(R u16 Z764 16)⟩,⟨Z1791,(R Z5587 u38 38),Z1791,Z1791⟩,⟨(R u84 Z2701 84),Z6712,(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z3898 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4024,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z830 1),(R Z4944 u78 78),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1856,(R (R Z5621 u53 53) u117 117),Z1856,Z1856⟩,⟨(R u56 (R u54 Z2882 54) 56),(R (R Z6843 u28 28) u92 92),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4324,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R (R (R Z5053 u53 53) u78 78) u117 117) u127 127),Z1108,Z1108⟩,⟨Z2078,(R (R Z5779 u53 53) u117 117),Z2078,Z2078⟩,⟨(R u126 Z3302 126),(R (R Z7132 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4562,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z5371 u38 38),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2258,Z6136,Z2258,Z2258⟩,⟨Z3496,(R (R (R Z7590 u28 28) u92 92) u99 99),Z3496,Z3496⟩⟩,⟨⟨(R (R (R Z597 u80 80) u92 92) u108 108),(R (R Z4795 u53 53) u117 117),(R (R (R Z597 u80 80) u92 92) u108 108),(R (R (R Z597 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R (R Z5505 u53 53) u117 117) u127 127),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6508 u99 99),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3727,(R Z7832 u99 99),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4072 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u114 (R u84 Z905 84) 114),(R Z4966 u78 78),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1902,(R (R (R Z5659 u38 38) u53 53) u117 117),Z1902,Z1902⟩,⟨(R u121 Z2958 121),(R Z6878 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4386,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R Z5248 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R (R Z5819 u53 53) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3341,(R Z7181 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z470,(R Z4619 u127 127),Z470,Z470⟩,⟨(R Z1392 u92 92),(R (R Z5413 u53 53) u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2325,Z6224,Z2325,Z2325⟩,⟨Z3550,(R (R Z7651 u28 28) u92 92),Z3550,Z3550⟩⟩,⟨⟨(R Z649 u78 78),Z4829,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1706 u99 99),(R (R Z5528 u53 53) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),(R Z6576 u99 99),(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4120 u78 78) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R (R (R Z4987 u53 53) u78 78) u117 117),Z969,Z969⟩,⟨(R Z1975 u118 118),(R (R Z5698 u53 53) u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3034 57),(R (R Z6972 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4440,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,Z5314,Z1182,Z1182⟩,⟨(R (R Z2188 u108 108) u122 122),Z5964,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3386,(R Z7316 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z517,(R (R Z4695 u53 53) u117 117),Z517,Z517⟩,⟨Z1498,Z5436,Z1498,Z1498⟩,⟨Z2402,Z6360,Z2402,Z2402⟩,⟨Z3613,(R (R (R Z7737 u28 28) u92 92) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),Z4860,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1755 114),Z5559,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2663 u99 99),(R Z6648 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3864⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4278,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1023,(R Z5014 u78 78),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R (R Z5737 u38 38) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R Z7058 u28 28) u92 92),(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R (R Z3123 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4500 u53 53) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1268 121),Z5342,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2241 u99 99),Z6040,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3445,(R Z7377 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u16 Z547 16),(R Z4741 u78 78),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1565,Z5473,Z1565,Z1565⟩,⟨(R Z2448 u127 127),Z6440,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3663,(R (R (R Z7764 u28 28) u92 92) u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u16 Z772 16),(R (R Z4894 u53 53) u117 117),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1821,Z5591,Z1821,Z1821⟩,⟨(R u114 (R u84 Z2708 84) 114),(R Z6741 u99 99),(R u114 (R u84 Z2708 84) 114),(R u114 (R u84 Z2708 84) 114)⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4046 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z4950 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5630,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u56 (R u54 Z2890 54) 56),(R (R Z6847 u28 28) u92 92),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4334,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,(R Z5200 u22 22),Z1119,Z1119⟩,⟨(R Z2082 u120 120),(R Z5788 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3317,Z7144,Z3317,Z3317⟩⟩,⟨⟨Z441,Z4582,Z441,Z441⟩,⟨Z1341,(R (R Z5378 u53 53) u117 117),Z1341,Z1341⟩,⟨Z2262,Z6172,Z2262,Z2262⟩,⟨Z3503,(R (R Z7594 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨Z605,Z4800,Z605,Z605⟩,⟨(R (R Z1657 u80 80) u92 92),Z5511,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨Z2507,Z6524,Z2507,Z2507⟩,⟨Z3737,Z7848,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4089 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u114 Z909 114),(R Z4971 u78 78),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1922 u117 117),Z5665,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2962 121),(R Z6894 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4396,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R (R Z5261 u22 22) u38 38),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,(R Z5831 u127 127),Z2151,Z2151⟩,⟨Z3355,(R (R Z7248 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z482,(R (R Z4636 u53 53) u117 117),Z482,Z482⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5420 u38 38),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2342,Z6248,Z2342,Z2342⟩,⟨Z3569,(R (R (R Z7693 u28 28) u92 92) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u16 Z654 16),(R Z4837 u127 127),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R Z1734 u38 38),(R Z5535 u38 38),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2613,Z6592,Z2613,Z2613⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4227 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1002 84),(R Z4994 u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1984 7),(R Z5707 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3058 121),(R (R (R Z6997 u28 28) u92 92) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4454 u53 53) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1209 84),Z5325,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2198,Z5984,Z2198,Z2198⟩,⟨Z3413,(R (R Z7333 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨Z523,(R (R Z4713 u53 53) u117 117),Z523,Z523⟩,⟨(R u126 Z1535 126),Z5444,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2407,Z6380,Z2407,Z2407⟩,⟨Z3620,(R (R (R Z7744 u28 28) u92 92) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z745 71),(R Z4867 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1760,(R (R Z5568 u53 53) u117 117),Z1760,Z1760⟩,⟨(R u56 Z2671 56),Z6664,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3880⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4294,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1049 u53 53),(R (R (R Z5025 u53 53) u78 78) u117 117),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2030,(R (R (R (R Z5749 u38 38) u53 53) u117 117) u127 127),Z2030,Z2030⟩,⟨(R u126 Z3198 126),(R (R Z7085 u28 28) u92 92),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4518 u38 38),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u121 Z1276 121),(R (R Z5348 u53 53) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2246,Z6060,Z2246,Z2246⟩,⟨Z3454,(R (R Z7491 u28 28) u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u16 Z553 16),(R (R (R Z4747 u53 53) u78 78) u117 117),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1580,(R Z5480 u127 127),Z1580,Z1580⟩,⟨(R Z2452 u127 127),(R (R Z6456 u28 28) u92 92),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3691,(R (R Z7768 u28 28) u92 92),Z3691,Z3691⟩⟩,⟨⟨(R u16 Z777 16),(R (R Z4924 u22 22) u78 78),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1825,(R Z5597 u127 127),Z1825,Z1825⟩,⟨(R u56 Z2832 56),(R Z6760 u108 108),(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4006 u38 38),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z783 16),(R (R (R (R Z4933 u22 22) u53 53) u78 78) u117 117),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1831,(R Z5606 u38 38),Z1831,Z1831⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6814 u108 108),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z185,Z4306,Z185,Z185⟩,⟨(R Z1073 u117 117),(R (R Z5035 u78 78) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2052 u38 38),Z5761,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 (R (R Z3210 u118 118) u122 122) 126),(R Z7114 u108 108),(R u126 (R (R Z3210 u118 118) u122 122) 126),(R u126 (R (R Z3210 u118 118) u122 122) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4540 u38 38) u53 53) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1309 u28 28) u30 30),Z5356,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2251,Z6080,Z2251,Z2251⟩,⟨Z3471,Z7538,Z3471,Z3471⟩⟩,⟨⟨(R u16 Z564 16),(R Z4776 u22 22),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R Z1602 u127 127),Z5489,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u16 Z2463 16),Z6476,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3710,(R Z7812 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4060 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z4956 u78 78),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1871,(R Z5637 u127 127),Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z6862,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4356 u53 53) u117 117),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1128 u118 118),(R Z5223 u22 22),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2112 121),(R (R Z5807 u53 53) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3322,(R Z7155 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z453,Z4594,Z453,Z453⟩,⟨Z1379,Z5390,Z1379,Z1379⟩,⟨Z2308,(R (R Z6196 u28 28) u92 92),Z2308,Z2308⟩,⟨Z3521,(R (R Z7614 u99 99) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z620,Z4816,Z620,Z620⟩,⟨(R u1 Z1669 1),(R (R Z5517 u53 53) u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2547 121),(R (R Z6548 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4105 u53 53) u78 78) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R Z4979 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,(R (R Z5676 u53 53) u117 117),Z1957,Z1957⟩,⟨(R u57 Z3020 57),Z6923,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4416,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5281 u22 22) u53 53) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R (R Z5849 u53 53) u117 117) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3375,(R (R Z7255 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z490,Z4654,Z490,Z490⟩,⟨Z1481,Z5426,Z1481,Z1481⟩,⟨(R u126 Z2377 126),(R Z6268 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3579,(R Z7708 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4847,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1743,(R (R Z5547 u53 53) u117 117),Z1743,Z1743⟩,⟨Z2633,(R Z6616 u108 108),Z2633,Z2633⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4254,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1012 84),(R (R Z5002 u38 38) u78 78),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1993 7),(R Z5717 u38 38),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7008,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4466 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,Z5330,Z1235,Z1235⟩,⟨Z2213,Z6008,Z2213,Z2213⟩,⟨Z3425,(R (R (R Z7355 u28 28) u92 92) u99 99),Z3425,Z3425⟩⟩,⟨⟨Z538,(R Z4730 u127 127),Z538,Z538⟩,⟨Z1554,(R Z5456 u38 38),Z1554,Z1554⟩,⟨Z2425,(R (R Z6412 u28 28) u92 92),Z2425,Z2425⟩,⟨Z3642,(R (R (R Z7753 u28 28) u92 92) u99 99),Z3642,Z3642⟩⟩,⟨⟨(R Z754 u80 80),Z4876,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1787,(R (R Z5582 u53 53) u117 117),Z1787,Z1787⟩,⟨(R u114 Z2695 114),(R Z6700 u108 108),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4018,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z821 1),(R Z4940 u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1836,(R (R Z5613 u53 53) u117 117),Z1836,Z1836⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6839 u28 28) u92 92),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4318,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1104,(R (R (R Z5047 u53 53) u78 78) u117 117),Z1104,Z1104⟩,⟨Z2071,(R (R Z5770 u53 53) u117 117),Z2071,Z2071⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7129 u28 28) u92 92),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4552 u38 38) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5365 u38 38),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2255,Z6108,Z2255,Z2255⟩,⟨Z3489,(R (R Z7578 u28 28) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4789,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1606,(R (R Z5499 u53 53) u117 117),Z1606,Z1606⟩,⟨Z2488,Z6492,Z2488,Z2488⟩,⟨Z3719,(R (R Z7827 u99 99) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4064 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),(R (R (R Z4962 u53 53) u78 78) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1897 u53 53),(R (R (R Z5649 u53 53) u117 117) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2955 121),(R Z6868 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4368 u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1137 7),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),(R (R (R Z5813 u53 53) u117 117) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3335,(R Z7168 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z460,(R (R Z4608 u53 53) u117 117),Z460,Z460⟩,⟨(R Z1389 u92 92),(R (R Z5399 u53 53) u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6212,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3546,(R Z7636 u99 99),Z3546,Z3546⟩⟩,⟨⟨Z644,(R Z4825 u127 127),Z644,Z644⟩,⟨(R u65 Z1694 65),Z5523,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2596 114),(R (R Z6564 u28 28) u92 92),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4116 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z945 84),(R Z4983 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1971 u118 118),(R (R Z5689 u53 53) u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3030 57),(R (R Z6961 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4426 u38 38),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5868 u127 127),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3382,Z7290,Z3382,Z3382⟩⟩,⟨⟨Z503,Z4666,Z503,Z503⟩,⟨Z1495,Z5433,Z1495,Z1495⟩,⟨(R u126 Z2388 126),Z6292,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3595,(R Z7729 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4855 u38 38) u53 53) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u114 Z1750 114),(R (R Z5555 u53 53) u117 117),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2660 u99 99),(R Z6636 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4266,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1019 84),(R (R Z5010 u38 38) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u71 Z2007 71),(R (R Z5731 u38 38) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3119 u92 92) u122 122),(R Z7046 u99 99),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),Z4478,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1245 57),(R Z5339 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2238 u108 108),Z6028,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3437,Z7367,Z3437,Z3437⟩⟩,⟨⟨Z544,(R Z4737 u78 78),Z544,Z544⟩,⟨Z1562,(R (R Z5469 u53 53) u117 117),Z1562,Z1562⟩,⟨Z2432,Z6428,Z2432,Z2432⟩,⟨Z3649,(R (R Z7761 u28 28) u92 92),Z3649,Z3649⟩⟩,⟨⟨(R u16 Z768 16),(R (R Z4885 u53 53) u117 117),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1818,Z5588,Z1818,Z1818⟩,⟨(R u84 Z2702 84),(R (R Z6721 u28 28) u92 92),(R u84 Z2702 84),(R u84 Z2702 84)⟩,(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4030,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R Z4945 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1857,(R Z5624 u127 127),Z1857,Z1857⟩,⟨(R u56 Z2884 56),(R (R (R Z6844 u28 28) u92 92) u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4326 u38 38),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1110,(R (R Z5056 u78 78) u127 127),Z1110,Z1110⟩,⟨(R Z2079 u120 120),(R Z5782 u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3303 126),(R (R (R Z7133 u28 28) u92 92) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4564,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5372 u38 38) u127 127),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2259,Z6152,Z2259,Z2259⟩,⟨Z3498,(R (R Z7591 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z598 u80 80) u92 92) u108 108),Z4797,(R (R (R Z598 u80 80) u92 92) u108 108),(R (R (R Z598 u80 80) u92 92) u108 108)⟩,⟨(R Z1654 u92 92),(R Z5508 u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R Z2504 u80 80),Z6512,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3729,(R Z7843 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z35,(R Z4082 u78 78),Z35,Z35⟩,⟨(R u114 (R u84 Z906 84) 114),(R Z4967 u78 78),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1919,(R Z5661 u38 38),Z1919,Z1919⟩,⟨(R u121 Z2959 121),(R Z6879 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4390,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z5821,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,(R Z7184 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z476,Z4623,Z476,Z476⟩,⟨Z1393,(R (R (R Z5414 u53 53) u117 117) u127 127),Z1393,Z1393⟩,⟨Z2334,Z6232,Z2334,Z2334⟩,⟨Z3563,(R Z7672 u99 99),Z3563,Z3563⟩⟩,⟨⟨(R Z650 u78 78),Z4831,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1712,(R Z5531 u127 127),Z1712,Z1712⟩,⟨(R (R u114 Z2610 114) u122 122),Z6580,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4196 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),(R Z4989 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1976 u118 118),(R Z5701 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3046 121),(R Z6975 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4441,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 Z1191 56),Z5319,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2189,Z5968,Z2189,Z2189⟩,⟨Z3388,(R (R Z7322 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z518,(R (R Z4696 u53 53) u117 117),Z518,Z518⟩,⟨Z1499,Z5438,Z1499,Z1499⟩,⟨Z2403,(R (R Z6364 u28 28) u92 92),Z2403,Z2403⟩,⟨Z3615,(R (R Z7739 u28 28) u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z723 7),Z4861,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,Z5561,Z1756,Z1756⟩,⟨(R Z2664 u99 99),(R Z6652 u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3866⟩⟩,⟨⟨⟨Z163,Z4284,Z163,Z163⟩,⟨(R Z1044 u22 22),(R (R (R Z5017 u53 53) u78 78) u117 117),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u71 Z2019 71),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7059,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4506,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),Z5344,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,Z6048,Z2243,Z2243⟩,⟨Z3446,(R (R Z7379 u99 99) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z548,(R Z4742 u78 78),Z548,Z548⟩,⟨Z1566,Z5474,Z1566,Z1566⟩,⟨Z2449,Z6444,Z2449,Z2449⟩,⟨Z3670,(R (R (R Z7765 u28 28) u92 92) u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u16 Z773 16),(R (R Z4899 u53 53) u117 117),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1822,Z5593,Z1822,Z1822⟩,⟨(R u84 Z2712 84),(R Z6744 u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4048 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R Z4951 u78 78) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5631 u127 127),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z6852 u108 108),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨Z247,Z4340,Z247,Z247⟩,⟨(R Z1124 u118 118),(R (R (R Z5204 u22 22) u53 53) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2083,(R (R Z5792 u53 53) u117 117),Z2083,Z2083⟩,⟨Z3318,(R Z7145 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z446,(R Z4586 u127 127),Z446,Z446⟩,⟨Z1358,Z5380,Z1358,Z1358⟩,⟨Z2264,Z6180,Z2264,Z2264⟩,⟨Z3505,(R (R Z7595 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨Z606,Z4806,Z606,Z606⟩,⟨(R (R Z1658 u80 80) u92 92),Z5512,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u57 Z2522 57),Z6528,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3739,(R Z7849 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4091 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u114 Z910 114),(R Z4972 u78 78),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R Z1923 u117 117),(R (R Z5668 u53 53) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2963 121),(R Z6897 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4402,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5833 u53 53) u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3357,(R (R (R Z7250 u28 28) u92 92) u99 99),Z3357,Z3357⟩⟩,⟨⟨Z486,Z4644,Z486,Z486⟩,⟨(R (R Z1470 u30 30) u61 61),Z5421,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2344,Z6252,Z2344,Z2344⟩,⟨Z3570,(R (R Z7694 u28 28) u92 92),Z3570,Z3570⟩⟩,⟨⟨Z657,Z4839,Z657,Z657⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R (R Z5538 u38 38) u53 53) u117 117),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2619,Z6596,Z2619,Z2619⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4228 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1003 84),(R Z4995 u78 78),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1986 7),(R Z5710 u38 38),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3059 121),(R (R Z6999 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4455 u53 53) u117 117),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1210,(R Z5326 u127 127),Z1210,Z1210⟩,⟨Z2204,Z5988,Z2204,Z2204⟩,⟨Z3415,(R Z7336 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z525,(R (R Z4715 u53 53) u117 117),Z525,Z525⟩,⟨(R u126 Z1539 126),Z5447,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2409,Z6392,Z2409,Z2409⟩,⟨Z3632,(R (R Z7747 u28 28) u92 92),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z746 71),Z4869,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1767,Z5570,Z1767,Z1767⟩,⟨(R u56 Z2672 56),Z6672,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4297 u53 53) u117 117),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1050,(R Z5027 u78 78),Z1050,Z1050⟩,⟨(R u56 Z2036 56),Z5754,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3199 126),(R Z7091 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z387,(R Z4524 u38 38),Z387,Z387⟩,⟨(R u121 Z1277 121),Z5350,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2247,(R (R Z6064 u28 28) u92 92),Z2247,Z2247⟩,⟨Z3456,Z7500,Z3456,Z3456⟩⟩,⟨⟨Z555,(R Z4749 u78 78),Z555,Z555⟩,⟨Z1590,Z5481,Z1590,Z1590⟩,⟨(R Z2453 u127 127),Z6460,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3692,(R Z7793 u108 108),Z3692,Z3692⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4925 u22 22) u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1826,(R Z5598 u38 38),Z1826,Z1826⟩,⟨(R u56 Z2833 56),(R (R Z6769 u28 28) u92 92),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4010,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z4937 u78 78),Z811,Z811⟩,⟨Z1832,(R (R Z5607 u38 38) u127 127),Z1832,Z1832⟩,⟨(R (R Z2874 u117 117) u120 120),Z6817,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4310 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1074 u117 117),(R Z5037 u78 78),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2057,(R (R Z5764 u53 53) u117 117),Z2057,Z2057⟩,⟨Z3228,(R (R Z7118 u28 28) u92 92),Z3228,Z3228⟩⟩,⟨⟨(R u65 Z418 65),(R Z4546 u38 38),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5358,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2252,Z6084,Z2252,Z2252⟩,⟨Z3472,Z7545,Z3472,Z3472⟩⟩,⟨⟨(R Z570 u28 28),(R Z4777 u22 22),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1603 u127 127),(R (R Z5490 u53 53) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u16 Z2472 16),(R Z6480 u108 108),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3713,(R (R Z7823 u99 99) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4061 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 (R u84 Z894 84) 114),(R Z4958 u78 78),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R Z1893 u38 38),(R (R Z5643 u53 53) u117 117),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2947 57),(R Z6864 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z289,Z4364,Z289,Z289⟩,⟨Z1129,(R Z5227 u22 22),Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z5809,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3323,(R Z7159 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z456,Z4595,Z456,Z456⟩,⟨Z1384,(R (R Z5393 u53 53) u117 117),Z1384,Z1384⟩,⟨Z2310,Z6200,Z2310,Z2310⟩,⟨Z3524,(R Z7617 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z621,Z4818,Z621,Z621⟩,⟨(R u1 Z1672 1),Z5519,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R (R Z6552 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4107 u53 53) u78 78) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),(R (R Z4980 u38 38) u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1961,Z5678,Z1961,Z1961⟩,⟨(R u57 Z3021 57),(R Z6925 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4420 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,(R Z5852 u127 127),Z2171,Z2171⟩,⟨Z3376,(R Z7261 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4658 u53 53) u117 117),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1485,(R (R Z5427 u53 53) u117 117),Z1485,Z1485⟩,⟨(R u126 Z2380 126),Z6272,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3589,(R (R Z7714 u99 99) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4849 u38 38),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u114 Z1744 114),Z5549,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2634,Z6620,Z2634,Z2634⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4256,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1015 84),(R (R Z5005 u38 38) u78 78),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1995 7),(R (R (R Z5721 u38 38) u53 53) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7018 u99 99) u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4467 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),Z5333,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2228,Z6012,Z2228,Z2228⟩,⟨Z3427,(R (R Z7357 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z540,(R Z4732 u127 127),Z540,Z540⟩,⟨Z1557,(R (R (R Z5460 u38 38) u53 53) u117 117),Z1557,Z1557⟩,⟨Z2427,Z6416,Z2427,Z2427⟩,⟨Z3644,(R (R (R Z7755 u28 28) u92 92) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u16 Z759 16),(R (R Z4879 u53 53) u117 117),(R u16 Z759 16),(R u16 Z759 16)⟩,⟨Z1788,(R (R (R Z5583 u53 53) u117 117) u127 127),Z1788,Z1788⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6704,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4020,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R (R Z4941 u38 38) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1837,Z5615,Z1837,Z1837⟩,⟨(R u56 (R u54 Z2879 54) 56),(R (R Z6840 u28 28) u92 92),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4320,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R (R Z5050 u78 78) u127 127),Z1105,Z1105⟩,⟨Z2074,Z5772,Z2074,Z2074⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7130 u28 28) u92 92) u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4554,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1322,(R Z5366 u38 38),Z1322,Z1322⟩,⟨Z2256,Z6120,Z2256,Z2256⟩,⟨Z3491,(R (R Z7588 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z595 u80 80) u92 92) u108 108),Z4791,(R (R (R Z595 u80 80) u92 92) u108 108),(R (R (R Z595 u80 80) u92 92) u108 108)⟩,⟨(R u16 Z1614 16),(R Z5502 u127 127),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2501 u108 108),(R (R Z6496 u28 28) u92 92),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3722,(R (R Z7828 u99 99) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4065 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z4964 u78 78),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1898,(R Z5652 u127 127),Z1898,Z1898⟩,⟨(R u121 Z2956 121),(R Z6874 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z296,Z4370,Z296,Z296⟩,⟨(R u7 Z1139 7),(R Z5245 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),(R Z5816 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3337,(R Z7169 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z462,Z4614,Z462,Z462⟩,⟨(R Z1390 u92 92),Z5401,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6216,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3547,(R Z7639 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R Z646 u78 78),(R Z4827 u38 38),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1703 65),Z5524,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 Z2602 114),(R (R Z6568 u28 28) u92 92),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4118 u78 78) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z948 84),(R Z4984 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1973 u118 118),Z5691,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3031 57),(R Z6964 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4430,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R (R Z5871 u53 53) u117 117) u127 127),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3384,(R (R Z7310 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨Z514,(R Z4670 u127 127),Z514,Z514⟩,⟨Z1496,Z5434,Z1496,Z1496⟩,⟨(R u126 Z2391 126),Z6352,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3596,(R (R (R Z7734 u28 28) u92 92) u99 99),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z719 7),(R Z4857 u38 38),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1752 114),Z5557,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2661,(R (R Z6640 u99 99) u108 108),Z2661,Z2661⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4274,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R (R Z5011 u38 38) u78 78) u127 127),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u71 Z2012 71),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),(R Z7049 u108 108),(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),Z4482,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),Z5340,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6032,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3441,Z7369,Z3441,Z3441⟩⟩,⟨⟨Z545,(R Z4738 u78 78),Z545,Z545⟩,⟨Z1563,Z5471,Z1563,Z1563⟩,⟨Z2434,Z6432,Z2434,Z2434⟩,⟨Z3651,(R (R Z7762 u28 28) u92 92),Z3651,Z3651⟩⟩,⟨⟨(R u16 Z770 16),Z4887,(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1819,Z5589,Z1819,Z1819⟩,⟨(R u114 Z2706 114),Z6732,(R u114 Z2706 114),(R u114 Z2706 114)⟩,(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4036 u53 53) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R Z4947 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1860,Z5625,Z1860,Z1860⟩,⟨(R u56 Z2885 56),(R (R Z6845 u28 28) u92 92),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4328 u38 38),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R Z5196 u22 22),Z1114,Z1114⟩,⟨(R Z2080 u120 120),(R (R Z5784 u53 53) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3306 126),(R (R Z7136 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z436,(R (R Z4573 u53 53) u117 117),Z436,Z436⟩,⟨(R Z1339 u122 122),Z5374,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2260,Z6160,Z2260,Z2260⟩,⟨Z3500,(R (R Z7592 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z599,(R Z4798 u127 127),Z599,Z599⟩,⟨(R (R Z1655 u80 80) u92 92),Z5509,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6516,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3733,(R Z7844 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4084 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,(R (R Z4968 u38 38) u78 78),Z907,Z907⟩,⟨(R Z1920 u117 117),Z5663,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2960 121),Z6888,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4392,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R Z5256 u22 22),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2131,(R Z5822 u127 127),Z2131,Z2131⟩,⟨Z3352,(R (R Z7217 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z480,Z4624,Z480,Z480⟩,⟨Z1447,(R Z5417 u127 127),Z1447,Z1447⟩,⟨Z2336,Z6240,Z2336,Z2336⟩,⟨Z3564,(R (R (R Z7690 u28 28) u92 92) u99 99),Z3564,Z3564⟩⟩,⟨⟨Z651,Z4833,Z651,Z651⟩,⟨Z1714,(R Z5532 u38 38),Z1714,Z1714⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z6584,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4203 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z999 84),(R (R Z4990 u78 78) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1977,(R (R Z5703 u53 53) u117 117),Z1977,Z1977⟩,⟨(R u121 Z3047 121),(R (R Z6992 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4443,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1202 56),Z5320,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2194,Z5976,Z2194,Z2194⟩,⟨Z3390,(R Z7325 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z519,Z4704,Z519,Z519⟩,⟨(R u126 Z1530 126),(R (R Z5439 u53 53) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2404,Z6368,Z2404,Z2404⟩,⟨Z3616,(R (R Z7740 u28 28) u92 92),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4864 u53 53) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u114 Z1757 114),(R (R Z5562 u53 53) u117 117),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R Z2665 u99 99),Z6656,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3868⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4286,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5019 u78 78),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u71 Z2023 71),(R (R Z5746 u38 38) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7061 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4510 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1271 121),Z5345,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2244,Z6052,Z2244,Z2244⟩,⟨Z3451,(R Z7384 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z550,(R Z4744 u78 78),Z550,Z550⟩,⟨Z1571,Z5476,Z1571,Z1571⟩,⟨(R Z2450 u127 127),Z6448,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3689,(R (R Z7766 u28 28) u92 92),Z3689,Z3689⟩⟩,⟨⟨(R u16 Z774 16),(R (R (R Z4900 u53 53) u117 117) u127 127),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1823,(R (R Z5594 u53 53) u117 117),Z1823,Z1823⟩,⟨Z2825,Z6753,Z2825,Z2825⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4055 u22 22) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R Z4952 u78 78),Z859,Z859⟩,⟨(R (R Z1868 u99 99) u108 108),Z5633,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z6856 u99 99),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R Z268 u22 22),Z4342,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1125 u118 118),(R Z5214 u22 22),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2086 57),Z5794,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,(R Z7148 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z447,(R Z4587 u127 127),Z447,Z447⟩,⟨(R Z1363 u28 28),(R Z5381 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2266,Z6184,Z2266,Z2266⟩,⟨Z3506,(R (R Z7596 u28 28) u92 92),Z3506,Z3506⟩⟩,⟨⟨Z609,(R (R Z4809 u53 53) u117 117),Z609,Z609⟩,⟨Z1659,Z5513,Z1659,Z1659⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6532,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3741,(R Z7850 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4092 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R (R (R Z4975 u53 53) u78 78) u117 117),Z917,Z917⟩,⟨Z1951,Z5670,Z1951,Z1951⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6910 u99 99),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4405 u53 53) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5267 u22 22) u38 38) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R (R Z5834 u53 53) u117 117) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3359,(R (R Z7252 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z487 u78 78),(R Z4646 u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5422,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2345,(R (R Z6256 u28 28) u92 92),Z2345,Z2345⟩,⟨Z3572,(R (R Z7696 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u16 Z663 16),Z4840,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R Z1736 u50 50),(R (R Z5541 u38 38) u127 127),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2620,Z6600,Z2620,Z2620⟩,Z3833⟩⟩,⟨⟨⟨Z87,(R (R (R Z4239 u22 22) u53 53) u117 117),Z87,Z87⟩,⟨(R u84 Z1006 84),(R (R (R Z4998 u53 53) u78 78) u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1987 7),(R (R (R Z5713 u38 38) u53 53) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3060 121),(R (R Z7000 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4456 u53 53) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1219 84),Z5327,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2207,(R (R Z5992 u28 28) u92 92),Z2207,Z2207⟩,⟨Z3420,(R Z7339 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z526,(R (R Z4716 u53 53) u117 117),Z526,Z526⟩,⟨(R u126 Z1541 126),(R (R Z5450 u53 53) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2413,Z6400,Z2413,Z2413⟩,⟨Z3633,(R (R (R Z7749 u28 28) u92 92) u99 99),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4872 u53 53) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1770,(R Z5571 u127 127),Z1770,Z1770⟩,⟨Z2674,(R Z6676 u108 108),Z2674,Z2674⟩,Z3882⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4298 u53 53) u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1051,(R Z5029 u78 78),Z1051,Z1051⟩,⟨(R u56 Z2038 56),(R (R Z5757 u53 53) u117 117),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3202 126),(R (R Z7097 u28 28) u92 92),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4526 u38 38),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z5351 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,Z6068,Z2248,Z2248⟩,⟨Z3458,(R Z7518 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u16 Z557 16),(R (R Z4750 u78 78) u127 127),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1591,Z5483,Z1591,Z1591⟩,⟨Z2454,Z6464,Z2454,Z2454⟩,⟨Z3696,(R (R Z7799 u99 99) u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u16 Z779 16),(R (R (R Z4926 u22 22) u38 38) u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1827,(R Z5601 u38 38),Z1827,Z1827⟩,⟨(R u56 Z2834 56),(R Z6775 u108 108),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4012,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z4938 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1833,Z5608,Z1833,Z1833⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6819 u28 28) u92 92),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z189,(R Z4311 u127 127),Z189,Z189⟩,⟨(R Z1075 u117 117),(R (R (R Z5038 u53 53) u78 78) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2058,Z5766,Z2058,Z2058⟩,⟨Z3231,(R Z7124 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z421 65),(R Z4548 u38 38),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5359 u53 53) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2253,Z6092,Z2253,Z2253⟩,⟨Z3475,(R Z7551 u99 99),Z3475,Z3475⟩⟩,⟨⟨Z574,(R (R (R Z4780 u22 22) u53 53) u117 117),Z574,Z574⟩,⟨(R Z1604 u127 127),Z5492,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6484,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3715,(R Z7824 u99 99),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4062 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u114 Z897 114),(R Z4959 u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5646 u127 127),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6865 u99 99) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z292,(R Z4366 u127 127),Z292,Z292⟩,⟨(R u7 Z1132 7),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R Z5810 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,(R Z7163 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z458,Z4602,Z458,Z458⟩,⟨Z1386,Z5395,Z1386,Z1386⟩,⟨(R (R Z2316 u46 46) u61 61),Z6204,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3525,(R Z7623 u108 108),Z3525,Z3525⟩⟩,⟨⟨Z625,(R (R Z4822 u53 53) u117 117),Z625,Z625⟩,⟨(R u1 Z1678 1),(R Z5520 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u114 Z2589 114),(R (R (R Z6556 u28 28) u92 92) u108 108),(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4108 u53 53) u78 78) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z942 u20 20),(R Z4981 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1963,(R Z5679 u127 127),Z1963,Z1963⟩,⟨(R u57 Z3022 57),Z6926,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4421,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5290 u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,(R (R Z5864 u53 53) u117 117),Z2180,Z2180⟩,⟨Z3378,Z7284,Z3378,Z3378⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4659 u53 53) u117 117),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1487,Z5429,Z1487,Z1487⟩,⟨(R u126 Z2382 126),Z6276,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3591,(R Z7717 u99 99),Z3591,Z3591⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4851 u38 38),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u114 Z1746 114),(R Z5550 u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2635,Z6628,Z2635,Z2635⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4262,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5007 u38 38) u78 78),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1996 7),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7019 u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4468 u127 127),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u57 Z1242 57),(R (R Z5336 u53 53) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6016 u108 108),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3428,(R (R (R Z7358 u28 28) u92 92) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z541,(R (R Z4734 u22 22) u78 78),Z541,Z541⟩,⟨Z1558,(R (R Z5463 u38 38) u127 127),Z1558,Z1558⟩,⟨Z2428,Z6420,Z2428,Z2428⟩,⟨Z3645,(R (R (R Z7759 u28 28) u92 92) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u16 Z761 16),(R Z4882 u127 127),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1790,(R Z5586 u127 127),Z1790,Z1790⟩,⟨Z2700,Z6708,Z2700,Z2700⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4022,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z825 1),(R Z4942 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1838,(R Z5616 u127 127),Z1838,Z1838⟩,⟨(R u56 (R u54 Z2881 54) 56),(R (R (R Z6841 u28 28) u92 92) u99 99),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4322,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,(R (R (R Z5052 u53 53) u78 78) u117 117),Z1107,Z1107⟩,⟨(R Z2077 u120 120),(R Z5773 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7131 u28 28) u92 92),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4560,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R (R Z5369 u38 38) u53 53) u117 117),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2257,Z6124,Z2257,Z2257⟩,⟨Z3495,(R (R Z7589 u28 28) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4792,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5504 u53 53) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6500,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3725,(R (R Z7829 u99 99) u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4070 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z904 84),(R (R Z4965 u78 78) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1899,(R Z5658 u38 38),Z1899,Z1899⟩,⟨(R u121 Z2957 121),Z6876,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z298 u78 78),Z4372,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1141 7),(R (R Z5246 u22 22) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z5818,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3339,(R (R Z7178 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z469,(R Z4618 u127 127),Z469,Z469⟩,⟨(R Z1391 u92 92),(R (R Z5408 u53 53) u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2321 u61 61),(R Z6220 u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3548,(R (R (R Z7648 u28 28) u92 92) u108 108),Z3548,Z3548⟩⟩,⟨⟨(R Z647 u78 78),Z4828,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1704 65),Z5525,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),Z6572,(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4119 u78 78) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z952 84),(R Z4986 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1974 u118 118),(R Z5692 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3032 57),Z6965,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4434,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),Z1177,Z1177⟩,⟨(R Z2187 u122 122),Z5956,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3385,(R Z7313 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z515,(R Z4671 u127 127),Z515,Z515⟩,⟨Z1497,Z5435,Z1497,Z1497⟩,⟨Z2401,Z6356,Z2401,Z2401⟩,⟨Z3609,(R (R Z7736 u28 28) u92 92),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z720 7),Z4859,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 Z1754 114),(R Z5558 u127 127),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R Z2662 u99 99),(R Z6644 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3863⟩⟩,⟨⟨⟨Z141,Z4276,Z141,Z141⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5013 u78 78),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u71 Z2013 71),(R Z5736 u38 38),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u122 122),Z7055,(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R (R Z3121 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4499 u53 53) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),(R Z5341 u38 38),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2240 u99 99) u108 108),Z6036,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3443,(R Z7370 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z546,(R Z4739 u78 78),Z546,Z546⟩,⟨Z1564,(R Z5472 u127 127),Z1564,Z1564⟩,⟨Z2438,(R Z6436 u108 108),Z2438,Z2438⟩,⟨Z3661,(R (R (R Z7763 u28 28) u92 92) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u16 Z771 16),(R Z4888 u127 127),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1820,Z5590,Z1820,Z1820⟩,⟨(R u114 (R u84 Z2707 84) 114),(R (R Z6738 u28 28) u92 92),(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩,(R Z3982 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4042,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4948 u53 53) u78 78) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1863,(R (R Z5628 u53 53) u117 117),Z1863,Z1863⟩,⟨(R u56 Z2888 56),(R (R Z6846 u28 28) u92 92),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4332,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1116,(R (R Z5197 u22 22) u38 38),Z1116,Z1116⟩,⟨(R Z2081 u120 120),(R (R (R Z5785 u53 53) u117 117) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7141 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z440,(R (R Z4575 u53 53) u117 117),Z440,Z440⟩,⟨(R (R Z1340 u92 92) u122 122),Z5375,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2261,Z6168,Z2261,Z2261⟩,⟨Z3501,(R (R (R Z7593 u28 28) u92 92) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z602,Z4799,Z602,Z602⟩,⟨(R Z1656 u80 80),(R Z5510 u38 38),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6520 u108 108),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3735,Z7846,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4086 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u114 Z908 114),(R Z4969 u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1921 u117 117),Z5664,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2961 121),(R (R Z6891 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4394,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R Z5260 u22 22) u38 38),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,(R (R Z5828 u53 53) u117 117),Z2136,Z2136⟩,⟨Z3353,(R Z7244 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z481,(R (R Z4635 u53 53) u117 117),Z481,Z481⟩,⟨Z1461,Z5418,Z1461,Z1461⟩,⟨Z2339,Z6244,Z2339,Z2339⟩,⟨Z3566,(R (R Z7692 u28 28) u92 92),Z3566,Z3566⟩⟩,⟨⟨(R u16 Z653 16),(R (R Z4834 u53 53) u117 117),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R (R Z1733 u38 38) u50 50),(R Z5534 u38 38),(R (R Z1733 u38 38) u50 50),(R (R Z1733 u38 38) u50 50)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z6588 u108 108),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4212 u22 22) u38 38),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1000 84),(R (R Z4991 u38 38) u78 78),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1981 7),(R (R (R Z5704 u53 53) u117 117) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3048 121),(R (R (R Z6994 u28 28) u92 92) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z334,Z4444,Z334,Z334⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5323 u53 53) u117 117),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2196,Z5980,Z2196,Z2196⟩,⟨Z3412,(R Z7328 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z522,(R Z4706 u127 127),Z522,Z522⟩,⟨(R u126 Z1533 126),Z5441,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2405,(R Z6376 u99 99),Z2405,Z2405⟩,⟨Z3619,(R (R (R Z7741 u28 28) u92 92) u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z742 71),Z4866,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u114 Z1758 114),(R Z5565 u127 127),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2666,(R Z6660 u108 108),Z2666,Z2666⟩,Z3875⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4288,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5020 u78 78) u127 127),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R Z2024 u99 99),(R (R (R Z5748 u38 38) u53 53) u117 117),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 Z3195 126),(R Z7064 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4512 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),Z5347,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2245,Z6056,Z2245,Z2245⟩,⟨Z3452,(R Z7394 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u16 Z551 16),(R Z4746 u78 78),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1574,(R (R Z5477 u53 53) u117 117),Z1574,Z1574⟩,⟨(R Z2451 u127 127),Z6452,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3690,(R (R Z7767 u28 28) u92 92),Z3690,Z3690⟩⟩,⟨⟨(R u16 Z775 16),(R (R Z4923 u22 22) u78 78),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1824,Z5596,Z1824,Z1824⟩,⟨(R u56 Z2830 56),(R (R Z6754 u28 28) u92 92),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4056 u22 22) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,(R Z4953 u78 78),Z864,Z864⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z5634 u53 53) u117 117),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u57 Z2940 57),Z6858,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z269 u38 38),Z4343,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1126 u118 118),(R (R (R Z5218 u22 22) u53 53) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2089 57),(R (R Z5798 u53 53) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3320,(R Z7153 u99 99),Z3320,Z3320⟩⟩,⟨⟨Z450,(R Z4588 u127 127),Z450,Z450⟩,⟨(R Z1364 u28 28),(R (R Z5386 u53 53) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2267,Z6188,Z2267,Z2267⟩,⟨Z3517,Z7604,Z3517,Z3517⟩⟩,⟨⟨Z615,(R Z4812 u127 127),Z615,Z615⟩,⟨(R u1 Z1663 1),Z5514,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R (R Z6536 u28 28) u92 92),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4093 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z928,(R Z4977 u78 78),Z928,Z928⟩,⟨Z1954,(R Z5671 u127 127),Z1954,Z1954⟩,⟨Z3018,Z6919,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4407 u53 53) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z5269 u22 22),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2160 u58 58),(R Z5837 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3372,(R (R (R Z7253 u28 28) u92 92) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z488 u78 78),(R Z4647 u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5423,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2346,Z6260,Z2346,Z2346⟩,⟨Z3574,(R Z7701 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4842,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1738 u38 38) u50 50),Z5542,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨Z2623,(R Z6604 u99 99),Z2623,Z2623⟩,Z3835⟩⟩,⟨⟨⟨Z88,(R (R (R Z4240 u22 22) u53 53) u117 117),Z88,Z88⟩,⟨(R u84 Z1008 84),(R Z5000 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1990 7),(R Z5715 u38 38),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3069 u127 127),(R Z7002 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4462,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1220 84),Z5328,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2210,Z5996,Z2210,Z2210⟩,⟨Z3422,(R Z7349 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z529,(R (R (R Z4719 u53 53) u117 117) u127 127),Z529,Z529⟩,⟨(R u126 Z1544 126),Z5452,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2415,Z6404,Z2415,Z2415⟩,⟨Z3635,(R (R (R (R Z7750 u28 28) u92 92) u99 99) u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z749 71),Z4874,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,(R (R Z5577 u53 53) u117 117),Z1773,Z1773⟩,⟨(R u56 Z2683 56),Z6680,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3883⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4299 u53 53) u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1054,(R (R (R Z5032 u53 53) u78 78) u117 117),Z1054,Z1054⟩,⟨(R u56 Z2047 56),Z5759,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3203 126),(R Z7103 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4527 u38 38),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z5353,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2249,Z6072,Z2249,Z2249⟩,⟨Z3469,(R (R (R Z7527 u28 28) u92 92) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u16 Z559 16),(R Z4771 u22 22),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1600,Z5486,Z1600,Z1600⟩,⟨Z2459,(R Z6468 u99 99),Z2459,Z2459⟩,⟨Z3707,(R Z7802 u99 99),Z3707,Z3707⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4929 u22 22) u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1828,(R Z5603 u38 38),Z1828,Z1828⟩,⟨(R Z2851 u53 53),Z6805,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3998⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30848 ok30848)
