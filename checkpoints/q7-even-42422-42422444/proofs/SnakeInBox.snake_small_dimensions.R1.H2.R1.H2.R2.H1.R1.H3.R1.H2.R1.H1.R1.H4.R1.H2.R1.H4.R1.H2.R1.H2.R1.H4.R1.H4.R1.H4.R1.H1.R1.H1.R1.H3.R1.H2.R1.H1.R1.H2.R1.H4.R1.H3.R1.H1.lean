import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s36385 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 57349) (lf 57349)) (node (lf 12819095707) (lf 119855223881739) (lf 12819095707) (lf 12819095707)) (node (lf 855787295844155546) (lf 15301853284) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253867162) (lf 855775192826560544) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 1188959098322862084) (lf 3277151) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 88859811120685952352403462) (lf 7084369473998944649260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14161633475) (lf 134703462531104) (lf 14161633475) (lf 14161633475)) (lf 1099005867797004484)) (node (node (lf 3288473613) (lf 954857688062918700) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 7822257256844736544822) (lf 1433647) (lf 1433647)) (node (lf 113813212455107) (lf 1103496271471706186) (lf 113813212455107) (lf 113813212455107)) (lf 13503584176538181550126)) (node (node (lf 10671546515) (lf 1008908580441292858) (lf 10671546515) (lf 10671546515)) (node (lf 9002839869819446395028) (lf 109964048711744) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 941365585509941392) (lf 8781343810401557757964) (lf 941365585509941392) (lf 941365585509941392)) (lf 3227907))) (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 10625756967207516176400) (lf 16644104312) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 69823350956087) (lf 1103489669972656136) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701855) (lf 828753601907441700) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1155211) (lf 3342703) (lf 1155211) (lf 1155211)) (node (lf 12416508041) (lf 1035937877001551916) (lf 12416508041) (lf 12416508041)) (node (lf 112713432342661) (lf 1103509463061299236) (lf 112713432342661) (lf 112713432342661)) (lf 128108608643271)) (node (node (lf 1543675923) (lf 837768496066019380) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 109963377623094) (lf 12819226795) (lf 12819226795)) (node (lf 5436448781) (lf 5682272789415183171592) (lf 5436448781) (lf 5436448781)) (lf 2023603)) (node (node (lf 101715094462613) (lf 1008911878976176192) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505339063) (lf 1116998269160849472) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698569923) (lf 7453277316283856453644) (lf 14698569923) (lf 14698569923)) (lf 3178765))) (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 100065759117336) (lf 1351717) (lf 1351717)) (node (lf 864796144299262110) (lf 1103492968776024076) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332689952801) (lf 1044936279760633894) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1044936279761125512) (lf 126455380754476) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12027736546106338197510) (lf 134702523875376) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9076870068535266164902)) (node (node (lf 46732801122323) (lf 1116991672695062580) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460909) (lf 1035927978309894198) (lf 12953460909) (lf 12953460909)) (node (lf 6376005711) (lf 828753600028393480) (lf 6376005711) (lf 6376005711)) (lf 2040055)) (node (node (lf 14698143899) (lf 1638539) (lf 14698143899) (lf 14698143899)) (node (lf 12416639157) (lf 125357748371556) (lf 12416639157) (lf 12416639157)) (node (lf 14161600663) (lf 855765297221861396) (lf 14161600663) (lf 14161600663)) (lf 3326229))) (node (node (node (lf 11074183301) (lf 3260753) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 8412670144302153367576) (lf 15369347237) (lf 15369347237)) (node (lf 1153027620231151800) (lf 1103478675795738646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369789635) (lf 909835988728627270) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302673) (lf 1008889885857349643) (lf 1302673) (lf 1302673)) (node (lf 26941055131685) (lf 1008916279774150708) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035271) (lf 1103489673596534846) (lf 128107132035271) (lf 128107132035271)) (lf 16040878251)) (node (node (lf 12147925125) (lf 1026920779659116598) (lf 12147925125) (lf 12147925125)) (node (lf 12550824099) (lf 112162668904506) (lf 12550824099) (lf 12550824099)) (node (lf 16040714439) (lf 828743704692031500) (lf 16040714439) (lf 16040714439)) (lf 2105533)) (node (node (lf 120958896783508) (lf 981901273039798283) (lf 120958896783508) (lf 120958896783508)) (node (lf 136902151184537) (lf 125358553464916) (lf 136902151184537) (lf 136902151184537)) (node (lf 189124053729304) (lf 855785094336987158) (lf 189124053729304) (lf 189124053729304)) (lf 3195173)))) (node (node (node (node (lf 548869) (lf 3375413) (lf 548869) (lf 548869)) (node (lf 14966841503) (lf 123154363039840) (lf 14966841503) (lf 14966841503)) (node (lf 12685107381) (lf 16644030584) (lf 12685107381) (lf 12685107381)) (node (lf 15101305051) (lf 855777391849848864) (lf 15101305051) (lf 15101305051))) (node (node (lf 10268778629) (lf 3391845) (lf 10268778629) (lf 10268778629)) (node (lf 12282355879) (lf 7084387488397454164012) (lf 12282355879) (lf 12282355879)) (node (lf 55531042086981) (lf 134705744511008) (lf 55531042086981) (lf 55531042086981)) (lf 1099005867796758692)) (node (node (lf 5435957257) (lf 1008900880973791243) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 9150422830154240180278) (lf 7449485359) (lf 7449485359)) (node (lf 13758980291) (lf 1103509466014089296) (lf 13758980291) (lf 13758980291)) (lf 974947)) (node (node (lf 1253401) (lf 1116994971229945914) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 116561118134336) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728595) (lf 6272631652368769122316) (lf 1728595) (lf 1728595)) (lf 3318163))) (node (node (node (lf 1204359) (lf 3244351) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 1032203) (lf 2886000675) (lf 2886000675)) (node (lf 96111964126363120197550110) (lf 1103503963624030216) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913288357382577569822) (lf 936849888569327652) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 11879620745) (lf 8265060173910305767468) (lf 11879620745) (lf 11879620745)) (node (lf 125908377247941) (lf 1103486373450989606) (lf 125908377247941) (lf 125908377247941)) (lf 128108608413863)) (node (node (lf 5570224147) (lf 918833285130780683) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 116560447045686) (lf 16040583343) (lf 16040583343)) (node (lf 121510062301381) (lf 7010438362724686807048) (lf 121510062301381) (lf 121510062301381)) (lf 1108019663920054450)) (node (node (lf 84122707067016) (lf 12886040640) (lf 84122707067016) (lf 84122707067016)) (node (lf 105015642841239) (lf 1026937276695609428) (lf 105015642841239) (lf 105015642841239)) (node (lf 5704933397) (lf 936849886958714892) (lf 5704933397) (lf 5704933397)) (lf 3293453))) (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275589) (lf 105563317338136) (lf 55528894275589) (lf 55528894275589)) (node (lf 35738356162593) (lf 1103472078591655956) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564942032) (lf 909828291207708714) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 385041) (lf 3539327) (lf 385041) (lf 385041)) (node (lf 90067113590792198824411146) (lf 6863008549512073887796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113812943986883) (lf 1103492971191943216) (lf 113812943986883) (lf 113812943986883)) (lf 197920146923622)) (node (node (lf 10268876947) (lf 837769590141796363) (lf 10268876947) (lf 10268876947)) (node (lf 864788446912544912) (lf 900825491073138746) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449731147) (lf 909828288926007304) (lf 7449731147) (lf 7449731147)) (lf 2023607)) (node (node (lf 120409073901723) (lf 954875276826345483) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288719513) (lf 136352864649336) (lf 106115288719513) (lf 106115288719513)) (node (lf 16577519767) (lf 828755799856988180) (lf 16577519767) (lf 16577519767)) (lf 3277079))) (node (node (node (lf 1105927) (lf 3490133) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 8486484142194890063896) (lf 99517413499013) (lf 99517413499013)) (node (lf 1597507) (lf 1103490770423824406) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 936859785516154954) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433739) (lf 10200743947) (lf 1433739) (lf 1433739)) (node (lf 3020251173) (lf 109963243405364) (lf 3020251173) (lf 3020251173)) (node (lf 114912455598217) (lf 1103509464806129726) (lf 114912455598217) (lf 114912455598217)) (lf 15973761194)) (node (node (lf 7822230218758660702340) (lf 12214919222) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 29140480991253) (lf 119859250413626) (lf 29140480991253) (lf 29140480991253)) (node (lf 1513254010252525584) (lf 7453151215494289850380) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 140753864720572)) (node (node (lf 1302559) (lf 14227767307) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 1117009264277127252) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 1071957876451164182) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211559)))) (node (node (node (node (lf 286731) (lf 3506485) (lf 286731) (lf 286731)) (node (lf 35736342700049) (lf 15301640203) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953559213) (lf 1103466580228128776) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 111063023042592) (lf 15101305045) (lf 15101305045))) (node (node (lf 13490069641) (lf 3228009) (lf 13490069641) (lf 13490069641)) (node (lf 8486322024707295297670) (lf 7822284272944942678060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713432342723) (lf 1103478676735262756) (lf 112713432342723) (lf 112713432342723)) (lf 61029942616103)) (node (node (lf 9731940489) (lf 11543085063) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 8412580088802280210486) (lf 4228243495) (lf 4228243495)) (node (lf 14698504387) (lf 5460866824533992112136) (lf 14698504387) (lf 14698504387)) (lf 679987)) (node (node (lf 18143619768329) (lf 109964048203783) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578646) (lf 123158187999296) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107586627) (lf 828753600296828940) (lf 6107586627) (lf 6107586627)) (lf 3547567))) (node (node (node (lf 1335435) (lf 3350935) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 8043555118842196099096) (lf 12013838499) (lf 12013838499)) (node (lf 106115691405471) (lf 134699569905676) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321423) (lf 828759099599880230) (lf 15101321423) (lf 15101321423))) (node (node (lf 9887797121270329483274) (lf 3424633) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 15637717129) (lf 116559775957036) (lf 15637717129) (lf 15637717129)) (node (lf 8412670172896167502018) (lf 1103496269055787046) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 135805726941383)) (node (node (lf 14161191059) (lf 954862086377865268) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 119858981978166) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990906280989769924) (lf 828747002958528520) (lf 990906280989769924) (lf 990906280989769924)) (lf 2007221)) (node (node (lf 101165338624136) (lf 116561655005191) (lf 101165338624136) (lf 101165338624136)) (node (lf 135802505322647) (lf 14631370842) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510330671253) (lf 8191210129628363997196) (lf 121510330671253) (lf 121510330671253)) (lf 3244303))) (node (node (node (lf 4630814725) (lf 3342663) (lf 4630814725) (lf 4630814725)) (node (lf 11611185315) (lf 1035937875659374616) (lf 11611185315) (lf 11611185315)) (node (lf 106115691421873) (lf 1103486372243030036) (lf 106115691421873) (lf 106115691421873)) (node (lf 140752589668560) (lf 7674701312056231444522) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 647179) (lf 819738704125280280) (lf 647179) (lf 647179)) (node (lf 11745468587) (lf 819754096684089396) (lf 11745468587) (lf 11745468587)) (node (lf 15503794375) (lf 134702926594110) (lf 15503794375) (lf 15503794375)) (lf 16712016103)) (node (node (lf 14295408787) (lf 918834384642424843) (lf 14295408787) (lf 14295408787)) (node (lf 3959873587) (lf 105565599039546) (lf 3959873587) (lf 3959873587)) (node (lf 14027448523) (lf 7674701293364533772296) (lf 14027448523) (lf 14027448523)) (lf 141303956299961)) (node (node (lf 12684845205) (lf 1026932874555457612) (lf 12684845205) (lf 12684845205)) (node (lf 136901614297241) (lf 123158993305676) (lf 136901614297241) (lf 136901614297241)) (node (lf 135254024700054) (lf 101165136347158) (lf 135254024700054) (lf 135254024700054)) (lf 3195163))) (node (node (node (lf 581639) (lf 3342681) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 125354526933016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5570617411) (lf 1103486372645683226) (lf 5570617411) (lf 5570617411)) (node (lf 7047258211) (lf 1071984267011932264) (lf 7047258211) (lf 7047258211))) (node (node (lf 1695879) (lf 810742494416699403) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 954862085505450036) (lf 97318390292621) (lf 97318390292621)) (node (lf 936859236700815496) (lf 1103503967650562116) (lf 936859236700815496) (lf 936859236700815496)) (lf 827469)) (node (node (lf 10256524826167014998022) (lf 1116992772475125814) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 169328347742228) (lf 1026922978078392378) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085573325) (lf 8781316788803793485836) (lf 123709085573325) (lf 123709085573325)) (lf 1720444884563509310)) (node (node (lf 6375612447) (lf 116556688949259) (lf 6375612447) (lf 6375612447)) (node (lf 1414162721943142426) (lf 136354072559706) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12765570287405265141786) (lf 7453223280784909303834) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326247)))) (node (node (node (node (lf 548899) (lf 3424567) (lf 548899) (lf 548899)) (node (lf 10625756950164884619280) (lf 125352782102539) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1548461) (lf 1103475376321282056) (lf 1548461) (lf 1548461)) (node (lf 1810645) (lf 936853181466918944) (lf 1810645) (lf 1810645))) (node (node (lf 106507) (lf 3244399) (lf 106507) (lf 106507)) (node (lf 15637733541) (lf 864785694911365164) (lf 15637733541) (lf 15637733541)) (node (lf 125907840311491) (lf 1103490771363348516) (lf 125907840311491) (lf 125907840311491)) (lf 108203214782563847118798918)) (node (node (lf 14026940553) (lf 1116987274648551468) (lf 14026940553) (lf 14026940553)) (node (lf 11879702695) (lf 1008916279908368438) (lf 11879702695) (lf 11879702695)) (node (lf 44535388921869) (lf 828739306377019400) (lf 44535388921869) (lf 44535388921869)) (lf 2007251)) (node (node (lf 2214797333) (lf 954868683447631936) (lf 2214797333) (lf 2214797333)) (node (lf 101717107957927) (lf 1026926276613275712) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916691) (lf 7231889365801174908940) (lf 14295916691) (lf 14295916691)) (lf 3227913))) (node (node (node (lf 1597603) (lf 3522881) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 9150359763266782461976) (lf 15235080355) (lf 15235080355)) (node (lf 105015911309471) (lf 1103478675124649996) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008928926708908190) (lf 891813892429758502) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 11610988677) (lf 3187075) (lf 11610988677) (lf 11610988677)) (node (lf 15637880969) (lf 123156845821996) (lf 15637880969) (lf 15637880969)) (node (lf 8412670172895966150788) (lf 1103478677137915946) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9076870068535266394310)) (node (node (lf 12013756563) (lf 1026919677798285323) (lf 12013756563) (lf 12013756563)) (node (lf 1369129474381414416) (lf 125356540198966) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 990906280989720716) (lf 1044909887320227848) (lf 990906280989720716) (lf 990906280989720716)) (lf 8523800679)) (node (node (lf 10404368998033136959498) (lf 126457260073062) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076626847213796245654) (lf 123158725116000) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 8781559983183671934988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178773))) (node (node (node (lf 13221568645) (lf 3342667) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565667) (lf 7822338305145354944536) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557171377) (lf 1103509461987557396) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778806339) (lf 909831590682116158) (lf 6778806339) (lf 6778806339))) (node (node (lf 647215) (lf 864774695634010123) (lf 647215) (lf 647215)) (node (lf 12550791339) (lf 837768495193604148) (lf 12550791339) (lf 12550791339)) (node (lf 8486430125394151096454) (lf 134704134553680) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638241481)) (node (node (lf 14295441557) (lf 954863185889493046) (lf 14295441557) (lf 14295441557)) (node (lf 12148170899) (lf 13423296570) (lf 12148170899) (lf 12148170899)) (node (lf 13893198023) (lf 6051198665889813790732) (lf 13893198023) (lf 13893198023)) (lf 1121531563521933496)) (node (node (lf 12684796045) (lf 13690830859) (lf 12684796045) (lf 12684796045)) (node (lf 12416622745) (lf 13691240524) (lf 12416622745) (lf 12416622745)) (node (lf 6510256153) (lf 1044917583901622294) (lf 6510256153) (lf 6510256153)) (lf 3211553))) (node (node (node (lf 1630343) (lf 3490139) (lf 1630343) (lf 1630343)) (node (lf 10846928735012479320070) (lf 10201579544) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15235326147) (lf 134701985955872) (lf 15235326147) (lf 15235326147)) (lf 13134550210374361710628)) (node (node (lf 7600842271574581133446) (lf 837764092583575563) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 792728653582860428) (lf 126455917625396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1044949476249731208) (lf 1103496271203270726) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 69826438291535)) (node (node (lf 10268893331) (lf 918836583665713163) (lf 10268893331) (lf 10268893331)) (node (lf 103916265447573) (lf 954873085050912832) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556881) (lf 828747003226963980) (lf 123709085556881) (lf 123709085556881)) (lf 141303889002688)) (node (node (lf 4228112407) (lf 14630469639) (lf 4228112407) (lf 4228112407)) (node (lf 105015911211163) (lf 136354475212896) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 909828290133966874) (lf 122610245066907) (lf 122610245066907)) (lf 3309867))))) (node (node (node (node (node (lf 90117) (lf 3260721) (lf 90117) (lf 90117)) (node (lf 14966579355) (lf 1026943867054456843) (lf 14966579355) (lf 14966579355)) (node (lf 846779546229620890) (lf 1117018060370149476) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253801626) (lf 936839987327189024) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1188963496369373188) (lf 3318163) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11745419427) (lf 7527091331768779194412) (lf 11745419427) (lf 11745419427)) (node (lf 15235375299) (lf 134703730999328) (lf 15235375299) (lf 15235375299)) (lf 1099005867797004452)) (node (node (lf 5435957261) (lf 954857684640038923) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 8264979114614571089974) (lf 3288719403) (lf 3288719403)) (node (lf 120410416455883) (lf 1103509465611436106) (lf 120410416455883) (lf 120410416455883)) (lf 16040911055)) (node (node (lf 12282159251) (lf 1026922976333217803) (lf 12282159251) (lf 12282159251)) (node (lf 9002857884217955877012) (lf 7822338327135587500096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008921229322190992) (lf 101164465258508) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3252619))) (node (node (node (lf 1335429) (lf 3440955) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 16643981323) (lf 1335331) (lf 1335331)) (node (lf 69823350956079) (lf 1103490769484300296) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451359) (lf 828755800930730020) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1269899) (lf 3482023) (lf 1269899) (lf 1269899)) (node (lf 15637880999) (lf 13423181868) (lf 15637880999) (lf 15637880999)) (node (lf 125908377215173) (lf 1103512761596231716) (lf 125908377215173) (lf 125908377215173)) (lf 135805726957799)) (node (node (lf 1812111379) (lf 864790088797028363) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 8412634131997808754742) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082885) (lf 675614713043927048) (lf 114912724082885) (lf 114912724082885)) (lf 1859795)) (node (node (lf 101715094462601) (lf 1026926274868150283) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 981896882375311436) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569875) (lf 855785093665898508) (lf 14698569875) (lf 14698569875)) (lf 3195149))) (node (node (node (lf 2483101701) (lf 3260741) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275619) (lf 102264782405656) (lf 55528894275619) (lf 55528894275619)) (node (lf 864796144030826654) (lf 1103509461450686476) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510223393) (lf 1071957877524906022) (lf 6510223393) (lf 6510223393))) (node (node (lf 139275) (lf 3408255) (lf 139275) (lf 139275)) (node (lf 1044936280432230536) (lf 136350985551916) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1468229558381068294) (lf 1103486374122078256) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 1908841)) (node (node (lf 46732801155093) (lf 1116991672963498036) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686289) (lf 136351656640566) (lf 11879686289) (lf 11879686289)) (node (lf 7449747535) (lf 6494019600652427411464) (lf 7449747535) (lf 7449747535)) (lf 16712130743)) (node (node (lf 12550627475) (lf 136352864723064) (lf 12550627475) (lf 12550627475)) (node (lf 101717107974297) (lf 15436677222) (lf 101717107974297) (lf 101717107974297)) (node (lf 16577716423) (lf 936830091722489876) (lf 16577716423) (lf 16577716423)) (lf 3162391))) (node (node (node (lf 13221666949) (lf 3293521) (lf 13221666949) (lf 13221666949)) (node (lf 12148056197) (lf 116558433779736) (lf 12148056197) (lf 12148056197)) (node (lf 1153027620231151792) (lf 134702523662358) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15369789603) (lf 936857586492899398) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433745) (lf 1026904284635267079) (lf 1433745) (lf 1433745)) (node (lf 26941055131661) (lf 1026930678283665460) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614601) (lf 1103490773108179006) (lf 114912455614601) (lf 114912455614601)) (lf 16040681643)) (node (node (lf 14295408773) (lf 1026920777309929483) (lf 14295408773) (lf 14295408773)) (node (lf 12550824083) (lf 116560715481146) (lf 12550824083) (lf 12550824083)) (node (lf 16040845519) (lf 7010429357724455305228) (lf 16040845519) (lf 16040845519)) (lf 2007261)) (node (node (lf 120958896783500) (lf 1026937272333533268) (lf 120958896783500) (lf 120958896783500)) (node (lf 16711622809) (lf 126458065109076) (lf 16711622809) (lf 16711622809)) (node (lf 189124053827608) (lf 882806692101259286) (lf 189124053827608) (lf 189124053827608)) (lf 3227941)))) (node (node (node (node (lf 155655) (lf 3391797) (lf 155655) (lf 155655)) (node (lf 999903581552459926) (lf 1035953267681312868) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685107373) (lf 1103458883646619656) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 999892582073188384) (lf 14832853205) (lf 14832853205))) (node (node (lf 13490004101) (lf 3457381) (lf 13490004101) (lf 13490004101)) (node (lf 15503581351) (lf 102266124582956) (lf 15503581351) (lf 15503581351)) (node (lf 11953868503918561476612) (lf 134706147213344) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1892455)) (node (node (lf 3288604689) (lf 1008900883859898412) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 900825490804703286) (lf 3154468903) (lf 3154468903)) (node (lf 14698520779) (lf 1103512764549021776) (lf 14698520779) (lf 14698520779)) (lf 974931)) (node (node (lf 18143619768341) (lf 1116994971498381370) (lf 18143619768341) (lf 18143619768341)) (node (lf 65424633159703) (lf 9150539929242110165056) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107603027) (lf 7010501415318493364236) (lf 6107603027) (lf 6107603027)) (lf 3350935))) (node (node (node (lf 1335431) (lf 3277119) (lf 1335431) (lf 1335431)) (node (lf 3422871587) (lf 136348502573176) (lf 3422871587) (lf 3422871587)) (node (lf 96114251522628260181950494) (lf 1103509461182251016) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101321435) (lf 1044936279626416164) (lf 15101321435) (lf 15101321435))) (node (node (lf 9887652990688889487364) (lf 3252619) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15637815461) (lf 112161729380396) (lf 15637815461) (lf 15637815461)) (node (lf 117111747289221) (lf 1103489671985922086) (lf 117111747289221) (lf 117111747289221)) (lf 131407143526599)) (node (node (lf 10134659219) (lf 918833289358835764) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 9150539923744552026166) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 7305586267904576503816) (lf 114912724033677) (lf 114912724033677)) (lf 2040053)) (node (node (lf 101165338640532) (lf 1116998269764829248) (lf 101165338640532) (lf 101165338640532)) (node (lf 100617327796375) (lf 14228717652) (lf 100617327796375) (lf 100617327796375)) (node (lf 5704818709) (lf 999900281742016524) (lf 5704818709) (lf 5704818709)) (lf 3326221))) (node (node (node (lf 4630618117) (lf 3227975) (lf 4630618117) (lf 4630618117)) (node (lf 10773132750418740527108) (lf 954873082366558232) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 175926223028272) (lf 1103473178103300116) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709958095056) (lf 936849888971980842) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 647185) (lf 774702707851493400) (lf 647185) (lf 647185)) (node (lf 10994466657705893576714) (lf 7084369478396991160372) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13490512067) (lf 1103496269726875696) (lf 13490512067) (lf 13490512067)) (lf 136904835916005)) (node (node (lf 99516071190675) (lf 837769595577647158) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 7822284280641524072506) (lf 1466419) (lf 1466419)) (node (lf 6375989319) (lf 936849886690279432) (lf 6375989319) (lf 6375989319)) (lf 2039929)) (node (node (lf 120409073868947) (lf 981896874993221643) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184567) (lf 116561923440716) (lf 136902151184567) (lf 136902151184567)) (node (lf 135254830104774) (lf 7453250299084138692628) (lf 135254830104774) (lf 135254830104774)) (lf 3293463))) (node (node (node (lf 73735) (lf 3178841) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 119856968712216) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 1103492969447112726) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 1044946176573243466) (lf 1859779) (lf 1859779))) (node (node (lf 1695883) (lf 1116976279532273688) (lf 1695883) (lf 1695883)) (node (lf 26941055082509) (lf 8043699249423435006004) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 1103512763341062206) (lf 128106595131529) (lf 128106595131529)) (lf 15973564586)) (node (node (lf 1237015) (lf 12214255627) (lf 1237015) (lf 1237015)) (node (lf 169328347856932) (lf 123157785346106) (lf 169328347856932) (lf 169328347856932)) (node (lf 12396644407632502292496) (lf 7674512144379207122956) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 69826438225983)) (node (node (lf 2214846491) (lf 1117009264881107028) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814629418) (lf 123159932829786) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275482) (lf 7674701301061115166742) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227943)))) (node (node (node (node (lf 548875) (lf 3522869) (lf 548875) (lf 548875)) (node (lf 53330676293657) (lf 15301959780) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581245) (lf 134699301470216) (lf 1581245) (lf 1581245)) (node (lf 15101305037) (lf 114361557975072) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490135177) (lf 3309929) (lf 13490135177) (lf 13490135177)) (node (lf 11879637157) (lf 8265006130714777223212) (lf 11879637157) (lf 11879637157)) (node (lf 117111478853827) (lf 134702523777060) (lf 117111478853827) (lf 117111478853827)) (lf 57731273252903)) (node (node (lf 11879456909) (lf 11543830572) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 105565330604086) (lf 7449468967) (lf 7449468967)) (node (lf 8043708269824413548682) (lf 6051162634893771505672) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1666396739890462770)) (node (node (lf 2214797335) (lf 918839882200645643) (lf 2214797335) (lf 2214797335)) (node (lf 11437512780695877238806) (lf 1008911878103760960) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1745107) (lf 7453232280287582666764) (lf 1745107) (lf 1745107)) (lf 3383707))) (node (node (node (lf 1597579) (lf 3375425) (lf 1597579) (lf 1597579)) (node (lf 15235063971) (lf 8264916047727113371672) (lf 15235063971) (lf 15235063971)) (node (lf 106115691372719) (lf 1103472078054785036) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321375) (lf 8781442903887011250214) (lf 15101321375) (lf 15101321375))) (node (node (lf 11611021453) (lf 3449251) (lf 11611021453) (lf 11611021453)) (node (lf 12416589961) (lf 9150539918246993887276) (lf 12416589961) (lf 12416589961)) (node (lf 7822338331541218279556) (lf 1103503965637296166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 135805726941351)) (node (node (lf 10403111059) (lf 981883680853491723) (lf 10403111059) (lf 10403111059)) (node (lf 1369129474381430828) (lf 8412724203990356328502) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 936861435992506508) (lf 101164196823048) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523817079)) (node (node (lf 1269787) (lf 116561655423060) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 1026943873765376096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 7453376395475658784780) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3260687))) (node (node (node (lf 9463472261) (lf 3162443) (lf 9463472261) (lf 9463472261)) (node (lf 12148056227) (lf 13423018008) (lf 12148056227) (lf 12148056227)) (node (lf 106115691389105) (lf 1103489670777962516) (lf 106115691389105) (lf 106115691389105)) (node (lf 140752589652176) (lf 8191210146121038413866) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 385031) (lf 837753097467133963) (lf 385031) (lf 385031)) (node (lf 102815948431523) (lf 7084387492795500675124) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893165251) (lf 134703329247300) (lf 13893165251) (lf 13893165251)) (lf 15638257865)) (node (node (lf 117110136283283) (lf 918834388870463542) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 9150449853951027707962) (lf 12282405043) (lf 12282405043)) (node (lf 14027448519) (lf 5534689831825006821388) (lf 14027448519) (lf 14027448519)) (lf 1153058410315284712)) (node (node (lf 14832328853) (lf 1035940073541779532) (lf 14832328853) (lf 14832328853)) (node (lf 12953526453) (lf 125358016593996) (lf 12953526453) (lf 12953526453)) (node (lf 135254830006422) (lf 855766396733489174) (lf 135254830006422) (lf 135254830006422)) (lf 3244315))) (node (node (node (lf 1122439) (lf 3359067) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 9150611964845915668504) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 1103509462390210586) (lf 13356277955) (lf 13356277955)) (node (lf 6778806309) (lf 8781541996272953114686) (lf 6778806309) (lf 6778806309))) (node (node (lf 1433759) (lf 810742500255236140) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 119858847760436) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560226109437932765320) (lf 1103509465208782916) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 827437)) (node (node (lf 10256632912558071889926) (lf 100064014286859) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973740197) (lf 136351925076026) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085573321) (lf 7453160222693544607756) (lf 123709085573321) (lf 123709085573321)) (lf 17249018081)) (node (node (lf 2080595991) (lf 1008926169741606919) (lf 2080595991) (lf 2080595991)) (node (lf 105016045559979) (lf 14630764634) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610379350171) (lf 828753601236353050) (lf 122610379350171) (lf 122610379350171)) (lf 3162411)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207516225560) (lf 15436144742) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1564735) (lf 1103478674856214536) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 999903577189629984) (lf 1810637) (lf 1810637))) (node (node (lf 221195) (lf 3260783) (lf 221195) (lf 221195)) (node (lf 12416589991) (lf 918844286689706028) (lf 12416589991) (lf 12416589991)) (node (lf 125908377182403) (lf 1103492970386636836) (lf 125908377182403) (lf 125908377182403)) (lf 108203214782563847118798886)) (node (node (lf 14027202705) (lf 1116987274916986924) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 1026930678417883190) (lf 12819243183) (lf 12819243183)) (node (lf 42336231399437) (lf 7453115184498247565320) (lf 42336231399437) (lf 42336231399437)) (lf 2007219)) (node (node (lf 1677893641) (lf 981890277923356683) (lf 1677893641) (lf 1677893641)) (node (lf 101717107957911) (lf 126456722931776) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794259) (lf 7453250294686092181516) (lf 1794259) (lf 1794259)) (lf 3260681))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 98966247473176) (lf 12013887651) (lf 12013887651)) (node (lf 7084410014100092207262) (lf 134702523580428) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1843297) (lf 909828290939273254) (lf 1843297) (lf 1843297))) (node (node (lf 13758472325) (lf 3219847) (lf 13758472325) (lf 13758472325)) (node (lf 828759099600830600) (lf 9150593961442522431532) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670172896167501956) (lf 134702523826218) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 9076870068535266394278)) (node (node (lf 14161240211) (lf 12080701492) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 9150611981338590085174) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 6272631650169745866760) (lf 1695823) (lf 1695823)) (lf 8523800631)) (node (node (lf 85232590957989897410068490) (lf 1638407) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651826838) (lf 1035953272043389028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653250196) (lf 828744804740546580) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195157))) (node (node (node (lf 10000375941) (lf 3178833) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436579) (lf 8265060162915189489688) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197695665) (lf 1103512760522489876) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913024067) (lf 1044939579503476798) (lf 6913024067) (lf 6913024067))) (node (node (lf 81605370723245044590002182) (lf 109961364430872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550758563) (lf 105565196386356) (lf 12550758563) (lf 12550758563)) (node (lf 114912455614661) (lf 134705074077790) (lf 114912455614661) (lf 114912455614661)) (lf 16712016073)) (node (node (lf 99516071190661) (lf 981884780365135883) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550856883) (lf 1117002671233892410) (lf 12550856883) (lf 12550856883)) (node (lf 14966972619) (lf 6124985642184786214924) (lf 14966972619) (lf 14966972619)) (lf 1153058410180968632)) (node (node (lf 14832279693) (lf 1117004866834595916) (lf 14832279693) (lf 14832279693)) (node (lf 16711622837) (lf 119860995244116) (lf 16711622837) (lf 16711622837)) (node (lf 8120868889) (lf 828752501456273430) (lf 8120868889) (lf 8120868889)) (lf 3244321))) (node (node (node (lf 1122313) (lf 3539291) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 7527082324569524437036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13624729795) (lf 16443179040) (lf 13624729795) (lf 13624729795)) (lf 128108474425541)) (node (node (lf 1187857) (lf 918828891043889196) (lf 1187857) (lf 1187857)) (node (lf 846773498580123788) (lf 136351522422836) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1663051) (lf 1103503967784779846) (lf 1663051) (lf 1663051)) (lf 69826438291503)) (node (node (lf 100615985504407) (lf 954865381221548043) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973625493) (lf 1026930679088971840) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085524113) (lf 7010456379322219577356) (lf 123709085524113) (lf 123709085524113)) (lf 3162371)) (node (node (lf 6375596055) (lf 14630469643) (lf 6375596055) (lf 6375596055)) (node (lf 102816351084699) (lf 15033417824) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 936849887898239002) (lf 122610245001371) (lf 122610245001371)) (lf 3326251))))) (node (node (node (node (node (lf 155653) (lf 3309873) (lf 155653) (lf 155653)) (node (lf 12819095703) (lf 15033491552) (lf 12819095703) (lf 12819095703)) (node (lf 855786745484361882) (lf 136354877866086) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 990912328639266970) (lf 1044926379994693664) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1188963496839159814) (lf 3342687) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12282290339) (lf 100067101294636) (lf 12282290339) (lf 12282290339)) (node (lf 8338874188302428700867) (lf 134704133701664) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9003056068993060733092)) (node (node (lf 2214731785) (lf 954857688331354156) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 8412553067204515938358) (lf 3288719399) (lf 3288719399)) (node (lf 13893214411) (lf 1103512764146368586) (lf 13893214411) (lf 13893214411)) (lf 16040911023)) (node (node (lf 12282224791) (lf 12483354682) (lf 12282224791) (lf 12282224791)) (node (lf 9002857885867424645268) (lf 8265060184905422045248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008921229322158224) (lf 855760899175350284) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3260675))) (node (node (node (lf 1597573) (lf 3506491) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 16644137080) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705591) (lf 1103492968507588616) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913153249393756454942) (lf 7453250307880231714852) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1400971) (lf 3359091) (lf 1400971) (lf 1400971)) (node (lf 15637733513) (lf 1117002670294368300) (lf 15637733513) (lf 15637733513)) (node (lf 117111478853765) (lf 1103478676869480486) (lf 117111478853765) (lf 117111478853765)) (lf 131407277777095)) (node (node (lf 5570207763) (lf 109963243479092) (lf 5570207763) (lf 5570207763)) (node (lf 12819226791) (lf 112162400469046) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082829) (lf 6124994647185017716744) (lf 114912724082829) (lf 114912724082829)) (lf 1859763)) (node (node (lf 101715094446217) (lf 12886007872) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669479) (lf 13691846732) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 882806691430170636) (lf 1744981) (lf 1744981)) (lf 3244301))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338053) (lf 900825488791437336) (lf 29140078338053) (lf 29140078338053)) (node (lf 860289795624386718) (lf 1103464382010146836) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025212113) (lf 828759099868315690) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 139271) (lf 3441023) (lf 139271) (lf 139271)) (node (lf 1044936280432214152) (lf 11543756844) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1468229558850871302) (lf 1103489672657010736) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 66527500755045)) (node (node (lf 10182836929063844724740) (lf 98965107228724) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106114751766673) (lf 12214845494) (lf 106114751766673) (lf 106114751766673)) (node (lf 5302214727) (lf 882806691161735176) (lf 5302214727) (lf 5302214727)) (lf 2023655)) (node (node (lf 14698111123) (lf 13422878846) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297269) (lf 16644636792) (lf 136901614297269) (lf 136901614297269)) (node (lf 14966907031) (lf 1044916484389994516) (lf 14966907031) (lf 14966907031)) (lf 3211543))) (node (node (node (lf 13221798021) (lf 3342673) (lf 13221798021) (lf 13221798021)) (node (lf 15369412773) (lf 8265123213309972791320) (lf 15369412773) (lf 15369412773)) (node (lf 1153027620231119024) (lf 1103486372377247766) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892579) (lf 1044943977549987910) (lf 1892579) (lf 1892579))) (node (node (lf 1695889) (lf 1026904286984699928) (lf 1695889) (lf 1695889)) (node (lf 3288703019) (lf 13423247412) (lf 3288703019) (lf 3288703019)) (node (lf 128106595147913) (lf 1103492972131467326) (lf 128106595147913) (lf 128106595147913)) (lf 15235375275)) (node (node (lf 14295670933) (lf 1026920779927552054) (lf 14295670933) (lf 14295670933)) (node (lf 6863008549520194945170) (lf 9150539925943575281722) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1712209) (lf 7231790286609372577804) (lf 1712209) (lf 1712209)) (lf 2007229)) (node (node (lf 990895282450497676) (lf 1026937269984591883) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9150449853405433594008) (lf 136353669906516) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1794139) (lf 891813891356016662) (lf 1794139) (lf 1794139)) (lf 3309861)))) (node (node (node (node (lf 286727) (lf 3424565) (lf 286727) (lf 286727)) (node (lf 35736342749209) (lf 15301640199) (lf 35736342749209) (lf 35736342749209)) (node (lf 1548475) (lf 1103463281693196296) (lf 1548475) (lf 1548475)) (node (lf 14832853197) (lf 107764488110112) (lf 14832853197) (lf 14832853197))) (node (node (lf 10268844169) (lf 3359079) (lf 10268844169) (lf 10268844169)) (node (lf 15503646887) (lf 837764097147093036) (lf 15503646887) (lf 15503646887)) (node (lf 11953940561512599404548) (lf 1103473179177041956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 57731273482279)) (node (node (lf 5436088337) (lf 1026915279751708683) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 7822284278442500816950) (lf 4228243499) (lf 4228243499)) (node (lf 13893198019) (lf 1103509466953613406) (lf 13893198019) (lf 13893198019)) (lf 974899)) (node (node (lf 13745439023113) (lf 102263037575179) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437260579116744491030) (lf 954868682575216704) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5704933443) (lf 7453223273088327909388) (lf 5704933443) (lf 5704933443)) (lf 3416479))) (node (node (node (lf 1597575) (lf 3309887) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 7527046284777389129752) (lf 11208532131) (lf 11208532131)) (node (lf 106115691405495) (lf 1103512759717183496) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025195727) (lf 7674701308757696561188) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 9887797105876965343236) (lf 3375481) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12416491657) (lf 918828890439909420) (lf 12416491657) (lf 12416491657)) (node (lf 125907840311429) (lf 1103490771497566246) (lf 125907840311429) (lf 125907840311429)) (lf 131407143526567)) (node (node (lf 10403094675) (lf 954862086109429812) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622125) (lf 954863185017077814) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301325) (lf 8559964864919107715080) (lf 121510062301325) (lf 121510062301325)) (lf 2007269)) (node (node (lf 828746454143238280) (lf 1116998270033264704) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642742935) (lf 1117009269243183188) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531270608053633044) (lf 7453340366678639755276) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162383))) (node (node (node (lf 2483200005) (lf 3260743) (lf 2483200005) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 1008916277895102488) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 175926223028256) (lf 1103478675661520916) (lf 175926223028256) (lf 175926223028256)) (node (lf 140752589668572) (lf 999900283755282474) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 253963) (lf 774702708119928856) (lf 253963) (lf 253963)) (node (lf 10994520702001000833034) (lf 7822239241346715402292) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 127007083520195) (lf 1103509463866605616) (lf 127007083520195) (lf 127007083520195)) (lf 128108608659657)) (node (node (lf 117108257235091) (lf 864791188308672523) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 8265006138411358617658) (lf 3691421747) (lf 3691421747)) (node (lf 7449731143) (lf 1044936277747367944) (lf 7449731143) (lf 7449731143)) (lf 206716307161192)) (node (node (lf 8043618172539877081226) (lf 1026932874287022156) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416639129) (lf 954875279644983372) (lf 12416639129) (lf 12416639129)) (node (lf 122059885166742) (lf 8191120062033862934548) (lf 122059885166742) (lf 122059885166742)) (lf 3326231))) (node (node (node (lf 188423) (lf 3227993) (lf 188423) (lf 188423)) (node (lf 125905692565637) (lf 8412724187497681911832) (lf 125905692565637) (lf 125905692565637)) (node (lf 5033730115) (lf 1103496267982045206) (lf 5033730115) (lf 5033730115)) (node (lf 1859747) (lf 1044949475108126800) (lf 1859747) (lf 1859747))) (node (node (lf 1302663) (lf 83571944439832) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 112162266251316) (lf 3288703013) (lf 3288703013)) (node (lf 128107132035209) (lf 1103490773510832196) (lf 128107132035209) (lf 128107132035209)) (lf 15168258218)) (node (node (lf 30238650343447) (lf 12214951990) (lf 30238650343447) (lf 30238650343447)) (node (lf 169328347856916) (lf 1008908579568877626) (lf 169328347856916) (lf 169328347856916)) (node (lf 1513262256791076880) (lf 8191020978444014092300) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 1720444884563640414)) (node (node (lf 2214846487) (lf 1117009265149542484) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814629402) (lf 125358956118106) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224209946) (lf 8560181045397803286550) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260711)))) (node (node (node (node (lf 286739) (lf 3359031) (lf 286739) (lf 286739)) (node (lf 53330676293649) (lf 1117018060974129252) (lf 53330676293649) (lf 53330676293649)) (node (lf 12685058221) (lf 1103472077786349576) (lf 12685058221) (lf 12685058221)) (node (lf 1843421) (lf 127555697704992) (lf 1843421) (lf 1843421))) (node (node (lf 7379382255801213173892) (lf 3342697) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416508069) (lf 105564659515436) (lf 12416508069) (lf 12416508069)) (node (lf 125907571876035) (lf 1103486373316771876) (lf 125907571876035) (lf 125907571876035)) (lf 61029808365607)) (node (node (lf 14026940557) (lf 11543085067) (lf 14026940557) (lf 14026940557)) (node (lf 7449600047) (lf 9150449851752004452406) (lf 7449600047) (lf 7449600047)) (node (lf 1679437) (lf 6272523563778688778248) (lf 1679437) (lf 1679437)) (lf 2023669)) (node (node (lf 1677910025) (lf 954868683179196480) (lf 1677910025) (lf 1677910025)) (node (lf 11437512784544503480342) (lf 125357211287616) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14698586323) (lf 828755799320117260) (lf 14698586323) (lf 14698586323)) (lf 3178761))) (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 8412490000317058220056) (lf 11476983971) (lf 11476983971)) (node (lf 106115691372703) (lf 1103473177566429196) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967070927) (lf 855785095410728998) (lf 14967070927) (lf 14967070927))) (node (node (lf 13758505101) (lf 3473785) (lf 13758505101) (lf 13758505101)) (node (lf 15637881009) (lf 954857687458938924) (lf 15637881009) (lf 15637881009)) (node (lf 8412634141899923931268) (lf 1103509463195516966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131407143297191)) (node (node (lf 12013723795) (lf 1008905281906409524) (lf 12013723795) (lf 12013723795)) (node (lf 1369121227842879504) (lf 123157516910646) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 990906280989769868) (lf 855758700152094728) (lf 990906280989769868) (lf 990906280989769868)) (lf 8121147495)) (node (node (lf 50031738740763) (lf 123158724870151) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925158) (lf 15034024032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364884) (lf 8191264172823892541452) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3293455))) (node (node (node (lf 10000343173) (lf 3195211) (lf 10000343173) (lf 10000343173)) (node (lf 15369281699) (lf 1117002668952191000) (lf 15369281699) (lf 15369281699)) (node (lf 141300197744825) (lf 1103490770289606676) (lf 141300197744825) (lf 141300197744825)) (node (lf 1859683) (lf 909828291610361904) (lf 1859683) (lf 1859683))) (node (node (lf 385055) (lf 864774695634010119) (lf 385055) (lf 385055)) (node (lf 11611234467) (lf 900822192135553076) (lf 11611234467) (lf 11611234467)) (node (lf 15503777987) (lf 134703463465030) (lf 15503777987) (lf 15503777987)) (lf 136904835899593)) (node (node (lf 10268876933) (lf 954863185621057590) (lf 10268876933) (lf 10268876933)) (node (lf 12550840499) (lf 954873084648259642) (lf 12550840499) (lf 12550840499)) (node (lf 14966989007) (lf 5682263784414951669772) (lf 14966989007) (lf 14966989007)) (lf 9445854497302812360888)) (node (node (lf 12684845197) (lf 13690830855) (lf 12684845197) (lf 12684845197)) (node (lf 106115288703129) (lf 126457528238156) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568218308758) (lf 936831191234117654) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3326235))) (node (node (node (lf 1237127) (lf 3391835) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 126454038577176) (lf 56628540137507) (lf 56628540137507)) (node (lf 13624713411) (lf 134701180551200) (lf 13624713411) (lf 13624713411)) (node (lf 7047258149) (lf 8191291221909447508030) (lf 7047258149) (lf 7047258149))) (node (node (lf 1695903) (lf 819749699241558060) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 123157382692916) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044945627757707400) (lf 1103512763743715396) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 630829)) (node (node (lf 10256632915856673923078) (lf 864793387331960843) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 101716973740181) (lf 12483280954) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 6051225687487578062860) (lf 123709085556937) (lf 123709085556937)) (lf 17249018049)) (node (node (lf 4228112411) (lf 1008926169741606923) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276715) (lf 125359358771296) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733373595) (lf 7453250302382673575962) (lf 121510733373595) (lf 121510733373595)) (lf 3195179)))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 1106053) (lf 1106053)) (node (lf 10625756967207516225552) (lf 15435874315) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356244535) (lf 134702523547656) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 1044943972181000224) (lf 1826911) (lf 1826911))) (node (node (lf 352267) (lf 3285391) (lf 352267) (lf 352267)) (node (lf 11879637129) (lf 954873083708735532) (lf 11879637129) (lf 11879637129)) (node (lf 117111747322053) (lf 1103496268921569316) (lf 117111747322053) (lf 117111747322053)) (lf 108203214755541699262988326)) (node (node (lf 936845489248239752) (lf 819754091852234763) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16040468655) (lf 13423263798) (lf 16040468655) (lf 16040468655)) (node (lf 5167996941) (lf 828743704423596040) (lf 5167996941) (lf 5167996941)) (lf 2023651)) (node (node (lf 2214797321) (lf 1008911876090232839) (lf 2214797321) (lf 2214797321)) (node (lf 105015777091751) (lf 136352327729216) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728707) (lf 8191120057635816423436) (lf 1728707) (lf 1728707)) (lf 3293449))) (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 9150395792063801491480) (lf 15235113123) (lf 15235113123)) (node (lf 864796144299327662) (lf 1103486371706159116) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510338129) (lf 936849888703545382) (lf 6510338129) (lf 6510338129))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044936280432230564) (lf 1008900882987483180) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1630279) (lf 1103496269324222506) (lf 1630279) (lf 1630279)) (lf 8781695141208057757862)) (node (node (lf 7748434236364146507923) (lf 12080021515) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 1026920779055136822) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465227) (lf 6493992579054663139336) (lf 5436465227) (lf 5436465227)) (lf 7986798647)) (node (node (lf 10671579283) (lf 1638535) (lf 10671579283) (lf 10671579283)) (node (lf 9076653868811560468630) (lf 15302459492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967005383) (lf 8559964871516177481748) (lf 14967005383) (lf 14967005383)) (lf 3227925))) (node (node (node (lf 11074117765) (lf 3211601) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 112160387203096) (lf 12148121765) (lf 12148121765)) (node (lf 869299194305118384) (lf 134700240994326) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504023779) (lf 909834889216999492) (lf 15504023779) (lf 15504023779))) (node (node (lf 1187979) (lf 954846692946640920) (lf 1187979) (lf 1187979)) (node (lf 6862972516324592599178) (lf 864790092957876276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128106595147973) (lf 134705745166440) (lf 128106595147973) (lf 128106595147973)) (lf 1117020816129425608)) (node (node (lf 117108257235077) (lf 1008906378532012043) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388643) (lf 109963646058554) (lf 12282388643) (lf 12282388643)) (node (lf 16040714443) (lf 6272559594774731063308) (lf 16040714443) (lf 16040714443)) (lf 2105589)) (node (node (lf 103364428988556) (lf 1117004867103031372) (lf 103364428988556) (lf 103364428988556)) (node (lf 12953526425) (lf 8412724220483030745172) (lf 12953526425) (lf 12953526425)) (node (lf 8120967193) (lf 828753600967917590) (lf 8120967193) (lf 8120967193)) (lf 3277089))) (node (node (node (lf 9739988966106397196292) (lf 3162463) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 98967589650476) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14161600707) (lf 134702925594656) (lf 14161600707) (lf 14161600707)) (lf 125909316706469)) (node (node (lf 1140957193) (lf 918828887084204043) (lf 1140957193) (lf 1140957193)) (node (lf 846771849111306380) (lf 12080627764) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12175202411205714526218) (lf 1103509465343000646) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1648378493358686254)) (node (node (lf 10671562903) (lf 954865384912748602) (lf 10671562903) (lf 10671562903)) (node (lf 9002857885867424759972) (lf 13423345728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229322191048) (lf 7453178237092054122508) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3187075)) (node (node (lf 6375858207) (lf 14630871130) (lf 6375858207) (lf 6375858207)) (node (lf 855787295844221098) (lf 126459138850916) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120410684874907) (lf 855774093314916384) (lf 120410684874907) (lf 120410684874907)) (lf 3178801))))) (node (node (node (node (node (lf 286725) (lf 3326257) (lf 286725) (lf 286725)) (node (lf 14966579351) (lf 15033171979) (lf 14966579351) (lf 14966579351)) (node (lf 12953559227) (lf 15436071014) (lf 12953559227) (lf 12953559227)) (node (lf 999919527894007962) (lf 101166478606368) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 9731907717) (lf 3514795) (lf 9731907717) (lf 9731907717)) (node (lf 15503515811) (lf 819749698637578284) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 134705073340448) (lf 1613893) (lf 1613893)) (lf 1099004218327990436)) (node (node (lf 3288473609) (lf 981879282806915083) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 102266795671606) (lf 4228259887) (lf 4228259887)) (node (lf 120410282221763) (lf 1103503968455868496) (lf 120410282221763) (lf 120410282221763)) (lf 131407076245678)) (node (node (lf 6715326495144419672198) (lf 12482723851) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 112163071557696) (lf 1499191) (lf 1499191)) (node (lf 1008921229187940496) (lf 909804095509102604) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3293443))) (node (node (node (lf 1138823) (lf 3522875) (lf 1138823) (lf 1138823)) (node (lf 2885984291) (lf 1106046) (lf 2885984291) (lf 2885984291)) (node (lf 69823216672799) (lf 1103496267042521096) (lf 69823216672799) (lf 69823216672799)) (node (lf 12913288357932668928030) (lf 855785095276511268) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 1663115) (lf 3391859) (lf 1663115) (lf 1663115)) (node (lf 12416589989) (lf 109962706534444) (lf 12416589989) (lf 12416589989)) (node (lf 125907571875973) (lf 134702523793446) (lf 125907571875973) (lf 125907571875973)) (lf 135805324288199)) (node (node (lf 1812127763) (lf 918833289090400308) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 8412670160794827784246) (lf 16040452263) (lf 16040452263)) (node (lf 112713566560397) (lf 828744803935240200) (lf 112713566560397) (lf 112713566560397)) (lf 1728691)) (node (node (lf 828746454143238280) (lf 12885426187) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642841255) (lf 1008922878186094676) (lf 105015642841255) (lf 105015642841255)) (node (lf 5704933445) (lf 909828289194442764) (lf 5704933445) (lf 5704933445)) (lf 3260685))) (node (node (node (lf 1409392645) (lf 3162439) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 8412580072309605793816) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 134700106776596) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 855785095679164458) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 253969) (lf 3506559) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 1116987274044571692) (lf 1400875) (lf 1400875)) (node (lf 12027736546106338197510) (lf 1103490772168654896) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 197919140266084)) (node (node (lf 10182981044251920580612) (lf 98964502642699) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953460881) (lf 1116992771602710582) (lf 12953460881) (lf 12953460881)) (node (lf 6375989323) (lf 891813890416492552) (lf 6375989323) (lf 6375989323)) (lf 16577781943)) (node (node (lf 14698373275) (lf 13422805003) (lf 14698373275) (lf 14698373275)) (node (lf 12953526455) (lf 1638526) (lf 12953526455) (lf 12953526455)) (node (lf 16577716375) (lf 828753600833699860) (lf 16577716375) (lf 16577716375)) (lf 3227927))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369281669) (lf 8412697165899917639704) (lf 15369281669) (lf 15369281669)) (node (lf 1153027620096901296) (lf 1103489670912180246) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15504007363) (lf 1071965575314260038) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302667) (lf 10201653272) (lf 1302667) (lf 1302667)) (node (lf 24741897609229) (lf 1117002670831239220) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 1103496270666399806) (lf 128107132035269) (lf 128107132035269)) (lf 15973761226)) (node (node (lf 117110136283269) (lf 12214255623) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 954865384040333370) (lf 1482805) (lf 1482805)) (node (lf 12396644407632502292496) (lf 7305577262904345001996) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1810621)) (node (node (lf 120958896734348) (lf 14228185172) (lf 120958896734348) (lf 120958896734348)) (node (lf 1531963) (lf 14228111444) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 909828289865531414) (lf 52232909840411) (lf 52232909840411)) (lf 3162407)))) (node (node (node (node (lf 155659) (lf 3473717) (lf 155659) (lf 155659)) (node (lf 53330676293663) (lf 15301927012) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953559221) (lf 1103464381204840456) (lf 12953559221) (lf 12953559221)) (node (lf 1810651) (lf 108863999754272) (lf 1810651) (lf 1810651))) (node (node (lf 110511187435657) (lf 3457383) (lf 110511187435657) (lf 110511187435657)) (node (lf 127005875298467) (lf 7527136367765052981292) (lf 127005875298467) (lf 127005875298467)) (node (lf 11953940565910645915652) (lf 1103475378200330276) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 61029942616135)) (node (node (lf 5436219409) (lf 1026915282369413164) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 8265006136212335362102) (lf 7449468971) (lf 7449468971)) (node (lf 14698537163) (lf 1103512766159634536) (lf 14698537163) (lf 14698537163)) (lf 811059)) (node (node (lf 1677910037) (lf 102263910547514) (lf 1677910037) (lf 1677910037)) (node (lf 11437512784544503578662) (lf 119859653066816) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5704933395) (lf 8781388846397831544844) (lf 5704933395) (lf 5704933395)) (lf 3449251))) (node (node (node (lf 1204363) (lf 3326271) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 7822194189957278826520) (lf 11476967587) (lf 11476967587)) (node (lf 106115691405487) (lf 1103463281961631756) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195679) (lf 828755801064947750) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637880997) (lf 8265096202707324796972) (lf 15637880997) (lf 15637880997)) (node (lf 125908377182341) (lf 1103492970520854566) (lf 125908377182341) (lf 125908377182341)) (lf 127008828350631)) (node (node (lf 12013707411) (lf 954862082686615563) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 8265123229802647207990) (lf 35737416605713) (lf 35737416605713)) (node (lf 121509793800333) (lf 693629111553441800) (lf 121509793800333) (lf 121509793800333)) (lf 2007253)) (node (node (lf 101165338640520) (lf 105561572507659) (lf 101165338640520) (lf 101165338640520)) (node (lf 135802505322663) (lf 116561655349332) (lf 135802505322663) (lf 135802505322663)) (node (lf 117112149942421) (lf 7674701295563557027852) (lf 117112149942421) (lf 117112149942421)) (lf 3211535))) (node (node (node (lf 4630683653) (lf 3293511) (lf 4630683653) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 1026930676404617240) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115691421881) (lf 134702523645972) (lf 106115691421881) (lf 106115691421881)) (node (lf 1153045214564942032) (lf 7453340383171314171946) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 385035) (lf 810731504870522904) (lf 385035) (lf 385035)) (node (lf 10994520702000933650442) (lf 100067638165556) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893181639) (lf 1103512762401538096) (lf 13893181639) (lf 13893181639)) (lf 15638257893)) (node (node (lf 12147925139) (lf 918834388602028086) (lf 12147925139) (lf 12147925139)) (node (lf 3959857203) (lf 8412580091001303466042) (lf 3959857203) (lf 3959857203)) (node (lf 7449862223) (lf 1071957875511640072) (lf 7449862223) (lf 7449862223)) (lf 141303956300009)) (node (node (lf 10403094669) (lf 1026932871938015243) (lf 10403094669) (lf 10403094669)) (node (lf 16711622839) (lf 119860458373196) (lf 16711622839) (lf 16711622839)) (node (lf 135254830104726) (lf 7674755343157132083220) (lf 135254830104726) (lf 135254830104726)) (lf 3162395))) (node (node (node (lf 319495) (lf 3277145) (lf 319495) (lf 319495)) (node (lf 125906229436549) (lf 123155503644696) (lf 125906229436549) (lf 125906229436549)) (node (lf 5033746499) (lf 1103509462121775126) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 1071971072872398928) (lf 1876069) (lf 1876069))) (node (node (lf 1433735) (lf 83571339624459) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 116560312827956) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249747652) (lf 1103492972534120516) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 130857051963562)) (node (node (lf 84022336846697872777953286) (lf 1116992772206690358) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387137825643986964) (lf 125356808634426) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 114912858317001) (lf 8559955859918876213260) (lf 114912858317001) (lf 114912858317001)) (lf 1720444884563640382)) (node (node (lf 4228128799) (lf 116557293273172) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814563866) (lf 126458467762266) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558295504352788506) (lf 8781541974282720559126) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309863)))) (node (node (node (node (lf 548883) (lf 3408183) (lf 548883) (lf 548883)) (node (lf 10625612834976808763408) (lf 1117018061242564708) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1548469) (lf 1103473177297993736) (lf 1548469) (lf 1548469)) (node (lf 14832804045) (lf 130854232637472) (lf 14832804045) (lf 14832804045))) (node (node (lf 1138699) (lf 3162479) (lf 1138699) (lf 1138699)) (node (lf 11208532105) (lf 9150449846254446313516) (lf 11208532105) (lf 11208532105)) (node (lf 117111747289283) (lf 1103489671851704356) (lf 117111747289283) (lf 117111747289283)) (lf 61029808136231)) (node (node (lf 11879456905) (lf 11543863340) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 954873084379824182) (lf 11879702699) (lf 11879702699)) (node (lf 44535388921925) (lf 6493884492663606050824) (lf 44535388921925) (lf 44535388921925)) (lf 2007267)) (node (node (lf 18143619751945) (lf 954868679756480523) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015777091763) (lf 9150611986836148224064) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295916739) (lf 7010528436916257636364) (lf 14295916739) (lf 14295916739)) (lf 3211529))) (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 94568200896536) (lf 12013854883) (lf 12013854883)) (node (lf 105015911309487) (lf 1103475376589717516) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967070879) (lf 882806693175001126) (lf 14967070879) (lf 14967070879))) (node (node (lf 112711552868493) (lf 3539321) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637815433) (lf 119858310889516) (lf 15637815433) (lf 15637815433)) (node (lf 8412670170696942895236) (lf 1103512761730449446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 135805189808295)) (node (node (lf 14161207443) (lf 1026919680147488820) (lf 14161207443) (lf 14161207443)) (node (lf 1369129474381430800) (lf 1008906380545622070) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 990904631520952460) (lf 936823494652723208) (lf 990904631520952460) (lf 990904631520952460)) (lf 8121147447)) (node (node (lf 10404224882845061103626) (lf 123158725189728) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9076653869361651925142) (lf 1117015866312949856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098995421161226388) (lf 8560199054298754662412) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326223))) (node (node (node (lf 11074084997) (lf 3244363) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499043) (lf 109961364357144) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197744817) (lf 1103503964429336596) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913040483) (lf 882809992917844030) (lf 6913040483) (lf 6913040483))) (node (node (lf 647199) (lf 864774700399067160) (lf 647199) (lf 647199)) (node (lf 12550774955) (lf 102266661453876) (lf 12550774955) (lf 12550774955)) (node (lf 15503843527) (lf 134703731900490) (lf 15503843527) (lf 15503843527)) (lf 16712016101)) (node (node (lf 12147957909) (lf 954863182198259723) (lf 12147957909) (lf 12147957909)) (node (lf 12148170915) (lf 1008916280176803898) (lf 12148170915) (lf 12148170915)) (node (lf 16040730831) (lf 666609712812425228) (lf 16040730831) (lf 16040730831)) (lf 1153058410315284664)) (node (node (lf 14832328845) (lf 13691314252) (lf 14832328845) (lf 14832328845)) (node (lf 136902151184565) (lf 136353133035596) (lf 136902151184565) (lf 136902151184565)) (node (lf 8120967253) (lf 999881586956828694) (lf 8120967253) (lf 8120967253)) (lf 3178785))) (node (node (node (lf 1368199) (lf 3440987) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 136349643374616) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161584323) (lf 134701314785312) (lf 14161584323) (lf 14161584323)) (lf 57731139018789)) (node (node (lf 1695919) (lf 819749693805658123) (lf 1695919) (lf 1695919)) (node (lf 846773498580123812) (lf 125356405981236) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1044949476249747592) (lf 1103492972668338246) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1957999)) (node (node (lf 10256632915856606773254) (lf 864793392365174842) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 99517816152213) (lf 1116994970625966138) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912724066449) (lf 6272586616372495335436) (lf 114912724066449) (lf 114912724066449)) (lf 17248821441)) (node (node (lf 6375596059) (lf 1026940568519524363) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276699) (lf 126458870415456) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 891813891624452122) (lf 122610245066955) (lf 122610245066955)) (lf 3244331)))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1138821) (lf 1138821)) (node (lf 87046201075363972919787536) (lf 16643981319) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 69823350956091) (lf 1103486371437723656) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 1071984262045827104) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 614411) (lf 3309935) (lf 614411) (lf 614411)) (node (lf 15637815463) (lf 1008916279237279788) (lf 15637815463) (lf 15637815463)) (node (lf 125907840344261) (lf 1103503965503078436) (lf 125907840344261) (lf 125907840344261)) (lf 131407277777123)) (node (node (lf 1204243) (lf 837768490630152203) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 1117002670965456950) (lf 11745452199) (lf 11745452199)) (node (lf 44535388872717) (lf 8559955857719852957704) (lf 44535388872717) (lf 44535388872717)) (lf 2023635)) (node (node (lf 84122774184073) (lf 1008911876090232843) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091735) (lf 12885934144) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728659) (lf 8560054939110678544396) (lf 1728659) (lf 1728659)) (lf 3326217))) (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 8412535036313332006936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 864796144299327646) (lf 1103490769752735756) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510338081) (lf 999900283486847014) (lf 6510338081) (lf 6510338081))) (node (node (lf 13758734477) (lf 3359103) (lf 13758734477) (lf 13758734477)) (node (lf 1044931881714614408) (lf 125355869110316) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1468216364241534982) (lf 1103509463463952426) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 9076843046387410583718)) (node (node (lf 1220629) (lf 12080734260) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 126456051843126) (lf 12953460911) (lf 12953460911)) (node (lf 5436465223) (lf 828752500516749320) (lf 5436465223) (lf 5436465223)) (lf 16712130791)) (node (node (lf 12550660251) (lf 1638411) (lf 12550660251) (lf 12550660251)) (node (lf 106115288719541) (lf 1117018065336205412) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967005335) (lf 7453178241490100633620) (lf 14967005335) (lf 14967005335)) (lf 3277077))) (node (node (node (lf 13221601413) (lf 3244369) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 8043735262827291246616) (lf 11611185285) (lf 11611185285)) (node (lf 9445602264933595545776) (lf 1103473178237517846) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876195) (lf 936856486981271620) (lf 1876195) (lf 1876195))) (node (node (lf 1187975) (lf 981868287690473479) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 954873084245606452) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 134706147819630) (lf 110514274869385) (lf 110514274869385)) (lf 16040878283)) (node (node (lf 117110136316053) (lf 1008906381418037302) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 8043699252721969889338) (lf 12282388627) (lf 12282388627)) (node (lf 14966972615) (lf 6493920523659648335884) (lf 14966972615) (lf 14966972615)) (lf 2105565)) (node (node (lf 120956615032972) (lf 112158642372619) (lf 120956615032972) (lf 120956615032972)) (node (lf 16711688377) (lf 123159530176596) (lf 16711688377) (lf 16711688377)) (node (lf 189122443116568) (lf 7305658333195195957270) (lf 189122443116568) (lf 189122443116568)) (lf 3326241))) (node (node (node (lf 9739988966106397196292) (lf 3211615) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912193109417990) (lf 6863008545114027376684) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15235342531) (lf 134703328296992) (lf 15235342531) (lf 15235342531)) (lf 128108474179749)) (node (node (lf 2214731789) (lf 918828891312324652) (lf 2214731789) (lf 2214731789)) (node (lf 846773498580074636) (lf 900822192269770806) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12175256455500754599946) (lf 1103512763877933126) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1648386740299874350)) (node (node (lf 12282175639) (lf 981886979388424203) (lf 12282175639) (lf 12282175639)) (node (lf 9002857885867424759956) (lf 1117002671636545600) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8265082710607389065360) (lf 8191048000041778364428) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3195139)) (node (node (lf 10671579287) (lf 1117012563684425818) (lf 10671579287) (lf 10671579287)) (node (lf 855787295844221082) (lf 136354743648356) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253867210) (lf 101166210138144) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p36385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1efa7fdc449042d3fe604e8f569fef0a6c1db4ff5908e1e527f9c5150b013fc67cf821e9fdf11bc27f4f519ea2036a7f6c30b1e493fae0ce82189fd3046c7f24fe79092215645d88549fcb029418b80f89fc701ac06d87ad11721e540408007117918a63b586289fc303e4425c0a103c51f0e79e87c28f63036c3d687b1117222ac3ca884b00fe002425f4fd981b61eb43d888b911561e544258fd9097d3f7e1d684449fbb01dc18c80f89fb706cc0f14085810a3e067c0821e9fb300240404fd787123cca7eac3891ead3f4e05f85389fa318ec3134783820e15143c14fcf8a7a01ac7b144c180d613027e6c85b0ad11ede3db80da9f971dac2154fc981b61eb445c879501013f1e035819102e13f163208e9c9f873dfc42f478380d61e0a793c7ad01b522f6793827a914f22f445387129f7301ac7dc4fc19efe20027dfc1911f7b04147ddc06b01093ee6021807c9f6f064408283051e653ed60358f4a9f6701ac022807e9f63112419b4f618c8215b2799c06b1ec2220c3f78279002a001c7994f6180d61e743e58f609ea33d4413f482b913a20aa79cc0db1e72087a7d7c7c70fa51fe644187f8908322ac4204fad845e0bea7d5c12b1ef1214641888508f5f1ebc06d4e9d81b615b474e87ac9f533e0410b4fa780d603f4055807f1f4b3dfc3d242c9813a0b227d1c41f08953e864618821917a20827cfc7c70fb53e7643288310f551ea63fc88830f513e6e45888368f131e24432478791061e1a7ccc7330e993e5e4618875917a21d2458c8b311611ed63da80da90cf22f44334f9583160db2760c34f06d91fce3f98ec10661207e22587938f26207a7c9c34f06d53e4610084449f1f0d4421283ec917f230445f8f0a8f771eec45d87969f1b0d3c1f6881f118222b43a64f8b8aae03e27c4c5630c713de603a8205073e061a79fc34f1ef11fd616580db1e7e1fd27c3c8b90fe53e1622383369f0722ac3f54f818fb63dfe45587989efb064410b4f5780da036c7ab81769ef7043c06d4f7986d63ba41f64f779182207a7bac0f508893dce1b58f719e0e1d327aec7f51eba0cd2405cf090e991e363c6824110160daa3d1c8bb0f453c8679083349ecb027403782291eca0b2c7b7c7e91eab22ec3fa4f519eaa1faa3f3c06f1ec91e2e08082eb06691e2606d878b0f6d1df63f387ef0efa1e243ca884f1ea13db63d880da8f07036c3d687b10efa1e0c3ca884b1ea33d440404f6b81b613043d88f699156212a7b3c7ef1106213a7b2c22904f53d8e23784c69ec301f4002816e9ebf02ac19887a31ebb22ec3ff4f5b814e154407c4f599eae036a7a9cf5301b51f1e45587c69eaf1f1c7aac8ab0f613d4e3d986a702dd20163c488049ea300242604f4f91721f0a79bc06d1e6d3d360368043020a06447a5c07d1e3f036c78f87949e93211c3eb4f2f9e5e1f9a7a3c1f302dd3d1619283b89e8722e43f347d191761f42423c8b9108d3d060dc80db0fa23cfe45d87ae9e7b1df479dc7d704313ce678f87d69e6f049c79ac0db0f621e0c3e381708f931f2444e87ec9e6705bc03e8f318f863cbe45c87949e5b1f64795c8bb0f753ca63c487ee9e4f1fbc06d87890f69073605181cc9e4b08a413c41cd82660732791c3311e43036c3fe8f1f91721eb278ec0e11e37038c2224f1984ca3b2a740c0a3039910fe3998e80887b10fc079843c9e2f03d4220481d8e5e127430b85b28f231e4440e4ee99dd2207a78ac72f0ead08e611b82390e513c4e2098ed29e2305ac0d74f0f82fe0ee2786c0b50a713c2e39987709db73b6c40f4f0986da3c1e4578f05917a202a780c7311e011e3e458878f106e112a781c32b08953c061a9837e9dff04fc1b64efd8e861cac3ba83cb0ead3bee388836c9df33ac401d47938f2620ca778c72b0b263bc277bc58b0bd53bd639d87709de7084c2264ef182ca16d2777c833102b230440a4eed8e5e164c30c81590b692036406844d0f1e20da775c8bf1dd323044044ee7869a0db2772c09309ed3b8e397835502be0dfa454c8a90e253b8609d8edf82721ca276ec879110e2092439c8c110e53b6e46088ac9db31e3c40c83909daf1c4c43b88b311513b56459880c9da7186c05a81e29da3104c3b4458786420b722bec57d01ca161a340c72d0d013b3e39d8421071d3b3601080370965174e23d85d29d971cc41e9840f06f93b265e98ec797ae1b145ea475b8ee61d6a762c3351d871f9c760c8b90ff93afe20584029d7b038407286389d7710443b44eb980f21d1426c4eb7909a1a9e44e87c88d43136435086a70e513ad6204835506f93ace07580f100753ac611882330e513abe3a087529d5b158c07c4eab8c2614d2754c71d0e46173a753c7750eb53a9639f875890fb22e443e4ea38c2614e2750c5550b093a7e2b388471d3b22e442d4e9b863a1c1a2e9c0a70ab2144a2e6c5d30e3e1732323c6470c8a1da2749c0a708ea3a4a74cc55300f2136c23984d89d2f01cc2a984e309b13a56039811909d20252749c5230aa2144a748c59d0b3e1c9c38c837d04b709bc12d803a9d1f186c746c4190ed13a2e30d87689d1308d416e4889917a2222743c7270e3e0f3414683b89d0b1ad473b4e83826204ec0f045738ae615ec07c4e818e9a1dbc4568e7f918222fa73ec5970b3200ea73dc70d06d539e61a8841d07d539de11a831f0521) (ReplayFast.packedGroup 6 0x20286ec6650dcd436e30a81e6a1b33fd403f50d79b721a5c6d950d58c6a166c2ff50d381ca199481046518d1e1bf2325c6510ebe192a83bc0ab20ee0862868c1a1030d433e22481ef00f943360fc838902dd432e2cd86090c5617fa864c1b1030d3d7617082271eb9431e3ca8080a18b010c04050118cda4042861c6ab0d621ca2860c6190ed142fe23f847d0e5142f642884bea177105c1be50b98c2614c285bcf2f04f542d62a984d8a16705a430c81e2a163164c2d950af844a3ee4856cf2f04f142ae38e8754a1530d4c1be50a789ba1362852c541110d428e03a820501f1116622c8768a14301fc84fcfa501594276432856ca137081c0c35099863a0d2284bceef08954256229843aa127197c340508d8882110c206908ca12303f401f807ea11f0c3c7b641f58c2e1da20dbc3e9061a1f3c7c381b7002a0b3a0dbc3e903ea06da846c35b0805422e20c82fca11310c407c508786360824800508584123ab2841c70721031994376507f8b26207283ec6430acd3ea610280751f5141ee34584d8a0f3086405690778f461f6283ac27b0032131a839c563204141c61d883a90e5141be18286910df93ab61948eaca0db197c376506b8f7a1e92834c6650d7d419e3e4827ea0cb1f1c0b847a98216011c3d45063869e0faa830c51f0159417e30b85b48f530b8c3d4505d86d63c1441a844aa0b7190c10c505982e21a9c00d50578aa615fa82ac0e301c21102829c4550ed1414601c84b4a09f190c7dd904d8f36412e3ee8218828b3cfc0a24f9f8c7e08647cf8170a0930c143488ec504f540fe086903e9f9b221c7e65047806a09c2822c14f04a600ea821c5ab028d41061ee8442a07f190c79dc8871e7540f61048f66a07705c47d781b8a073220c37f50378dda197c33682709e9b041c1718f4ca06b08a47a18f8704f20b3c1c383e7087540ce2f281b8a0633ac4138502f81023cbc7f6502d9efe0202815c561205311cc26c50278cfe0b0a812c7310e560f92811c713101140861948706a03f081480ec12b030d406e19490198ac203e280bc04701553d761818f5d059540561948440a02711cc26e84b6a00b3d3c7a34fef87ce111c21d4fc7822a14ac0604fb788e612da3d4c0ab0f520b2a7d8c09d05c2089c3f94fa788f211dc3944f8d80fe3cc47a34f678652110a7b2c81510113abe080804905d63aba7b1c101060a012411282eb04f21fa43d180aa9ec306447a343bb8e920ed21d9c3b30e420eea7afcf67098d3d3601f80aa9e4f07dc79b408580d602123f9c3030fe53abe04c8f5e917b01bc45e48c18e6e3e32350c0790d411e0e04f87828efb01c43be48bb83da3d32215c06f085522e62a08f6091670c1c7d848ab813e3fba314c54f0c5122a62a38f62914b02647d348a380f24012450c1ed1f8d227e0f68fb6898314fc260489d86163d92040c06b0101020e035808280ff01ac03f41b7813606da13cc06f04f102be04c80ae8597027416541b9813606e20ddc09b0375130e03884c28157026405544fd813e13f225fc071097d131e03884c6898b01c4262427d80de09f2140c06f050109fe037827e82ef01b40bb417180da05c20b9c06d02e505d6036817482df01b40b740ad813202b2058c09901610b3e04e82ce89ff027c27f42cd813a0b3244bc72b1d5d225645988a8903322cc40c478191561e02448c8ab112121b6455886c8fc722ac3f147bd91561ef2443c8b91e4d1dee45c877a90a722e444b483b9172214a41cc83b1071209e41d8826902720ec4094879910e21e2434c88710d1223e451888e9117228c445471391821c4a446c8c1111920c641888a0912720c444a488590622212438c83110e121964188864908b20c442248839106227a440c88311251f9644187e490df2274440483f913a21ba3eec89d0fb91dfe45d877e8fc322ec41f478591761f82389c8a50e25006e3c2801a8f031e0400d477f8efe006a3bdc77b003501f6082806b00f910a61f481f5061a10a27f6c06f1fd93d1e093806d1e8d401e0f590069de318647784f158e823c52771c4091dc5161e05285868eb71cac3ad4ea58e563a92753c72b1d4d144e05385128183028406046838e5a1a0a1c0c73107010e0e39883829d0b01dc742429180ee0a4216ec0a505b93a260528e888ea71cac3a945b58e5e16d226cc07909b1061e03a8186812b01cc04a46898e5a1a22342c72d0d091a1e39686868b771cbc2dd45b78e5e16da2d9c72f0b6516e639785b886ff1cc41bf43858e620e121bec73106f91d5639587548eb31cac3ac47578e561d5a7d5c1a11f553ad63988eb49cef01dc73b4fa986523e2a3f9c7f3059501f67d4807ca00f026c80340858c860212808c66b00753dee29585809e7b1de43b447998f3222ac400833683bf0b9479241dd83be1d9c0ee4f25860e042c2248330905b18e4414c59b0c091fae441882c88cb1d7c3b3845e88570c440fa83e91e4a10ac3f588ab10511176232876108b9216641888588f9f22e43e747ef81320404175804901551e1e00d87870fdd1eb6085809f1ef6190c79e87aca01f00dc25c500d8146080c800500b807212e2804c4d10ba13a5602c8e948f673d9c13dc06f04f5036e3d980da9ef714f47bd5007824606da7a8c06f07123d42802c11b2007154c07c500182363ffe2aa80f89ffb0cfc07c47bf913a)) (q (ReplayFast.packedGroup 6 0x477e3a487289d771ddc75d51dd8b2e12d23abc743079e1d5a8edc7490b9d193e30a864ea3b30f0c8ba51d783c6078402d80c0a3ab142c29b49818cba26028a1c6830d0201948a151d38cbe0b4437450e78e92172a85bc75f0a0a14d2859c35902a60e0a2f4c61f0bd1420620c80bf05f5129e24a84a70075403e010900ea01310842264ed9814e02948404e478e7e1d563ba8754944b28944664da38142029413582fc944b0284052834104ba0be250bc25d0709284e85b808093ff028475549ed814e029438e86ec93031b3434048cd919a260451249dd881e0df24c0c981239127462ba865292bf024c0d7490f814e029483680a10066007c48749438c3614d2485c6f5128523364af88cc920b1bdc3b748ff814e029483648cd919a24144d685d71215233647f88cd135a177448548ff91fe0284051841302b2079247fc6171117222c47f490f8a6e14d42ba84b69117029c05286f120da243a407c88b101d26b6209895893431d1480449998c22449a4c7c425087d262e4578f051f25250e05380a50de6250a4bbc0a70146182c4bb498188260f741e9897d814200bc00f80a3216607724bbc5950c0925c605080a505f91a7e34f872892631054498496587c6473a4afc0a7014a41b43798a1292a700fc4a5c54521cd24861c889210e99250e83689d0926b0d0417d493184ba0bf2495ced9118924863c888b691e7187c2f54829814e028c4144811924200bc073818702d602840518943102224ac4a588f29257204401780e7030e3bb4490816b01d603a401380a701420294051841b0876104c789895903ba04fc0ab892b12a61bc48368964925724ac49885d7126924ae39b835106da3d941c848f391e6246e209846091e7028405188f302ae0772479c0a71dda028405288f308320bec17e89590656090448d895f1b46396466887690896186c41a8f050a3a3e4c495495f9332175c4d049598142028c30a81e291e725b44d4873706a2028405280a3083a391c6d18391102e20640ee8f05106e04fc225836d05c623ca48dc91b0bae266420e89589237268420e895e902300bc07381871286248407488110ec2106420984170876246a4a1c0a1014606840ee491b814e028400f80a5239e25c44d6891b083a391c6d182e7206e389a408c921005e039c0c38eed0142028c0ee81e3027e055c0d0875f0c36183c8e789dd13fe27b4408894290d31bdc37548118b16029c0528ec1102221a42d6848920da285a490c02f01ce061c05080a323a20684490898b239e252e3af876103c5248601780e7030e3bb44be80a1014624840f186150bae2602490c02f01ce061c8e881571242252c39b834d027e05ac209836d12ee202440a898f0721474605080a303b9473e3a08756a39b1b0c27a51cb8ece119a8e4c7410eea1d5a4c7c421131d471e798816ea38b017c06051c38eba470611d823d0e5146fe04e83030f6946f620c91469fcf151423784c71fce13fa8ddc11b0b0546e603782250ef5429e23990a6a36f15242378697098d46d634b84c4a367027c2a38886a3630c440fe8f6ca35f089412551ad80b646a28d5c63d0c4d46a608982f10181469e2a98580a34b0c5c17791a3845e0b728d0c0570129467e3798c00a33b1b145de48bf917e22b26f6c0751bd944462cd9110a337462407c80a30805466628c85171ac9465e86c84be9bdf06546a94ded80f217326efcded1bde1a446ef43958a7e438c262438d871a1c341ca5195807e1464056519390621fea8c8c06102d1463e35a8290a31b1dcc3b4518b8f4602b2821c04f20854626052832101f1461e2d585de8f7716ac3dd807ea30b0fdc21e51838242049c6aa51818636110a3ddc7bb028d45fe09c8e809e6b01b479a517d80ca00ea8bdc6670e8e1ca205bc345082202dc17d51798606089c17082caa2ef153434784c6a29315648a44f5983da3d640ba517586a6105c1bf517384020fe4190843aa2e30fe42c3516f822603028b6ced5106d45ae216835b07f945a630d80bf03cd459e18d8444a2c7458c23351658ac63a6a8b1d0870ca545860ab837ea2bf09741be515d82be0f541bf515b8eea1da28acc6110b65455e2cd8600a2ab197c24f8680a2a716cc3918680a2a30c84221514f8b2a16ca8a6c1150b05452e3ba83e10ead452623d84d8897702fc17f44b18962009425d5147822a03028a2c05f0a4e450e23a84b2a2831c94343513f8c1616542da513d8a16432a89dc355080544e62ca85b8a26f107c1f7513584d60e0a899c3d5070944c63a485d4a25f1d241db512d8b2616da895c40f04ca0e12894c34d08420e42893c5930b6944962548686a247208c76a8ec0a2431d240bf83b6a23f0b5c75f511d8cbe1b9a88dc4170eee118288cc41b07fd445e306850b0bfd44563079110a2271d240bf85cea223071c300510f89461a02886c6630075442e30c85b28bdb187c2f65109812613e2883c71107e144161908440a207198c330803aa2031cb43b450ff9f36113287ec165070543ee0ac85b4a1f30b5c37450f78cbe1a0a87ac2d707f943ce1a783f0a1e30d0422f50ef8b1617ba7c8c32107f23e42876c06f109e3da47948f6d002209ea7f0c09f0a92221a789c61b1e26104c7f050eb8c1a1812874c7a31091439e23790e5898e438e7fa8080915301b44548eb702ed438602290df820e) (q (ReplayFast.packedGroup 6 0x16b29b1c7450d714d8636188bea6bf11d4988535d8aa2161298ec41126394d6e0538e7d0b6616d423a815100754d6607a8442a6af0f1c1d9535586424d4e1008440a6a306cc879534f806e00940b4534d806a3a021b7c34d06dd4d2e38885ee8aef15dc07c5349883202fc985518d8e5646329a3c59d00754d160bf85cca6871c441b553418e7610843b74ee99dd2418a76dc41f1f323b6c831533f9dba43ba99ecec11e0e3e62241c48308ea1a02989d31311894cee2cf803aa673175c5da53378e461c742e553359dd61dba4c0c49f13014cce1c8933182d61732985c34126154cbe3a085caa65b1cfc35c43e187c21182995c6c1115d4ca62c585e8a64f00ec1b193258b3e1ca2991c61f117d3f360878fcca6430d1417f515b8e56456a98fd0f31dd23e4a98ec34105fd4c6e3678682a633128429c5317895a4c561368686a62722c47cc531184c21a1a5dfc5d7177d4c3e1308682a61b0d0422e530b84c20bfa984c09303514c1e36c8688a60b0d0c17f4c878c7a190c64353038bae2b9a907c109241d479630a91e4a0ef03fc83b50c9840e4322822c26320893e7e0f88f9ea09f04248274085821202123f9c09d0fe54c0608492caa447042491151ff813247fa97fc10f066d46c603791b09fd704147f551ab8a8246aa1cac109072922a60fd88a88ca3153432847a986061ea2756c0a11d5902be02480aea51b01bc94651fb83ee47ea8eac60d23a9478639791e0a5fb07ec0bb51af808646ba8dac54d23692f0e3628bc2a0c3040c83052fb821a22e2459c10b11654be62a484fe91571514455462983fa18a2978c60f25e14b9630592e4a56f080c95b5161882e458294ec99925394a2e023928a9fa7186c7e9490f8c26243a7efc2051fbd4576207915ca31f0c9c8c752f788423bd2888c60f222144ae1e9912aa1cb0d5487245f9840617e26d1c4151b45473e3b991cea3b3055c8ec4e89863e3a2297ac05d04e1260e9758982a5e71a5c3be52f1838e180a977c1c725db18043938402a5d7026c04e90f2a5d3158c973c32301f14b960e392c4a5c71b2c3a952e186b60ed2872c40907f91ec63d880030026465a13ed0e504f94b7e0c89260a5bb3cbc03f52db8e4e0ee296ccf3100fd4b5e0cb8041219d4b561aa840907fd4b4e23584c2a5a30b84792477da1ca1df2967c563259b082431c51f1845247c28cec7490b8a0ee25ddcbbf233a2eea452c03f114917e609d85f89d5b01cc0888eaca597190c2b652c98f9205d2963c225062209e2962c5950c014b0e3948fa7258319a401d52bf888a110c2038402a57b1a9490452bb827617f474052b9873e3e4295bc55b0bf618e295ac1331ef1450620a9140a56719ac28486e6a563009423a91f506a6484a868c12b07364342957c20508854ab61168290a5570b5c17b4faf8dea15a20ddcfaf03754aa602c84eb0129499e32b86c524ce1d3290ac69724294a9e30d81e6a54b185c2dc52a38e321c542ea52a183da042c79a529f870e45ca94ec07500f2173407880ed227e18e294dc57f133212ca94cc1fb02e14a5e2918e93252b44fc259529383f24982948c197008207b403e528f8c1a14d2946c09d04521dfa945c0ff01594a263a483bca50f186489352858f7a1f4a941c51b015941ae02380ff20d54a0639185b8a4ff1a4c182810b21da131c0098019243949f603c80770e8a1afa3c4c389113d02be17580ae88b3116c22c456b8f1215aa93dc22504f149e639387210ba949de0838305110e3cd43ca800500fd49d60218105032207b48265273845222f2826d04d00fd49c634892168fcf0c2c3f348bf917e3e62937c19303da087a936c7371ee23b9a935d04d1f7149a64578f051dcd499e38988aca4cb197434152638e461c742e84e8b8e623a2a930c3111fad1b0678283708d7b1b0438e86bca4bf185c893525d9aae07b46a9525b8026131a92cc52703b9495e7a7816ea4ab1ccc3b652538a161b9a7acc38906223d62928c2252439493e20f8f0aa49b10342204f3783e63cda835c0ad20d6051a872c019000e4392918c40d2461492e3ca8847097d43a687480aca4931d0c1e58754a0bb0d3482e5023a0460daa923cfc1066948f607880ed00f201d491e8638a48b01e403a92438b26174291fd23f1bd9490636d8758a47f03c4076807900ea18e43a0923d8b36174291dc1931a4d48e614087c902ed48de2108ef5246b112c919c839119145a620c9168a463183c0e381e09d17105c745522f880e118a916c60f0ed148ae0c88e0ea28309ac8a0837ca45301dc03a83530771489e03c80770cba1afa912c0f101be1612911c79b109a488625f800900fd487e37186e50d71487618288bc8efb1df413d521b8c1e079a90cc46b097d485e1129215862609ea909d10b02d1484626380d904f5483e2b3902da05a217a906c05302220252905ceb309b148262b084d8a40f199437752058e06199435c4fdf864a3f7a901c527240311d428951ff861204047b645f98bf23a028fec40d1d1547ee2f381ba9f9707f418a8fcaa3f307cc0938176a3ef01b40fd87b4a3eb16742418728a3e717ec2e951f186160a028f7c06309ee12d28f6c1f902ed140e306850321a947ae41886fca3d312bc0308686a3cf1b7c39446498c9237b42b951e58832078c86d812d1d0145ae203916aa3c7101c3b451e18b26) (ReplayFast.packedGroup 6 0x1d14992549f814600eaa4ec0a3014a100aa4dc76103cd4d369a682dc96ab029c5aa54998c724adca4bc20907fd29fe210841f14fd5256a3391de95a310745685313838a4c4a8efc59b23bd524e4168602a9230c5c18e86e8a91f0c5c16e53e981c24fa2a46c0650d0141860259060a9170d541bf548983fe04cc0c3548784023a025abc35527c12d5623a803a905f2d5c2eb8b548dff1bfc418882ea90b05c40078886a90704840b854818902144a569c65f15a52036406836aa8ef105ca3b547f839e06c2894c55f09b12dde39d9128968f2ddc20e8b46a8fb3a040f0547b883e113258fc3530775141e283853096334dc47b291288c0307043004b17962e2c642eb8b1ea8ef096ca379476a8a31d1ca338728962b514458a547986321aeaa3bc14f06fd2bfe20f8afea41711cc905547588e651baa39c3b9026e1ca2a38c74926492a7e0a7803a953b2a7c2eb8a9ca8df0d5c1ac803aa8cf0d74a334fc780be3f1aa36c207035d51ae07a84d8a8d3166ca244ad395a61ba2a33c35f007551962aa857ea8c7518c52585dd174d518e2ed85d7149949de037927696a706748274b1596a6109458a5461830e173252aca5517593e8620f87711f420fba504c165070927be4f78a2b0bae2822a2fc7490b3e0d7c394545d8c3239f401d81510b69082e0be820aa8b71d247875459817e250aa2bc17f076551560ab8384a8a71d2439383b496134d04584876e9697107c1f547b180e21ec2586cb4b084a2c32a28c4211613107c5845131830a44c2a27c819118904be09781310e51513630d8536a893183c2ff535f9f26107c774498b93163e62569c65f0dda15741308ad2a3cb03e405991e4a627168c30052ed8c6606142ea4ad388321a0c17b86cf1d352b2e565842515a519fe20c865f05ae1ba433f9313038e183c9768401065208248465313a6264d7aa07c421281d4c4e16b8419017e098417e5227a6264952366cf870fad19fe32f82d70dd21bb42ae80a70e5a511ca248721289651349af872d28960b5c32f86ed0dd21574a2394490e42029c20c80bf0c364c5c840850905fa4eac74d92270d9a19fc2c28538a6bf0b5c32f86ed0dd215749af8512a11310bc844544da88e10640e3860f25da100491e9084a897185475d5449814e106475f83fd037e071c21780f9005a144c9cd84572101511e20c80b3068a0beaa22c01d005a01cc03c84b909e1510e00e802d00e601e425c84f4a88305fc4afc3cd12bd50fe2ba864aa84f00bca13543d8e8a1aeaa1dc5d12136172aa1cc7330e6e2d12a1bc6c515f150d60e38604a867038c0708442a8630a141dc542f8a2e483aa16d41506f950ae210844aa85304140405427803e05a49d454258c564442a11cac3048e2bea8c6c3d708c1246630a918c8af31bcc48c45718af215c407c54218c3216d2575c6f115d5507e3788aaca83b1d1439492c18cce4b029e5c6692795506e0e383fea833162c88cc8af115a21d473f91190bd5505e20681c7222218dc8a8541584a6098c01d5413869a1cec44a53c98e924f22a08c59d0cce4e2aa07c61f11e63e5c77a4f9d9f3a159aa06c09309e9502e08783091e41502606d886f0c49408e1a69022a80f02ec9535405869a500e0a1836ca80306cc0f0504780c2411a723c3df1c8d4ffe30c90b0a7fb0f6c92053fb87c61d629fcd2f71dd64dc29fbcef327eb45b41b653f3893a4e522bbc56f0aed406603c9018a7e3074c3b453ef8db6225a9f6c5cf0ba2157c31c53eb80b605a29f4c0f50afd4f9e2ce84cb09094f961ec9160a7c70d5478c53e187aa45829efc2650d094f762ce8728a7b73cac42453d982c209bc1c153d780be07929eac3cf0eb14f4e14a86bea2a3100c8a883fea7a30cbc19680daa79f22d4447869aa7831d149e053cd89a213da9e5c2870d7d4f261e68f0ea78f0f24890536389a24d8a9e2c34d07214f0e3a393c189a21afa9dfc3dd03614a260bf9288a77b008c01c84b2a77716fc39448f38b1623ca9dcc2670d112ede24c868694ab2edc52a53b7893e4e8a5dbc5d9176d4c0e1398ae1869a1cdc1c74adf95c24c0c56f40278146009c9d653b580e606ba9d9d3ab07f94ec61ee81ae96831ccc39b873516814ebe039807901be03c42c184f2a75b0ffc20080a5275539d605180a50801386e9d68e750c86386a9d6c63f0c7a38629d5c36106c600ea9d4c0a3014207929d3c663047d4e960a38f2d04314e8e36c8680a7431b2c3ac53958c324e529cfc15903cd4e763a3828d0cba1b3c35d4eff8b121c4477f5235a46a1dba9cdc72d23f93bfe77f85b89c8f1b447234ea58da23a929ccc6d70eb14e5e1769370a58700ec1b092c2a29f182c8a7539582b216ea9c9c35b23c14e4639283fca71f018c25a538d8cc60954341538b8e8a1ca29c4c74725854e1e03280610b71446678581b322314e16395835b0e861ca23c7c78f0e994e0e22183fca0bb108482e4f0d8c363c329c0c883109d4db6146936c9667175c599537f8e821ca29bec7150e2e1ae29bdc74307960ed2446c88d11594de61a6873d0e2544363448683095a4432781c41b1e054dde9b882ed08954dd609092a09df71cd477d5373848e4dc61a6836aa5df183c20692eea6df101c1ad842d07fd4db63a392e0a6d70d349b2536986560bda9b3c28d0d7d4d96120836a9df71b143a645ad9df6)))) (q (q (ReplayFast.packedGroup 6 0x1844abcc0630b6555de212835107d53b1617581011d8955d64008334aae7016c8a350a9878242a2ab8c7650ec60782ab7c31104fd55b634988bcaad71d149e5866700754bce2a692f2aad303f4040556783de04343db481f9cf2107440f5565851a0af2ab1c6170b7548ce9199008a0d341a4383553d853a54f2aafc54d2abd55862a682252abf11aca72555d84521534a72555b843a55663ee8802a477067491d5557824e05c2aaac4131231554e09381b8aaa3104c0f1554fa3820b72aa6c55b0bf64802aa5c55b240155260f6819100f93f067e08330aa8f15442c0554588de1514263554381c203d42c05537804254da1f6c35107d9550653e8ec1151554fe40288b2aa7b0eb41d1845caa77027404d8d76aa731f443ec467d8cfa545a7d8cd5f1ab23ec46ae5537806e12d2a9ac039006e0d947d34ff183da3fc2a99c1ed2a623fc67f8816eaa63062c6b0552f844a09eaa96c5230b0154ae42287aaa4831d0c1e79240aa531dcc329505b821a416aa93c65d0d961a0a876c05502d122f687684c70026006445e5381a7021bf21c9c06d00de0e4aa92c6c50d39548e90682baa1d7142c875552182fe06baa8fc107248e0202a8ec3272559402e032900b04e1546e333946728b5546629e8568aa2f019413855158ee6225a855c7410eb10df61ed82652a2a0df43b090ab0d0554563928682aa270a2c07c5511a8de00ec0a5837eaa1f10241c1517581264f32333c66709aa1afa55dc16522e92abe1c7839303f205c2519c55b0a2528be5578a330bae28ba559cab31576176451c4aaf8bba176c557517b8e6245ea43fc62503721f4443f550d9cfa16caa85c43508b953fe20794feaa130d04955531b8cbe4c6aa83c5110bfd54162cf85d0aa0739dc15e5501879211721dfc3bf1e0153fe1df90a8a9fb01945aa514d8a4a4532a7dc7730ea553e639d8b189ccb1a5c3488e6492571cec4958ef4a9ef10341ff871b23f953d60878568803711b4028801aa977170c2de91c09f9301ac7e45395821e0cd42b48865100d4b160208123020a06e4a5d807ea14307eca414fff8a964862784c53f243137b608c807304123ffa505c0a5063e03e24f7c54508de12fa4f5c12303d606e24edc51b214108f616e823d0dcd274e31f81f11fd51eee02087ba935707cc0b8499588d626262d5848a92df1b6487b49558db2197c98749418cbe1ba2496c60b2589249620988eb8e5e430246ec79b00fd235e33290f891a31a9c0b848cfa47e281447585dd0bae237446789951dda235a467ca0511d617742eb87491bda18744a088d112de24b44678925272923464aa8eed11a125be03b8073084248dc9fc88bf0656090436182be928327bc77688ec91d723743908a0501e203b403a8073135625044e9863f042623ac0d48a2b1bda04fc31c8749282e25bc4c492f71dd63b024e9c8dd13561c8407880ed145637b430e86390e92505c4b7898925ee48cca3d49aba47e26aa4e6c40d07fd26e62a6822529c9253e27d86e6924f0d3c1f648dd91ba249c3a080f101da270c83f8ded13b618e48a784a30de22852493c8dd0e8a03c40768927137241fc6f689d30c72453c25186f1141524de30b85b2924f237449389bd0e9203c4076907f1bda4a7431c813f229e128c49b834d129e27347848efa929f1bc45074937929e1bc44b0492781e203b46f68639229e2496492907f0946249c378893691bb28144f594f500ea01cca7b81af11b953de1ee88dd8bae2372a7aca050bba27ae3a08a0513d653d4a7b85d911d553de03a8073035153d603a8073005200749d88168a9e7187ca0c54f180f201d42e852298e9248a2a77c66524f948a61e09228831b06340c58d38a9db0d3c38951b99a821a5c6a350c7808646e486354eb86a210741c754e9881643d2a73d0f905ae4e423c3c2250f0e4b1a985c41126150f863ba83e0a44714fc91152ff86124bfaa71c18b29c5513605f944ca8ab105ca2a54358c1e50d287dc61921f54f6620b93d88c9f1ddc3274ead84123ab2955c40b255502be08080aea02f03fc80b54a38c12528a989c60f2625522e204948aa56312049585065831e41927acc06f1eb13d4e0368f52a06b0c2c81a4f2781363c9a935c10524d54b8e39f92e2a9cb1a5c7af9214a9c707b4a4154e18fda1e6c03f800704f5465e0c892230d4e228400b8005232d3cde04d8f36a9bf015c77c433d868a0cf407c54dd883224628afc41522bd536e340938d094d536620a8768a9af018c25950ffa1fe1d329fad3f528f55356049817f0359534e30f8ef4a64302cc99054d180be018c0ee484b8146212aa67c0a1014e14daa66c0a3014e1812a65d149216a14c2a64c183298f174489485cea98b519ca3854c38e4e44baa60c71f0e4204f2013c40d0146029407380e9211a009aa53d3ab007605240e1859f294d52fe08880c0a97b198424d8680a967183ca5954bb8fa21e5aa5cc6b30e5152de20990daa96b187432654b3a892181486a820301f152c63a386bea95f441410081e2a95b079c0f1812d23212e860318168968f2d1c5d054ab8076070c9d654a98b3a1212a53c179027951de1ad945aa7bb1d249ee51198c3e4462137c26f28ed527e20b81e703c6053ca4f517b86a645ea99ac41f266a3e4a4dbc9b30bae26daa52c62b0c99528e3159156a943126c2cb85b8a64b) (ReplayFast.packedGroup 6 0x4b72539c99514e533e62d58baa990f26546438c2114e716ac5394c8799f230544ca872d0e56178461586dd0d161cbc2588515183a0a8c15a8c1718360c14112827b0fd21fc43d18851015e302c02f8c872026308a67cc5e119eb30ac1578c1c990f1cb439792d30986308423484b68f671784396872b0e5e00f40038041008e013c0268c2b1842302c60a86dd2026451414c82ab0d16308c6128c171836151418287b30989265609f8093036256f4ada82af132a01040268c14932b024c0c4813f035206c41e695a52b7a56d415182af056a26542f08cf5190e13c4396872f00be3a7c25c95c324d6190c67c8c272b6e4b5e7fa8082a4d7024c0c4813f035206c41e695a52b7a56d415182af056a26542f08cf5190e13c474f87630eba194c3968d0797ea33c63788bd0990f13742e295b118fe325c6788c8703e249aa67ac7630eba194c09f81a90e5e121c2d584f10b8a2f7c643cc871a0e32124cac11509c2139c67a804f132933d66108c7f195633146768105060a4bcc96b8cf51f5233824cac5ab132a308c6408083020a1e5c3dd87e1002e122c378848e932b16ac08a846b2abe1454292848b132a20f4041884713de3092aafd58b0106304c60b8c1518360894aaf810b185a3ea42ab8c1f0b0607bc224863b042e177c43887deab171e543cd8847107e48642ef853b19df18ec2c149958f2a1e5c42387e1132a33b44f78cee932b16ac4ca848b08da33da74fd5c30a2a149c9078c1b184e3094611958b0c8614fc74f89eea41f01040418795108e57144f78cf90c8614f490755c599ee3404321853f241d570e02f872d0e5e3204609804101061e5442389ef2b6e57046414d078c7e190c68355c18a4e12e2adac1890bc2024c615804101061e6c3ee8795108e04fc0d495c12b52171467e84f509ee27bc29595b51a05570668689d3191156fe26d84e119e556f63b295bb827e1d8c0f355b98cae4de2874c10313de146487455b793de11a423a84bf0a7e3402adac7630e5a1d943978475240212e42fd93d6ab67211c4f78cd6ab6330ac26e8c20ab571cbc5ef525582123eca87fc7630eba18cc3264bbf8e6e43fa5d9cbb3177e2ea22f0c5e124a9567e15981aaaae31cb43978fb6a4ab49543958bc4a4ab29cc39685a90bae2ef4a7886c3027e1d8c38b87650eba2f0c5da89c10c9a194c86d9571178e187431886330c5604540d980f9176217ac1458879287a231c37b9254a9ab176c5294a738e5e2eaa2f0c6c30e561cc42f08aaf171629cc9b5c72b0e5e2f92827c3c70769322ea7887630eba193432986330ae52e2e39695af0bb6322c5384a7397162bea51eca3d048e29ca645d5af0d8a2d92537c5d70bb629ba5c5c72b2b452d962ed8a74955f53c439687170e2a1cbc38c84d10d721afc2e885cb051a0c9c1038563030e5694010803701f2024427b84f50aee12e22f0c6c30e2e1c54acf85e109a20a2c35f45e18e561784602813f29aa2cfc049872d2b5e175c5fe813f0ec61d74398943717ee0d349df8b9b035219340b58c070c3a56aa2f0c13f29aa1cacad88b430e561cc457d813f01264efc39e959f29aa56cc32b86c30e361d94395872f069a2c642f08c170d2230b4191832926d60ff460f88090e2616a45c5841d16c9178609f8093277e062402080830f3620fc2f085a902822aba58cc717064e0c7c3744aaf8e7a024cacf813f0d861cac55781ad02d6322c6538319058a30245ce82411631322e36182730d220b0c18e8cde955f024c09f95b30cae56d41a6873d0126567c09f94d52b66195c0c487650e561c4c4538809102e322c55786a70f36020c60b8319063e0a5460d8c1905ee30541708ac29917024c0c486c304e61a4c3488c8b03de4dac6168cff209e041468587bb09b633d29b5c72b0e624daa645c72b0e62322c9b5c31d26d6563aadac34d0e7a229c40b839102d606a2a6ac3cd29a956ce396872b17fd56c609f80930e5a1c5438c86c52b5e56ccad885d10b9605ac0bf861d167230040d8834d12560f742108b94ab6704fc049872d0bae2fd43b1875d0352171432655b18e5a1cc457b55af8e5a1cbcad6cbe10d8a2f8aad5c421125556a638a8719099e172c2aa84f6ab3f024c09f959f0351569e09f95a8ab3f567c26784cb29e21714ad3559f812653c4361813f0e2a1c642e885cb09ee05f42aa959eab4b1c6c3b295a4a9e31c5438c94f0ab4f1c5438c85cf02fa1b0c09f87630eca56a407c95a7022a079aad3d5a90126569c27c55a98ec61d949d455a781f2569c3b1876503cd569e396872f00be02d425c55a5a93a2042acfc7630eca4ea40f3959f01f1568e0a18a76ab43044c0f3559f822a044427b559d809e2652acdc7470779566633286e8a1e30f7c878559785ee3c0c8725369883a39e422582c726d14306397841921815656097803aab270b4c75f505180464142ac8c617095216caa62d4c500754bc628592f0ab1f0af415f809307c9525e1019496ab1b166ca404d2b80d634aaac5c1072b1538ce187830b060638caac5c10b021e34da695c06d00e234aa691c1f303d6348a10ec6410439562603581070606036a757c449060e3abaac3c039006200ac011840d27653f067e08fb8ab0b164cac1c7492b0305fc2e8557f8c3e49529d2c12103da4e92a86c6192a1952fe02994beaafb164c889557b9332)) (q (ReplayFast.packedGroup 6 0x54967e88d60a8c711246b1465186121a3c29f865111321bf2328c309021e194419a868f1122507e37986c68ca30c2432887fca573357c184810f25e6356c95c92bf852a358295ccd5f257235bc184810f1ab2010c04087950ca3214c32852b98612043c9798d5b24430a8c6b050d986524afa7e8cd5703d207ac0f881ef1aaa35b46b194890312068c2e28d111ace3df47b48f7f24413df695c8d5d29121fdc7be8d5b064a0a5414d83dd1ab2357c21d822705c20f9c1644f7d8b8a4ae46ae8d672912068c68881890b7e171c0518075185e3df46b88329210a11141fb90d30e513df6aae91b50012436275fc2b91ac1226e18a854309b217143458d6d0ed607f438091ab10de226a703c1a31ac1375e34b846b0a9a131a6eac5c51ada16142a7876b03fa3f425eec22705c2092c1648b99a246249a5b8cf25089207bcaad43f387e610642c34b4f85ea3f1a34fc6a30d3d2cf626e92bc9623106405981e694ab518c52a4b058c82381a54cc6f3283d2a262ed85dd17b929fe53f8a890de62a3659e8b99083a2dc2544c6f315032a045888425169d2a06210841f160929fe53f8a811512109454c4a7f94fe2a1c20e8a8c9ba316f42e18238969b375431e8dd6968f34cc0ca8dd0961f2c545a34ac7961e10945a64abd8cae549255acac7157a175c55a4ab3820a3df254bc40b1d7d2a4e60d8449183d2a465488a930bae2a5a517ca2f15655756a33912ea3b706148ed46018c1e1802ae9c61b0a61373eae98dcf0a3635aaae9c51f0a2e35a2a8cc3e9059d40b6084902d2a3157460c88174ab9f042c7ae55cd88d645daae5c1ed02e94b2e29f92caab93019425c55c180be1cb439795c0ab8f145ca8c95c590ba215427e55c188ea5702a8cc5172a31570e1898fe29f8704242b68fc300fd56f62f08c5499ff56f4348869319fd56f665b868f1959519600b84be9d7f3afc10083fc8a5b04542969464a57f1c9437092bea92709049554b03883e10845814ba98c72524c07c4b8d8cee2ea257fc42115fd2d9e5968b67083a2e328a1d143096156ee2c9938aab6f136c34050238e6e408aadac1652b6956ae07480dd2b5556d620b861927511d9e132931a880b029c05280a3080210143b387270c0924c605080a5126148ce91992f6a92703ac07380a70146524aad9c75f0ec2212aad8c407293956ae16082c304ba0d22903c0a7014a481a35cc7210e4a1ae29fac34f27e94f563a193d49a7b10644be4d3b814a028c1ad8ebe9a2f03a406e83489a2734ec69e8d1305c2345a69ec2e305ce34f2ad3c2a10d7d56966ac86771ac9568e05380a50dd9559e4289566ab171d7c44b4935814202944668411126955c605280a32277101c2004d43814a028c204913a9a77345469d82eb1a85551e05280a701d603a4a97d0830dd542d68a490b50a6950de12e9454a503185c254928122494dd620582f10636100c10080f8a6cf05648b45315895e4c52976c7630eba194a935c3290dd1499e2ae9020a41f1cac397873115f6568c5f24f718e2e1c54268936694eb1b1453a4f5fa86e2bda676c109020e332a643cfdd0d7508ae112822b06d52abe39b8f7126e129ce423886a8f67071c9b745e199da17843d98a7302863d7c0a185a90b56321c53a8aaf14a5321e643872d14e143d67fa89ee9ebf1cac53b4e9f8a4a0454aa34a738e561cc457d85db14e533b6397873115de33b4395872f1d3e17745f24e9f8f661cbc5314ceda9e256ac3d98ced1d3e3d7a7b1c2d705f53d7e3978a4a9d3f1ecc2f0813f031e06640cd8e9f241a304a74fc7630eca1cac39894b703ca3d7c1c38e9e9ebf1d8c3b281e51ebe3d8c6158c0f18160a8c15782b5256a305c60a8c1b183e0c4476292c69ec70acc15682b9054233346508c431ec632d27afccdd183a30ec15b82b1054a33046498f63194d3a7e1f2948918c533b63d9872f14c61cbc5f38ced26d61cb43978be10bc23e6445688150e661cbc0c7871b0eca1bcc5948ab1069a0e4420d842521ea2d8a676c72f0e562f94396872f17c2178439787b32b4e2abc3798ced17c533e616b916a99db3e6445a888f0e661c5c3978657156233b425e86990dee1ba41688c8a99db1c5c38a87190b964bb430e86310c56489c37b86e921f20b448f24ccf8e2a1c6431b81850b9d321e32b87350e9a499c4578369111219e2557c6d3155d29ce3988a3a932b024c9df47b38bc21ecc4ca808914e655c4397872d096e11d464384690e56333c36e82b1054a0adc3458c93194e330466a8cd7044a0c142a28f5f04f5333e2f087b3132a022453995710e5e1cb425b847519ba321e0c482b905660a840d18cfd1a0633346448cb518de027c2a2830526e929ce3d985e114e633cc15c8cd28f6726542f0872f190e483cac58189190e26543d98e9f241e020c3ca8f43108e1cb4395872f0dba0a8c15782b50d1649ac67c868b19da32ac64b86a5199e54baac5ccf919e5333e1898305199d557e11292dd860a09ea935d2d3098a130c65580d9003209ea907d20f0eca1cbc39684b10a5656ea907c72f0e5a12c428a818924d656f48a2920f2b8549ae09f87630eca55c4809c05f03cd3a7e64389950f6606242f08a730e5a1cac3978cdd19a61b74258868b1d3e33541ca808319b21e5429195b29d3f1a2cab886a50d52017c0328cdf194e30ec649921701fa) (q (ReplayFast.packedGroup 6 0x1f5c7aa88872cae54646b85665ac2658dc6ad838906221aec6b78d57020a1e248579664accf0aac6ac56659ab2598e1558d5e8d771aecb27c1051aad59363cd80828d775934b1b8d5b03d21aec6b38693117a0c446b1965f2c9e59867988fba8d77584c35d565f840a37ba35dc6bb1ad2027cb26965dac6e356cb2c8d6d1f761e547bf8f4f2362593c6b149ab9aaa460c4d546bbac6e356cb2681e90d76136c6b28045228635c49f4965b861659563718d5ca7d3584cb1b8d5b00de07a47a5809b1aaa07fc1009654a2870c4c50946bb88f658dc6ad86c301ea452475c868b2286359402280810f2a3d0c3f38d5d0cca1b8c35d5143a292148c9f489990cca450ab26d6571ae2032cb269614acb358dc6ad81e9040e08246a992df1ac5595e06580d92c6e356c0f4854f1ada081c10496559fae358ab29c0d92c6e356c349854b04fe35b410382091aa60e246b156518dc635a2b26cf4f1f0e032cb1b8d5b03d259346b195191ada081c6a992dfa5be355ab26c2050402355c6a991831141546606580d92c6e356c0f485471ad23f5c0ff8d550dc635741149518ac6f58ecb0996392c6e59260858d56ac6f59340f48d6105420a546888d5900d65924b1b879d1ada2014b288d63060e46cc6b48d5708924b44b258d5d0dc635c2b28d64d1e9e593e0f482050402354c8c18170ac9b1e54b24963aac970c2419b5649ac72591e0838fba9ec308141008d571ec2354ab22d5eb1ac5590e3e6964190a21312b1bc2092c6e355ab1fd6131a2207a46ab81931aa635840ff82a105660ab46aa8d5b1abe356404d806f0622112408582ed1e4558f61518d5aac7757bc6885639a0de357a7b0cf611aa93f066888d6308920c1c08292bf1ab2010c7e082e11aba3a1473b8d670d161b8c4a58d68ac6f34440828d6320de357c4598801257e3dfc7dc8d58a0df0a6c6b0501b80f2551c07c918906020c9418d8d5d1ab6357c114901b04f61fc4418906eac6b0c4c29d855f0aa615643808d6d1ad635a408495d90c4215b296bc68f25ae1312b11c30f1ae20c0c6af93012c454ab606c80c9060211bcb1a868b255a3564021924b010158d6064894b00863b7a13ec69304f958ce23684fcac630a7c6af562f853a0a946af86511add58b614e845cabdf0a846b055c39abe46fe15a8d60a0cf419c0ba501baa8e1a4c3488d67203635c244dcd710a86043c345830101ee134444d8d5300da07e4aef8d5b063e3574ae191beabbf07e4036838924723db47ab8f83002a0a0291cc00f002248e2761c10f06020c941908d5b1aba577c6ac87e71d8657ba44dc4d51135487604e8229243958aeb0f821eac4f354c1d68d62a6031ad46b380fb01ca038407180dd2602344408c960b1ad6355c6af830305c20cd4403962590ca4b2a980c0fb008602043ca8f87260245e46af5301823635ac980853f0a86359c35a8d70a603355c08d8d6b008657dc3cf88652601588e08b8d110086355c08d8d6b01f6038c0f681912c46356cb13962505220e1c03f8f312ba158a63ca8f4f02e9589e07d81171a22046c6b58d57032207b40358fb90c861e543cd8f7f1e9e1f74b03817524de358c1c3844728655896617853f0a82359c6e88d6cac4702740c881ed061642bc45d9261070e15042a18d611ac635b46b8962188a640f2b0fc1890322061c6a9561d9aae06a432185c51ada15040f886269fdf0c0c1708fc11fde0b22b0dc1f11aad58661928c2f006a04e4b0c872928e21d141485619806a0c9435695eb0521585e08396158f2a3eecb09c19d1aad58462e28d6c9f8b15047e247ad87f201e4104855f231203ec19087ad1abe045c8d28d111ab20644b088d5b215e0e1c84ad0951ac158461a18e889dbf358414a8d588f5b0fe42fc8209185e1eb46b485fb0b863a043728ede8f5b01b40c987aca5370c4c08c929b1ace154c5ee96110d2258025eec0730fd21fb47aa87850d4e05d40b88389000a049c8c18d611ac6028c15682012312356407c8d5d06362f746af5611a42e5396aee8d58a537539408c83130d2e1534b0891b71bae131c6b48d6508d21544291805925355846426884f0d4e3ca40b8960f802a09eaa72c4e309d2359c6b2846b0a9a375ca72884d002a2342a42c85f10b61f1ca42560d84fa1a2c383560b80e6045c07c560983de0c1c4435607813a0c347b64fe9860a0c2c6af8fe91ab93cbe13c8f2f1f7545f67d3917cac0b35841d18d52ac070eb46ad56019d7e35baaffc3050a7e01c408785630aba35b46b4809f1aae07c47b695fd9ed227baafdc0432bed57e62a18d70abef042404055f59abe57ce1598d60abe3043c2b655ef85c20cd2af6c3a31ac1464e18782cb23261bf2af5c39d1ac149ce04e9272abd335748b98d54abbf577caf3c10f2bcb0c4c979489d85c222727c2c2090aaa01cc08c91890652421405390829bdb1a44aa3830520de150c2a78d6b1ada0824af38007045235741908ded1aae3444af2808104fe1e741c388051f0a110aaf3c691060a412413d87f11126507aaf2cf432bc71e54af0c19d1f7547ae34883052bc200448f5827aabc30c1403787b52b87220c37e4a138d22284cae155df9a2257761568d60a3d747ac3f855db9aae04740f790851ac5284e00180111425576604f853d1fc5575e0fc955d8b8a354a7ebcd531bde3f5aaadc40d254d) (ReplayFast.packedGroup 6 0x221431243459ab60c146af8277005e0c041d883111ac600a407c830b1aba00d42c3834522090ec60148d5b1fd235ac1858d5d060a357c1888d63062635c40648301023e09dc61785631ada49c42228441070e0d7c6ab844708a61b843209473076254cc6a95271862635c42ae8d690ac2359c23785631ada0c2c6ae83111ac6036408f83e707f235542f391fb0faa216427f4fe9862635c413b85571fd1485606a81fd1fa20e7c6b150c38c7a15047e14f8583e23f127b0c691062609ec3f88865106258d27acc06d00de580c6a94f518a8615342a48d6b1ace35a405388a29e6f07e403686070f2a003c4438311060e58e46ad4e078086373e1498d5897bb150c18a8f6c96f722144288d6515423c246b34aa18c86181c4018d6d0a8207c42b385150ba6179431248038c8657c42a188031ae1294630385651ad2373c29e85669007159403c832b2a8e200caed8a509007551c03c88031ac6024484248038c86181c22488b310061f74937955c94a315941958d11023a067484294630109282e2b08277063a551cb0548b98d260ae46b746bd9ab608946b392150fe221448da4685863a3e2a299c30f05950be608c8555010e359c6ab807304ee3afc6b7954701f257cc6af810b05f23e1419383231ac6356c6ae81ef08921a4c3f387ed0fba087c31d858485f335bc6b38d710d1e357c039811904ee551c07c83010a66282c14b828b1aba0be46ac82e1154114ce6b78d671ae21a3c2a68d571abe042c6ad86bd2bba22f452882bd03da068c6a94087ac02021c23d84731aca1a142998dcf17491a160438025023202543428e071aa51a16043847304ee01cc2af8033023203e41808025012a1b0c23f8d5702d606ac15682b307ba56943428d5f16f611246b18f851ae2355c0f682a1055a356c6ac8bdd24e1021e2af8d5700e609dc89485c51aa6021c6ad86b51ae2551c45c87ad1ad60464a8947ad8a861eb245cc27706020c2479b47ad83da01b43038643290a15b2043c087117235ac2af8d5704ee551c3d68301060a3cdeb058d5e8f5b44a434585c51aa607b47a88d630c0e49cc79b8d5d0f5a3552043c8b91ad6355c2e28d5303da16f4894868b00e609dc61780d90a8614f46b88d692186029c7a88d63210a0ca48338387088a021c9d54f5187124b24ab748b99aae157c2e28d5303da44a4345807304ee046445c8d711f0a358caa3838901f205d419187cb1aba2e8e79491f09173355c6a981ed25351aee0c98d5684ef1aec6b5860704ee15046b688b92cb2344245cd6371ab61aec6b582770a8235b41048d63040e354c1c48d570406460c303864303263d847f842778d7635ac30381e91aae09dc6b18205040208246a991831ada064c0b887cd10ca22e213bc6bb1ad6181c13b8ba31a223d646ab96371ab601bc0f4831101b61f747a88d53040e35b43208f612c7e087a7b0c4492be93d46b1b8d5b0d7635ac3038f5903d20c447a84f598d7635ac30396371ab6026c0678d5503fe08046a995df1ac52e8e6ab86bb1ad6181cb1b8d5b1746026c001800f1aaa07fc1008d531ac6064496c90cc9747355c35d8d6b0c0e09dcb1b8d5b03d259647f18d6d0622358cb2f8fbb0f3e26ae43292fa8c0f04346ab42778d1626ac6b386bb1ad658dc6ad82771a22355c30384e509be35bc6b286910c8635c4ae589ab1ace1aec6b596371ab601bc0f48ba31eb2036c443886f10b6159c28a85d30bca18dc3128d6c9eb358dcb2d8d5a97471aec6b58d691b9e11b4ae285668c0f355c4d58d670d7635acb1b8d5b01ea038426c9149004a11cc23e8d690a66025404f9199031205f46a98f591ac608041048d550c0e35b42f38ba284ef4fa4b1b8d5b062209dc6b1965f2cc23d829f4d6132cba000c9f455cb813a027cb288d5c93571aec6b5853f1356354c0ff8d55013607a4b1b8d5b00de355c08682051ac60c447b68f6901ea03cc26291b50d161c1c6b855c3857254c24d5cd570d7635ac08689ab2c4a1f324d5c1932c6e356c4d595ca8d77570c6af86bb2be63442ae1d5c31ade1aec6888d572c6e356c0f483050216595c27184e91ace3594349846b117a594c3f888510985595eb2b9662accb0e24963566381ea03842c295430c2658dc6ad83052b8635bc35d8d111d2a02548d095a50d12009401e8d59044a598c13d87e90f0a09341708d5d0a6e1b8c372943d17f9598e34586931d2e359ab2bd6371ab61aec68895c31ade57746ac822506560af46ab810b060a01bc0f480f501c206240d18d532cae20044598d63040208246aa8d6d01363db45ee96530a8e09ec6b38d690d164522b2bd6371ab60c143e38f8304f226ae1c48d63040226aaae1c6bb2a333afc68846bbaa32358c10282011aae354c8c186bb257b1a9c45046bb8d7635bca8c8d63041235b4b2f82051aa608048c18d57020a570cb2b8d67257a355404d96371ab601bc0f4879b1f723564b3180daa57b153c2a38d71257a35a2b31d6371ab60c14b315657aa32358c1008d550136355c08282091ada08146a991832cbe1aec6b796371ab607a42a5929924ee1a9c6af879b1f72599aae1c4e71aca011496c9298aa331aec6b795192b854af623d92bcaa33584cb328d531aae04141038d6d03d21124a8c863f043d5466b328d531aae04140ff8d550136081c6b696371ab60c4403781e90fb2))))) (q (q (q (ReplayFast.packedGroup 6 0x131c18f868b225e0a42468c6df010e359c08f92d91aa64bf43e688510f92356c0fd81370536357c25f964900263d5a36fc7c91ab64b646a981fb010e359c09b838720de357c6b0964905420a546888d59008602043cf86df1f922144345925a8f9323446af80871ace282c6b886970f924b646a982771dc22a841408387071242546b147c9a5b2354c08f8317063635746b183890f924bf2770c28b03863552550c0871ace282c6b8869725b2354c0fd81371179282eae58d5711a2357c18e86b725b2354c0fd8137023e3cd40c8953105663442468d2d91aa607ec0438d67026e047cb2488d11a22355c93f8d6f141635c4ae595c31e69282eb2492d91aa607ec0438d67026e237634b88bc91a3592496c8d5303f6021c6b38137117a1a5c6b895cb25b2354c09b81fb023e37bc79a48a9a0e635b2145d2d90366530404395048503021c6b392d91aa6047c014802f04ee03ec30380f91ad615542a88d6d115235a20b9c4472079021e96c8d5300da021c617828102e6356c4688d5503e604dc04d828b0f6a220c35a8d710d161bf2145c28102e6356c1458029005e09dc07d860701f2154c6b548d1827204ec3574173a5b2354c8f8817288771e547dd4173806e00bc014802125b2354c0b983891ac604dc140868b010e282c1c382771ac223446af845308764eac4518d6b0c0e49cc6ae91730b3e04f2468d2d91aa6237468882810d1604dc08f96491aae064446894e094170c6c1908d5f1aba592493948dd82e64b646a98aa114a209dc140808725b2354c6ab81ed11ba400c6b586070d1630bc6b082b3055a0ae46af8d591ade49448f5809b1ae2355435886ab1dc12376345831b05160c846af8d5b1aba592490e408791ba34440b992d91aa6282c0438aa19ac60e24528d5ef1ab5021e46e8d110a760a04014802f04ee021c07c918906525662043c0910232021c6b585411ad9282e6ab92d90326354a46ed2d91bde23740658fba91bb035c96c8d53023e1e547a781708d774b646a98029005e09dc5054281a5b2354c08f80370502136435d8d6b09c634446f788dd01ae032c0b88f311ea5237601b828109b21aec6b584e31a22136c6b2804525b237bc6a9811f11ba35b40fd81710d4e593246ec6bb1ad60a040b992d91aa600a4017827711ba357c505d0870236358c7ee83891ab5237601b828109b21aec6b584e31a224b646a9964923e2237235dd2d91aa647c496c86bb1a2237bc3038d53023e1eb6b3081708d7700dc14084d925b2354c09b811f09be1aec6ab8d6503da190c3d681711ae21f345058865110a357c5508a5091bb4b646a98137023e419c0b888dd1e69419e96c8dee8dbf04dc73b8d5d013a3f22140d2d91aa604dc08f853b0abe15642a98d6d1ad235ac0fd809f0c0e3cd435d8d5282e74b646a98137023e05cc29d855f0ab2154c6b68d691ad607ec04f86071ead05ce96c8d53026e00dc0108277219a136434581731ad60a0468890030232355c04a81ed051606248338d5a85030a04a318d5e850305cc6b58037219a1364014802f04ee046c3428fe52b3105ce01b90cd09b21a2c96c8d53026e181c91c8d6d2a263444a3181731bde357c3e586a70dbe3ca43cd8d5b00fe001c14055138d76021aa31d2d902e61a9c6f7879b1f6548e63038037219a1364345859f25b2354c09b811f185e07ec2a08f57013648e46aa8d5b02721aba866d2d9219a1a9c3cd95131a22518c6ad86df1abe37bc7d9d6491f753d4e26d8def1f66359236fc02f04ee30bc7a9831911463d4436f8d6aa8c7544c68890cd0d4e1e6c3e58f29026e52e4a318d5f01963d4aa89d0cd0f9a219427184df1aae35ac6b2864314a22dec6af8f53141657e2a31c13728c60202a5cd0df28c7001c13c50cda5b2354c86691f183da355a0b9d2d91aa6047c6f78172a19b4b646a9811f0d7605ba7a9d2d91aa601b409b811f006e3d4c18e831906360c5c6b88d5b1ac635740fc809d28c63db43038d6b297213846b7869123e23ca427187cb1a2237bc86654b989b21a2c8f687c98f9247c27a9d2d91aa604dc08f8029005e09dc07c960b01f634446ab819103da05bc7a988dd8d4e000c46e5471a0de356a36fc53d1ae21b7c6b454638f8e05da9f4cdef1f7547e6148838723f1450e1c482789fc73f8c7e491430d1601146b790a71ac94b6609981dca537593c68851fb88de131a75bc7070d161f9cb2a46b7805200bc13b80fb0c0e03e42ab8d6a8d5f1abc35b8728868b0a646ac4137806a30bc18083451d6e35c494d829123f6354c09a8137076147ee0178301005209dc75b8d71006a0d1494d82910e0603e406a811f23f64b6468881710322355a96cc2a1012202346ab953114a547ee1808035068a4a6c148868b23f6359c06c9642a5370d148378d5f060e59128fdc345185e47ec6b486df1d6e35c236fc035231e1b7ca2f4eb79d6e0d128fdc34523f659141af8c2f062a0c346b88d5d0dc251c2938c3f91aa9400e014802f0232400a8fdc4fb068a0c0401a8291231e437275bc3092c711ab60bb8eb713dd0ec635694b8868b356c1858d5d0622358c1a283f9006e00bc014802127560c4c6b88035185e1b841d88d6d0b3e4c9c2e3813c8763356c1858d5d062635c43718d690622358c1a283f91aaa0f9c0148d571fd235ac06c80d5023e19042f391fb0faa) (ReplayFast.packedGroup 6 0x1a2c6b190731fde35b46ae82f92ca1077e19483231ac6077c6ae43f388e62cf21f3d1bf1add0c5e0438277030e17141c38d6d0ed63f2c314842b07ce179418b428b9f0e0fcc1458d5c87e71524b188235013e0cacb2485f3053239dc1d68f591aa6221c0f98d5522e20fcc17f45f3908e1a2c35491fb1acd0a2e1459630862f3a046aa428ba2f20d1213fd54709b63594688806b00f209dc6ad8fe9051635a413f8d710376357c8708795062e358c6ab964900d607bc17c96111fad0c5e13b954700f206ec6af96491aae0be46b684d120e50be60f891b284ff0a2c6b4809f00f2356c7f48d1109b6359402284e12a8e154c13b854904fe03e445180fb058602047f18d571efe07bc0f881ed03d6358c6b68d531aaa0e7c7be427f9ade356c348854908da027c688804504ee038c80d8d6305f2357418b8d5f058659248708fe30f2a07e47a18d5304fe0e1c7e842f984ee08a43f387e91e863d5442a8795059e4be404183e707d217946f781cd1aa90a2e03c8d5b1fd2344426d8d65008a13846b7828b1ae21a4417c85f31abe0c5c6ae87e71e861e54342d4291aad17ce6b78d5b0d223444b2490e10f3a2014440941f06690be626d8d65008a13846b795470aa601e413b80f9114603ec6af80811aae1e543ce8853100a37b44598d62851701e4aa384db1aca34442a982770376357c87087951e863adc68884db1aca09dcaa380790376357c87087951e863dfcb2483290646358c6ae809d1fda0e246a985c51ada46c468880cb09b6359402280810f361f743ca8f4301ae0364aa38079010e09dc2a78d710376357c14592bf1ab60be419483231ac635747eb8fed070e061c6ab8189085318fc224821e85f309dcaa380790a9e35c40dd8d5f0a8e35a406584db1aca0114040879b0fba1e5406b8d57033a18fc371821f1aba111c22490351ac50a2e03c81bb09c2154c15f83270be506ee08d8684826f355c68881910196035c06c81bb00ee04dc6ad8d5f1ac20a2c6b19621070e3cca145c0cb01ae01dc140d2611ab506eeaa3827705160c748004137826e064406580d7010e09dc03b80791ab6359c44f87890a8a0e1c6b18d691f7640f43cd8447050211143ee91831aaa0f9cb15863b03750a2e6ab8d111abe064406580d70516356c17c8d6308921aec1c384290c763fc410f80050dbf1f6c35bcf7f285110a61c38d570892344409b80d70a7609dc61786390d6e3554ae887cb0fd610a46ae86e123be0e646b046bb9a2206447e046b78a764adc6b485451ace17ce35a870685f3355c688828b1ab614ec09b82f90be64adc6b485451ace1ad481045f384ee04dc8c18d5503760f9caf5844485f305ac29d82770ae241cc35a86b31ace15146b4958d0ba10a2e09b81910196035c06c808704ee227c3c48d61070e358c81e8445088e11541f3828b230635540dd863b2c5641cc3ee868b29c106ee06b92cf0bca06ec450428b985e52dc96785f323c50a06a5b92b6826f0c9c1948d5b0f12358a043c277005e00a401b92d91aa6021c6b3828b1aaa04dc29d854d0a96151429f8d711ada35a46b585fb0a264adc6ab85710aea0c9c18e83290326356c6af8d6305f21e2468841378516355496c8d53026e047c014802f04ee0a046b686bb0f9235c4ae5856301f21adc6b5900d0232355c6af8d1103224a8235bc6bb050235b43e48d712b961adc36f8d5b010e359c96c8d53026e047c6ab81ed232e22f479a8d11117254c23e4c6bb050235b40438d670dbe356c34b86b725b2354c09b91f111791aee36f8d5b010e359c96c8d53026e1f2435d88d11ae21a5caef8d6306360c846af8d5d1d861f9c6b587f110a246dc6eb8d691d26359235dc0f70dbe356c1408d6d010e359c96c8d53023e031c30396491ad6357c35d831d062e05dc6b88d5d0f961a5c5d148d18dbe356c96c8d53026e047c19483231ac635740fc83891ff11f2636f8d5b050235b41458d5525b2354c09b811f0bf635a404f87c911a235c41948d6303f23f52468c28b1aaa0a046b685fb1ad2179436f8d5b010e359c34b8fe68f9303dc1408d6d25b2354c08f80c70c0e59246b58d5f0d7605dc3e288550f9122aea8c8d6e8dbf1b7c18f8d5d013a04dc18c8d5f2c924b646a9806d064a358c0fc8f6d0f8e047c6ab8f35114254c41508d108f930a2c6aa80871ace17942fd88ab1ad11b7e1408d6d0516355409d813925b2354c09b811f006a30bc35b86df1ae20ec4ae58291070e3d5c0fc96191ac51b7e36f87c91a22021c6b3906f25711f26043962f1acd1b7e1408d6d0d6e4b646a98029005e09dc6b585551aae03e40f681191a2206440438d67026e1ec235bc029005e09dc07d860701f215546b542818f92356c14096492c710a061458d550dbe0a041c380350f92356c19282911f22357404e868b25b2354c0fd80871ace01b409b96410f6d0a063e48d5b0dbe0c9496c8d5303f6021c6b3828b1aaa04ec09c8137023e00d461792fd0f9a21441408f57013a027c0098d5d1ad2131c34582910dca0ebc3944281810e359cb2486b70502357c5058d708dbf1f246ad80871ace00a401782770dbe234407d86072c9235ac6af8685063235c41408a0b8d1e0a7c6b748d19ac623440438d67023e4b646a986df25fa1f3442887c70f92356c0fd828b1aaa04e40368137006a3d5cb0380131aba)) (q (ReplayFast.packedGroup 6 0x5662356c4ff1ada09f41458d5b060a592435e8d11085218a46b181b51ace01e4aa3908489ff09f41458d5b060a592435e8d11085218a46b181b51ace01e413b85410a9e151c6b58d711ad20ca47ad4429836a359c03c86bd1a2209f41458d5b010e09dc6178429030e0e1c2e085c51ada15042a785471ad635c46b4954708f63d6c1918d5d1fda3d0c3ca90df21c200f46b2946727123a62214c0d7036a359c35e8d1104fa0a2c6ad9649031217146b685410a9e35ac6b895471f521f246b187db0852355a0dac4ff01ae06d227fc28b1ab60b3c13e83050d7a3444b24877c885715441f342cf8d2e10aa0dac2cf00ea13fc2a281b51ad113fe13e828b1ab60c14b2484d7917a2374215c69303be35c20dac1b51ad609dc7ad827d0516356c18286bd1a2259249798d7103be0c8c3498d5d0fce1fc47a188510f2a130c00490de859f09f41458d5b060a59241678d710a9a2372167c27d0516356c18286bd1a2259240ef86930f0635a43718d5d0fce3d0c3ca93e8836b12f413e828b1ab60c1435e8d112c9209dcaf388ab0a7e35c43be868b036a3574052832301f201d46a982cf08561ab2167c1f90fda358a0dac28b1ab61af4688827d060a14fcb24877d0d16579c6b884bd115608a426b8d6306521f943f68d532146028c0538d551ad211bc3e487f710ae0b3c0da84fe8fdb07ec45447e58516356c04e853f0d7a344413e83052c921ab60358fd889af0a2c6ad8229013a14fc35e8d1104fa0c14b24806b1fb214fc35e8d1104fa0a2c6ad830509ae09e43f88f430f2a437c00490bc89af07e46a9827d0516356c1829649070e54921a2c04301021e547c3917885170a2c18f8d5d04fa592495f8f5d1ab10a2e03b827709ae35ac7ad8d69068a0a2c6b3434589ae35ac03b82770aa60d12145c4d71ad601dc13b828b1ada15541a2d54701f10a2e2a2809f09ae35ac03b827d2c921af468886ad1ade077c6b8830905163f24021834485171af4688808704ee282c0fe81fb1ac6354c14581870f2a1e260c48fba8d5b151413e96490d7a344413b954701f2155c6b8868f06121e0c328c7891ac1135e03b827d06561af46888277244235bcaa380f909ae23446b386511ae21fe42b1855d052235b46b483871416581435689ef000a21443cf95f689af35bc3f284d71acd1f9613e86510e0635c23c4d21503f6354a13ec27d1abd0f9e273952c84fb09f41f34607907613f218bc7e50f3909f6a38827d2a8e09dc34886931ae2359c18e901884fb1af4688827d00ee01e4b278d5b1ace35841538d59044a010c0408795108e3d0c13d80d9098909f6a38827d1ae2551c35e8d1104ee0c4c3038fe501f2357494d831b0fce358c3f68f43105621bc3ca83171ace15343be43178d7a34447dd8189062e37ba303c3132a8e1af4688827701ee14ec303877d1ace228c2af85591ad635b46b495d91ec207dc0fe82291aaa358c6ae83f9234a08946ac46078d7a4a6a13ed5470d7a344413b81bb063a35ac07c86070a7615842ae8d671ad23f3c42788511e521e7c4a580431ab20a4c6ad86bd1a22021c13b827d0f123eea401d61f1aad1af6afa95dd167a35c4aa38073100635ac08c82770d7a154c07c8d5914a23afc6b783012c92355c348822504f641247c182e11002357445983211ac52cf6aa38073100635ac08c82770d7a154c07c96490656355c19183291ac61124aee8fb08d7b200c6b581192a8e355c03982771ace2cf435e8d710aae03e419383230652356c6ae8d630fce3e0c40092d129c91af6aee8d592bde1af259ec1191d7e35bcaa3807304ee1a4c3478d5b1ae20c9c7c5480394a23afc6b78d571006354c59e8ba31ace2f74403886525f658425eecd57010e22cc6b18d6103463de25d1c3050a7e1a4caf8885f1ed23e0c83a4803860a592475f8d6f1aae07b44018d670a7e55b2401cb3d1746355c0f6830500de5924aa380731f8a35b4a89809117ba150c6b890851006358ca9f886297bb0c140378e9c9747355c0f6830500de59240688193290a57c25bdcf9108b92cf63218d569157359c6ad95ff1ae2579c32888aa95433da425f47f99ae215746b485631ada027c03886070a7608b411a8d591aba0c0cb0d87b50ff245e2468cd5f2c92234411682351ab23d746ae48d18ab235a42af8d6d0ac235c4b2480870522282c468963a941707ec0fe962691a301ac04f83090a763f347e49199007a11cc75947eba0de157c03b806b04ee30bc6af85c51ba2354c6f78fb30f2a3dfc7a788d123f2355405187eb01f123463038325063e0c9c6b18d5d1ae207e404e8bdc917343246b647eb8fd6021c13b8d5f1ac222040c48def0746061a440c2951ab21e7440287951f0e22046b188d11aa60e8c45c48d18f2a3e1c4408d63052a35643ce88051e9e07e445c8175870e05d245cce771aba4b446ab488181c60a546ac80fb04ee0e741488e7704463fbc6ae47eb9dbe1fa602180fb01011f261829649010e09dc7bf8f831f7652e43c4c1891bde0e1c0c346bbac9215b22b2cd65008a159403d902d1ad21aec27c91488d771e7c43285592292429c5bd8d568c53354c0fc8fd68be7197c343442b8dc6027c6b441df9ac235bcb1e8d6f07ce357c6b08d572c9209dc037830505720abc6888d59044a06748578fb9070e1e543ce8f871e86201413d81df1166) (q (ReplayFast.packedGroup 6 0x17d4588428b80321af46888def036a03ec1458d5f059e111c3cc83e6859f09f400c8d53059e47c41d243e7836a03ec35e8fbb1a210e961458d5f0032354c35e92771a210b3e00c8d53036a03ec35e8d11013a026c0668d5d1aaa4a7c799428b84fa00646a981b501f61af46888d5703da3ccc6b0838708a60a0404e809b2bd10a0600c8d53036a355c0f680fb0d7a344403588872bc509f600c8d53036a03ec35e8d111ac607e46ab8191050258e40da80fb0d7a344403580191aa6358c0fc828b1eda3e0c3e3827d1ab60e248a1801523d909f613e80191aa6358c0fc86bd1a2201ac0da80fb0516221c3ca83991aca0b3c01e80431ab208b40da80e301be037435e8d11010e0a44345803b16aa11cc6b487831acd0b3e00c8d531ac607e435e8d1100d606d407d828b110e1e5416743998d7a344402281b501f61af4688808704ee200c03f428b9ac6355c35e8d11000600646a98191219d09f66b1827d0516356a167c6bd0d0a34420b7c16f1e623ee2145c28b001e000c1c380191aa607e40da80fb0d7a34446ab8191238e01fa145c0191aa607e40da80fb0d7a344403588870f2a1f5c167828b0c523592167c0191aa607e40da86bd1a2235ac08d8d571abe1124559428b8032354c0fc86bd1a2206d407d80df01ba021c6178d6107320e941458d5900863f22145c22d22f909f600c8d531ac607e40da80fb0d7a4b7c68840198d7a34446ab819d084609f47a181b5003203ec07280e30d7a3444617828b070e1d241678d5b068e3fb41f38d5d06b610a41898d710dc21ca4b0685c11acd10a61678d5b04fa3d0c14583871fda35740da8019068e0f9c3a484231aae03ec35e8d1100d642bc13c8d5900220a9c44392e103d649c2211c1b50032046c6b5853f0a8258446b343e7859e356c13e8f4305160e1c7f68d5d036a00648d28d59258e41546b1439b8c82189a167d5ed05170064a388277010e061c13e887d036a00646ab811b1ad603ec07186bd1a220a2c6b385c5036235b40f891ab07ba0a9c22180851ab2358c2118421215d0a2e13e8847036a00646ab811b1ad603ec35e8d11010e14fc8da89ef1ae235a43718d5d06161ec40f88fd1117109f63ca81b51aae03ec35e95e11a21006635e8d111abe09f46ad87c90fb600646b385c51ada357c35e8d11036a03ec6ab819d03e218fc10f8d61088e11246b1839f286500666af827d1ab60c141458795108e3d0c167827b0032130a145c6bd1a2206d407d808704ee0a2c3c4818685171af46888d5f04fa356c0da80fb01be03740438c2f0e920a2c6b685bf0fd202047dd8d59008a0e6c758917d1ac90a2e182854b2c3606d407d84d684fb021c13b827d2bda061a13ecd5f036a038c35e8d1104ee30bc0bf827d1ace17042e485c5047235b4148918f0d1635c42a783092c2e214c380876b1ac641040d8427d831206d407d86bd1a2210ec0c48d5f036a03ec35e8d11108e358414a89ef1ab235a47dc88810d1613142a68d71260259520dac27d2c9206d46b384290d5a0a2c2af86511ad90a2e0da8d6700f21af4688827d0516356cb2482770a76358c8c48d5d07ce1a2c3f38f432c290f9e29d8d630d5a0f9c6b58429036a359c03c86bd1a2209f4b2482770d76354c0f981fb1aaa35b405190851bde35c480d8fbb1ade429c2b246bb87ce35ac21481b51ace0a2c6ad827d0d7a34442e28d6d0c7a1f2442f86ba8a771ab40da853b1acd1ab61f38d6b085206d46b3807904fa0a2c6ad83050d7a3444b24808704ee1df46ae80a50d5a359402286291f921e543ce809f00223d0c43e88051ad209e42ac8387231203e46b18323071235c46a992ff030e1084b0e46ad8efa357405283e71ad610a40da8d6700f209f41458d5b060a1af4688964900d609dc3568f6d013e35a42ac918901f2358c1918d71113606d46b3809f1ad215641458d5b214e28743488d6e8efb10a413e828b1ab60c1435e8d112c9201ac04e8f6d0d5b1af4688827d05161f246ad4629808a57da1f3c429036a359c03c827d0516356c18286bd1a22592403582770aa60f9caa380f90646357404e86291eda49cc7bf868b21c23a646b2462987ce06d46b380790aa609dcaa380f90652358c29dc1fd2bae35b21f3c1b51ace0f9c29d961b1ad914ee2e2925c87cf09f41458d5b060a59241f38d69013e1af468884291ae206d46b385531fc50f9e6b88429036a359c13e828b1ab60c1435e8d112c920f9c6b1853b229213846b78629142617140fe8d6c8a7706d46b3868b09a20a2c0da8d6704fa35c41f38d630852356c18286bd1a225924aef8d530b8a35b40fe853b142635ba29dc3e71ac606d46b3842904fa59241458d5b060a577c6a985c108f6154c35e8d11185e1a841cd94e110de37521cdc08704ee06240c3839b1ac10f9e0da8d670aa610a403c86bd1a2209f41458d5b04ee462480d8d5d1ade13848a4868b07ce1f9c6b28f43008a13fe3ca90de885306d46b3807904fa0a2c6ad83050d7a3444b2482770a7610a43148def1ac646246ae84ff1ad61ab43be8d711d3215246b28d69008a452403f84e10f2a35bc7a186910fcd13fe27f8d6d04fa0a2c6ad83052c921af468884290c52358c0da8d6700f2150c29e8d711ad2029c842477d84ee06d46b380790d5a14ec13e828b1ab60c14b2486bd1a2210a43148d632312) (ReplayFast.packedGroup 6 0x358e2cd9116938b19cc45349058096122ca9580ac8e13195438489050dd11a7e1f3872321d514d67108e270712376a1d8c28d0d660ec411c8364872f0e5c3ae872f0e6227146b18329041235946b38d690826079c09680a30ac61a7c6b892b7210614dc29a8f911742046c1e484669ae315c4976469f872e1d744e28d631aca35a420981e7065208246b385631ae24adc8418f91078e1a7a6b8c7150eba1cbc3988719025a082419485630c563a041fc908323e6144c9a792ed0ba2046c0d08466872f0ca41048d651ace35a41cb8445038e34449674d6b8eee1da234fc34708cd0e5e19482091aca359c6b4841303ce04b42169487138a358c05187490d3e41cc86991df074e0e5c333949500aa0184160469f8e920ca41048d651ace35a421685f920e61a9434f83a90ba127168398d691ad635c4361841b0dee1b4c4e24d719c8e41ca6b5d0730652158c03c80770e8a41a26b4c329041235946b3903d088210340e181e70e9235a400e807500f2490c6b5922902d135ae1948209088235a481e874900ea0d6c03b83cd077127164e1843f138935a68398329041235946b38441038e4b3c81e8563081a079c1fc81c306b6028c33291e10dda35a42b8853900c62d54147823f1ad60f3468e4d6f8a7e465a6b6c1ed043135ae3a4835b0652158c1dc9477233a41a42df81690e621a7a6b4c749290247cc289917b2b024d3a6b3c1e32aa249326b2c60f0c2a4b3a6b1c2090652158c842918901464234aa889ad0c1e3e226b0c19920b5357e0cc90429abb065c9624d5b8eea103c8c64d59893e1a226abc6c50e6a3dca6aac07928e9354e2a496329a4f05840a792c09a3b0dec8c84d118eee478a065c5df10d621b442387db097e035c065821894e7152c31f84bf14e6177a5c0c41d084a2e02617c5510a252f762a3863f0c491b7e36f89d29787066482d8f2d20852eee09187ba974757dc29f924a968f078c02d81e0967b018402e81e49567438c4f74a51850a516a509c131268d282eb16935692370f34144843328ad23ae318864b0aa6173246ec3cd02fe1d241468e870772174438d872509aa5144468c089035d22f61e28f0091731cc4a37872880af1d141468f0f28ae05fca3b87270e361c942e785d120aa157c10484d501f2514418d808900ae0aea455c6ed05fa157490148a98c5e180244dc0930da60b12440c03905ba0c8c959486f87b2515242bc2d708160bf23f2c1610fc90ede1e383b690a7536c9c69103094e4ee2415d3711dd64d02407c4ab2549200e2079132877f103ca7f8061077d0f0e1a983c322411fe620c81e08fdb203c33c47eb8b3a13542e8405780c2015c0d647e986a60f0ca2d47e7882a097485447e584d20a2a3e4c40d07f91e662ba8ea28f132f3c3788bec8f07080c740477d8efa36ec0cd8d268efb06540c78d1c8e031ddc48d46bd8eea49249bd829f08bd1aee33593dc8d5b48ec5a346858b265642328c41506b2053c89a46278e6253622fac49d2ac5172638e910e8acb1bdc4a0453b882e43f226bc10b1e41130e093903a88ab05248b4442985ae1bb21d0c3a108aa110a211c03b0cda0b6c1f3c50b0dd90e9624b85b68733103447542cf84c24c6a140c41308c509fe3af949a84fb04348524277881e0efa0efcbbb17862f120dac05f16a905d6383855d0dd904de050840d017652aa06ac50521b9021e29391c4803305d46ad906f00320e1c0ba8d5b0d7a344409b8d5f06120c0c13e8d711aba359c0ef8e77255a1b0c359921f1ad100660ba8d5b0032354c35e8d111aae064409b81b501f6021c13b80d51abe0c0c1838d5d1ac608d47dd827f0f2a40146aa40d582ea356c09b80191aa606d406a8d5d2c46373a06ac0d51ac605d46ad80191aa61af46888d57032206d407d808704ee08d413f8d551c0e3e3206ac1b5023635ac0ba8d5b0032354c35e8d111aae064409b80d901aa03ec703807f0f2a3cdc92b427f87f245c4740860f162105d66b081370622358c1898d71036a037c7f48d6b060a357c00c8d530d7a34446ab819101f609fc6ac8fb90f3e21940ba962125f635b20bac1370032354c35e8d111aae06440da80fb04fe35647dc87951e9e03540ba427f826e0c141538d5e84fb04dc1838d63060635741848d71060a356caf58e84826f09f435e83a5036a047409b8d691aae0b3c6b380191aa634441408d5b07321e547a78f4304fe4524345960f114104de00c8d530d7a15242a381368733355c1408d5b0032354c35e8d1103220e940da811d07ce09f41678d6701f601fc1cc80051aca3a6434592bd29c10a0676f80191aa61af46888191074a357c1f381b501f6038c13b8fb90f2a1e747c388050846357496882811ac5108e3ce8805074a357c1f3827d059e359c0da80fb1d0a35c4b2588b3088e50cc6b143a587ce09f406b80191aa606d407d80e30d7a344413b811b1ea235ac6ab8d710a820e940c88d6d1ab63584b1092611ac50f9e13e838707ce356c06b80191aa606d407d86bd1a2237bc79943e7870e035c00c8d53036a03ec35e8d11257e35646ab81912c523ee21d2c2cf1ace1af468885410a8635b46b886b50fd50b3e00c8d530d7a14fc2a6854b1ad604de6b881371ad90a2e1aa950e8503089c7f7427d84fa0a2c6ad8281036a021c13b809d013e026c6ae8d691aaa08d41fc91711d02)))) (q (q (ReplayFast.packedGroup 6 0x261416b9596a47b239c4a2d2bd079a26f44a2807500e6279c0ac81a8928b25a403b8073128a0cac91e873724fa4b6415f86c30e9a22bc78292ca8977106425d52cb80ea01cc0d4813f1dce24ea93ed2bd07b2090449d89a512d201e403a9371101239fc2e6861d25ee289a91ed2bd07c62882467c8cf00f201d491e85cca4c7127c33e4a2b8da613d24a2c945259625a44d2807900ea173430e9237145525164b48737134a169407880ef00f201d403985cd24c6187496f862b035204fc0ab89450e9a1b0c27b84f524fa15d47498707223a510a4a2c8af115a3c1473f8ee725ee251296fc5d714094b6e03c807700e613dc15f857504c2510a798cf311f194b661ec92bca5970f8c95e415f82be4252964c9010de6278a95fc25d05754af695f92bd11cd4b160f88218a57f01d403986aca57b01d49da52b982ca105c2db872706fd4ac613282baa55b1b6c85552a58cae4f3a94fc4a30cf94a6e9298723222d4a3e3938e1f24ef0b6c2014bd380c64f5a50ac2d7223e1004392835b04123d9c87c43fb8e520fecaa745798af2285255fcabf0dea2f4a8aec5870dd13b8e0af83d51dc601cc03a81ac9dc7057c401915d0e4e16dc1ea8ee306b249dc39794fd142e1c94390872724ff1b9c37683232a9d49de1ab915ca2a71b5425187530ebe454a770c7411dc149ce397812f0b5e3be2938c76103c149963ae876508cd49765fc933917bd496e92e925f24b5498620c82fea4bb499425b525ba4ca12d26bec099013e35f22fbc5f70ab652023e4c7c91d0113162a684c4a4af102c1fe524d8e92174493187272489492e73e85b8a48f10945a85245a7ba53127b5c0710a9a3daa921c5ab14e505360a685b6891f16ac027848e9c3f168c70f523b9342167499d52398c2a1fe270fc5a1007538760f6905a8adb150c2b64e059c3e387434b8e04a453197c890d1211c0d4886214855d21f1487e1959492a43b197c9884edb96fa2f145e38ae51db62d62697c22906160b2a690cd231a5e07b4690521b8cda0b5437447ad832a1eb290aca7114ea29da8fdce770dd13d8e2058f62942f105450b506f83f20e24964906ea3f302949744f4181363d02870c107248e43828f8c0e101ea16120fac72f03e944ce20383fc9d5344cc75451ed80e60154aca51eb875a35c28f1c59b0b9d39967388e651c81477e33585110ddd454621e93ab22a1471e075850f0c06181484287230ddd46fe39186e6a36f45243a285cea35746ac0ee51b583ba079c3079486a3670104082819700fd46c62e984eea357486c0e65199813a0c0c7b6519785ae25028c6c7270b2e1664a0a853aa3071bcc3788aaaa2f71574900408d811a0aea11fc2d5047d359e6b3844c9dbb3b742f651758b2616ccac2957d22e311cc8944b5d95fe2d728b1d467007619b48f051598aba144a8a6c63323b53e6e2268f9b1f3104f60c1813ca2872d843788b6ea1c71d2487151358de22e1a899d12924c5448638290dca21f1384adb50fd817a12843cc50f18ba652042e850e38ba2530c192871e9e8b03a4a338f44a1a7094412f803aa19b042c1989559043d3d163a48f452ba91abe11c86af051a0d9256cc59322b12b26210841f15912b465688ad8a17b04149494f3f9e7e2d6a857c41d07d937166e2818d1bb1429e5fc85d917c9429632f86d7261d0a8615083bca1331b94394430d86220c347175095919e4912546ce7705220c9c4a04a8195022a32846c6f1180105762128ef4829b05340ae803a9f6307ac7d84d5d83d6357283ac0450dbd41be1889142a0cf07b4ae85065821a4b2a82bc72f2b753dc63698f70a09310448784abd8e6a2af2820c09d2b1140ee2a194f4a06b104c9904fc58c2a3f1274ec11b1d393a8e3bb8ea28c8b0f8c752452d8c8a14b2816c11b2131406e1ec94368cfb197c9d14233846619f280cd5af26d5401601f95688ccf1d1433350038aa245327fcc18f2141007e019801e9fe30264a9d4fef8b2655ea0e6c1ff03990df636b837c9fd31d249584fe780e6537a7f1c12120c93f662ad94989faf1034a554fd58b3652ca7e8c35f28e53f362a1940a9f8b1d84a52460d8c324d6a042c1071295009e0ce8084803f007c01345078c1a141a4e8c61313a13f0637386ed0ac24b9a7d9c4db20ad3be60308ef89f6303fc10c4f9f87c6473a7c6c1f32aad3e2e030803b232209c424d950c9efb01d4052822f0256018401d8587040a0fd435d901c9ef3017c23a852709693dce2a8952c9ec301642748e950a563f1c13084b5096211dc87d4f5987f203840719487269a04b45884f5784024622228c45108ae1da27a9c1931f3d1c7e38f92da9ea3058c0a892c09e6f184c2ba849f0a613cce36991749e5b35a478a4f0f83aa4a3a777c819071d3bae25285b69dc31b5c9fd428f851e08fa76fc7770c2a104c8b1870090a71b644294ec38c2a194a75fc13f2801356636c8d589d6f52b417f4ea38c2a19326f4ce171bd206446a74e9d8aae1612743c3bb030d3a16a59850f01f2389e31b86009c0f1bb43738def86461c1a3fac09d0fe937b632e938a9bb71744095943a9baf0b6c11f4dd58c3a444a6e8c6d72491373e6ff8ddd032235021f4ce2f07d238d26ddc2bb1ae30c941484d698b26449c2d98063096a00dc23c84730b96174410381a1030e43448f04d679dde0e3a6b2c351114d) (ReplayFast.packedGroup 6 0x7826abc3471aad007600e928ea12b00749395089803a492a843c01d23f1421600e924c9c3f007470f5045803a49120a6c01d0299404600e923aa01b00748b14ef9803a3be2800c01d23193ff600e90d29fcb00748e34f45803a3d127ebc01d22a13f0600e8fc09ea300747a84e85803a3a127abc01d1ead3b7e00e8ede9f1700747c548dd803a2372509c01d14253f5600e92c09eb70074a0e4d27803a349a02bc01d00ad3d2e00e951a9173007445c4137803a04da789c01d1eb506d600e81b49dc700748be4e91803a53f20ddc01d037539f600e93749ce70074a284e05803a440a5d4c01d1751377e00e93269aaf00747fe4d25803a5432635c01d2ad531a600e93b2867b007419e4c45803a5442429c01d10a52d5600e8fd6953f0074a534a27803a3f52510c01d16a9286e00e9494942b0074a4f426f803a09ba507c01d2111281600e945c93cf0074a374571803a15c24f1c01d28cd275e00e91e48aef00742bb49c3803a50524dec01d275526de00e93ac9367007496149a5803a4432306c01d0c19129e00e84a6930b00747f24969803a46224b0c01d233524ee00e8f129203007482248fb803a421247ac01d210d23b600e900c91cf0074800425b803a096a472c01d1d2103e600e80f88ae700742b9403b803a00ea46dc01d1cf9233e03c90f89197104c30d915a90cf2ef43bec6f3154515e605f82fc8acb112c163832b210114a65d284598de22ef2211c40b14290f9e16b939108510f56a488113069105be0b783f921d5072e2b1882c82df142c1f386eb0cca41ca078c01d1c3e541c01d40ed803a12d487581cb0845037e3948079803a404203bc01d285901d60598f6280e70b1c2b2406987ba1172016c497126d00ae083816e805300740b08a9e803b00a400e955501d900a691f801d803a00ac07683d5005200b40b483d3257900b6034802b137a03c4016801d00e60a9c03a896f097101d603994f101da03c430d845880e70f542944069805626f4076841301e20f54223807900ee01cc014801d257a0f4c15a8453078e0a9c0b484f301be4ebc30d8689254e15e4292845900d201d41c48c77182e3234021954880eb03b407892bd08a600741ea802b00520f4c0b489bd00e601e415a84f301be4ebc20992a70a4a186c22c8069088e31f46289291183d01a603c807700ea01cc0348c6b18ba31146348c0f18ca027c2a281050082065c0f78f4b0622317a06fc9bd00e601e407892bd056a13cc00e83d5005600a407683d302d20d0406f857511d915e607880ed068223d2294c07500e61df4473402b8c3242c430c872f01da03c422c89bd093a128c30c80f101da0d0403b8073003a00ac29482710582139c46d90948a5303c40768341003a037c0608619082605940f343d581da01d403993b082bf0f5488d40f190ce03c4076807700e60f7416140f190ce232c2bc815f11ca037ca78807900e613d403b82bf01e2160c015849f0a52233a472c0ed01be00a400e857511ca05a496d88ed818252da472c07900e613d403b82bf00561cbc2518611119f270ca8b486781da01d403993b10d8615e40af8a211196139c46780ed0eee3a8c140861d083622fc56c886711d9232e51080ed0826057c46589a50e5e18646b59224919703b407880df0a7616122bcc8fb0af11e363bb84668af3232c07683d302be15e491284e7257115e603980ed07a601dc15d826512c215e44728a0482bf057c3c688fb81da0f4c4db415f8f1a28840af80ed00f201cc50284f711f63b8c2ee88e691f71b6407683d312c228142eb92c891cb175c4f348cb81da01dc03983d305851e3649d8a2102be1e34076807700ea01cc4b483c726ae0b0c15d842d0db21b4c1208a0f130a286c1a78d568f1b28840af807900e613dc36c807300f213c439b89b3115e3c141a688fb093a232c3c684ba91970d34076807700e60074015827105760f7447293731202176c46548fb8e6e26cc4578f05288a18644eb88fb141d275e39789c381da3aec46748fba6e61bc447d48e593c6500c47249b380f201cc3a686c309ed057e4d9815f0c2203b446dc7770ca5057e4e189b302be28142ee88da936f14ec07649b393862694076853b136e270a4d2c0ed13660f742ed88da8a771ddc209846682bf057c94e422182ca14ec39385b68437059429d87270b69031e11080c704352586076807700e60d0495f49458c1644e227fcf4309fd244e29f84be91eb258437988f481df097429d40ed81da03bc4de86d3143503bea7780ee8b5b09944b740ef943603b62d680ed079e4af2076c9d7128a16b4077868b01e21c1c95e891307b603b2489c07900ee3812076c0ef01da110c34580f10e0e269403c8a27127625a439c834d0842359c348891293af2514077868b01e21c1c03c807700ea01cc91e81931bbe067469686931a4916b62d68a20928b16b451086db1379244e3498e728b5b16b44a2807900e6239c4de8a0f0db213d425188678bb6279a2d6d2bd00f201cc77d88af116e208441c923d0b5a49f41e089bd12d213d415a82af134a1bcc48992ab082a4da44c245ad8de23bec45788671e0a4b2c24389bd127616b44eb849d13cd16b60a185aca59726f403c807309e2275c2ba88cea4fb1b1432b8efb115e222424386790de6090445b8839115e208495e89a5078225a4489841526d2)) (q (ReplayFast.packedGroup 6 0x1b1459f49b388220d044d944a18e8a1344aa386c3281a4f2c24884a1007605e480852f395ea4ba62eb8aeea5cf06c409581aea5cb0d3458352df860a547a96dc2011ecd4b662688c6aa597070c01d50e5a5aa43940df82d901f14b2673b82f68393072496486030e4e525a964c1c90c094b0e0bc930894db2a2453652c18c323bb43a284d10b26376c89352bfa51e098c129927ca57b10344de941aa53b1674a1d52918e4e0d64a1d4b2d966e175c596528f882e42ec1c2816113cd49f620b802913ce0dfa939c3dd113502de3a580b6843718640b294a1043616d42cc825aa4bb1bd451b486f84ca21ba926c7330edd492e40488151d9d491624d8a04a47f1064880523d80ba01840f3439d858a0e7415f523b8b3e45b2912c6c32125481637a8ba4a3f31bd45765151970e1bd454a4ed18c2a1ddc7684b65a2a2471a468d1e311a129be5b28be294c729bc5ef85dd14c5478e3a4872d2a8e1b0c32f90f72126466c987938d238e3a44771847706b649fa8e3c26704aa00ea098c1311741414e07180f70b05113e2279052a36f024c1e682c4a3371cb432f945e979b1bd45e6517daa8e1b0c2538e050d010536251814c82f70f2421a817b076545b63a494c8a2a311cc3404663840240520a6c6c3297a551c34087230cc6053289ec4990d0126963448499134944e63308ea8a22b04fc9184a6d94da175c530510d8926281285fc6090ed14006209939e9c4f166c7134f5b847a1baa21cc72f0e51059e21b843901f1054e0b381529d8f00a40f34e73aaf216d24afc20901f123463a5895f11a2077c362874b1ce61b14a208b649ce72f8c83f8ec691bb124c01d48d191a223741468f5b1ce6294a468d0011eb6234489c5001aa8e3d6c89c8057879a015a763c6f11d8d2d262ed8a7892bf2d243a5895f03be551c30a944114e2176c5f090b1224e3fbc24981512019293e2ed8a7092bf1d2c5a4895f1eb6293c1468e739ce6176c5d54e738d86199caa3872f0b2626647f78f511ce53d6e361866512c1257e0bf88dd12be077a46ed54711b93d2e85f84f482a7054c01d4f27878e0d1c22e4d279f2645b47d14bc1878e3b7a5a4cbf5169217745384b498bae3bb45f049c58c32551c36189c491a30f2414687472a8e1b0c0bf88d11e952c6e0a89088938b25847a89126938710b41e3936c92c30a349e14869938653fa26bc40b29cd02de33884d7080e02dcaa381df0a52219c1a089c48c470f4ca4583551d96094c13187311a4e284c9c5442f8b3a3d6a05bc867163a2f1c5a488af1e0a135c3388529016e188c57240b785ae02dc203835521ca2a5c20d842f12c210fc282886895d304fc2db49c585ae4aac46b86650dda02dc12f87030a12283c63449b387ba1e32311c34d06d60904a8444d7963a19c400f8bc7177a2f044e284d703be2b945be834d0842188c5d892e50b2a18744959233032643ec529462388421cbc5748bb50b263bb44cc8fef0e8a05449098ddb09aa26ca26bcbbd178e2c743388b1b16fa3e644568e7f0e6e10849a092f70a9e26fc4dd8bb10c461bcc3c78f9b0612135a4e2cbc1177a2f1c58e8671138a2eaca12933896373e645be88ad1cfe071c307801f081a4bdc30e9115168e00724e2c9c503be2b945be86f3154614a405f8b1a938b2ec47cc88af0e6e2eac572858b069a2714557418b83164e925e0c671003e4004338835527ca43723f2c3550fca447c0e188ce977f0caca154b1b91ae215c37b824110552ba630f834d29a622fc8a888c28c2318443264ae38c56478a309c6130ca52a9e8db85cc925b1064460c0bf0c36078a338c6711789202e2128e7f1eee3bd430e83ed036624b2357c6111d7519c6338880b03be1abc46084130c321ddc3a28edf03ea35a2357c80b03be44f433886af11833bb489c46afaa8e1b0c77686190e5e0f942c98745224e3fbc56c953502a2376c7a890950d5e4432405c6710c3244f4405841316b22a9c58e8bc7084a2b94460933d0de606cc09f8aa303ca02fc2944aa7882618645e08b1b15c610944608ebf2679202e3388619227a2bfc5de8b49115e22b47828821102a2d6458e873706a20fb41f58391071e06cc185880b131e22fc2a78ae516fa2efc3c78f9502163c9a405c73715d2202c379813f0ff22a9a89ec671204756d48004fdb8682548c98e4e5da2fa02fc72e42818eee0a02338cbc5175619c4294913d267119c68cd8b1d177a3f6c5728bb10b1619c433a90229fb7466c5ac8bc7163a109429488670c36106405f8ae51fb623028cdcbc51756105c8cd85db2672471c5294ea38c563a8a8f2c3d32036285c12e834102c20b1481a8094a38f055c31590cb21b63a7c3254edf935a3b7c7514b8182ae2e028cdd19b178a105c5d590dd0bae055c5c0925ca3370f645e290dda9aa2eaa5c0c61503c207340d54b498e9a3e6439b8b2096171c0c38280f895ff2bfc5858aff17022d225aec703240a156486e4aff96ba107457f8b20a31b0cec1a180f8a313038c1938095057d397e0df833c9cbb18640f34da99b52397428c85171b49397672e851f1b4d36a66d48e690a36397a8bec6190b6a16ec2cb90130969458e773915b827e45a28a8cf050cea0daa89cca530bba2ed22bcc4190af14436160910d0579446e95482baa21b045c04a5103a9120782800c61902ca40042da50d38402) (q (ReplayFast.packedGroup 6 0x53c0c38077099613dc47385cc88bf06fc22f450784de098c129833f029e46941498a2512020aac3338f388a071d7caa84467a3062afa22fc43125a9111656183d78de62ffa137c07707a62774a7f8a2504de022c9b643bf85ba4eba137c07707a62774a7f8357081e0e1413782c505761b4c73b829102c20c9c1ac8f1a84df01dc1e989dd144a3ad41ab928f067e0d0413786d3099a1ae427a84f70922155c8dd43178de629c2137c2dd0e4a4eba135cb410e99055e9b6807682a7468404a8055070901de1e98153081e1cc40ab94ff077e0d4c3a482970fd20ee404a818304a6037403b866b2089055e0a9840f144a4afc01c803704d62d5c0ab945520360ac4154829708ce1174333875f0b0e07847ba94872042477a135ca25257e009401b8153081e483404a80e301c20d1c233845d0ebe11140f18623038e3d6403c93ae84d3126c343425b816e2f120a9c40f0e62054c30a8d6a82a7054c1e98abb29fe476452a924905560f5a0a9c3d31dbe0f4c207815304b609ac32891411b462394a2a90bb251e11cc390943a84b728940a9901b04b6054a12bd28f04ae09a493e425b87a6103c95f825d22be0d048f28039006e1674390845e82a7054c9f188cd07a6054c1378025006e103c472825b08ba119c18b875f0a0646d486981e1088a521c07185070181140e01c81570a0635c4958425b919a0f4c0a9826f004a00dc20788e50cc2096c504815728aa069c5cd91aa94130f4c281833f04ca502a330c153225623341e9815304de1984207815705563c6439092911aaa1a1a281c0370e8a4e0a0a9c50307a6103c0a993e106fe05941eb8a54862f0c5c22e46ef8e621b7421792be82a74efc1e981531ab60d6439087270a0623341e992bf07ae50ec26a86dc88bf117c15d943b0d521b720a9c35706aa1c94390872707a6103c39892b902a649fa281c6ef1412140c1e993e10556356e7538a548a0723343778a0906ee0d541ac872107a6103c19f83470556098c3aa8a55034e05f48d580f91736140c30d947c94130f4c207861902ca4ae494e880f1736079a377c3d32176233450494551d6a4a3c52a8357291e1c94723833f1ab6134c23d87070ddd356e1e990bb0e42103c50494551d6a0e1452a87271ab6407c2ea820922cd48ee01b923aa2cf459c1eb541b9db25002a0ac2090889459e8b38d5aa7d344a426c93e90b9d502e4ee82c106ae0a426e2c7270e42172a6aad29d1aa936f66e28197032236f2a01c65f1f8150063329325a64a10bc01d5209a292482488e53fba402381a82bc66520ad4fa607a901ca7cb00dc25b53df835648329ebd4ff1d6a11128dac27f236a118a407d5b502ca203a9dfc157277d16162a98584831b063469653cf91b616da9e5d1a30dd9054e94e80a708ea054a9e1c72124fd054e4f38152a773185c29b53b5814e142411053b3832a3772733d3b30d221a4c73353b39c721a3c721445f8eea391c22f53af82ea1ba28f8c32305b93ce678d8e9b02ea19ac7594f1b8dd21bac053807887af103c1eb877508cd36ee07f8f38862f3dd48f88f1b0b09093e18b824e843f041410f445f9b76117a407c497101d22ae11288ab25b9054e0a9837e9eeb03dc7ba5339a6722eaa9d6c74902fe2b8a9d5c60f22014e9670293a393c647828eec4af02c62512446c88d0e992cce0ac91dc964f2ccc593539f8e961de29c8c593126d3cf620c872d0c1e3cf29bdcb5526f600ea19cc79d100a0ce212dcec504b626929c5d1c72635477630a841903ce02e48b490fb23ba44b2407c80f06fd4e260f88f3a8a0f1264283538389aa50ea9bdc1c321a63f5a89ccfd31442516236cc2cf04c20bdc73b91390db20af29bac46b17454dce2579244a6db1c8494884cb13cd4af673b82baa27b04340c5513985ee0bfc73b952293b703f44ed480f8e4e203a1c0c6d90701101620292bc9adf197489c46239a86188a3f2cd430fc9258636989608adb043c2b6439b8a820e6a552c10d15490876086821c8dab04146b745af8eee3b0a10dd5b5043504c62d7813087cf102c1f345c98daa1722824c77520913b16330913c9afb026c6be43a58b2e0e92455c3051d891af645586e887970f2c35e536b8a7a571a3c3c06f0f0d3fa601b8fe89e5b1d0479652d78a9a4b5a73ec0a11cf9276e02589da90ff07dc43f4e858b363a129adc045156541f602190ce97bb07c45ee4bbb83362eea505c3c7141539d6085960884fb07c413e439b83e20e6a188c3112bbd2dc60858b70954b14fc83e421d83e2087200dc09f00351eee0cd87ba953b2a745524c699cea31a2137c26f251d2de6205935a948b2de42ed8a448f3312443cc535b952e4e0a9abc4d529514d1e03184b8a6771d1426885932875396e3948fa70b5e535a53fca7f1cb5019e05d8066a5fb1d2c53686f3145d282620b8a08a53b098c0318384a16700dc26a929c988b1354948480f86ae054c40789e691bb1b4cad384f284430f644f38c4481df03bc11090b306ae129446e44a1a7e6128497e85d72b593116622803500ed45be3b082f6870309948b783d90702052c429532798021b14603532187a63b7a8b7c72506ae0d6425393de97370bd48b74a75972a1b145cd480394ea29c20adc26302b6200a44dc3d90682097444d53118eee2742980cb350bae2ca297ecbf50d8a2fda59fc8d11672) (ReplayFast.packedGroup 6 0x350c019814b06f605840a7802900f20d5a1b9c03307b60d642048d4304b6052c398881106b20d542048d4304b6052c01983db0e620dec0b0814f00f20d5c1b980288707200c2ed888a86e7141c3bc91fd08cd0d661aa814b04ba0b5c955833b16f10d5e6eb82db05060de211fc6f31589055e05f87988117022c0ce81931a51022e69a81951ba5019e019825b047e105c033825d07060f6440740678e62019c129803306e63b64131940080cf279c11f825b0cca119c20b838306b20d5c30d8b012752055c01d808b00cd279e398814b00660f6c12d823f082e350c408c28b04a6098c233861b23fa4dec23f8778901f1c84268929086f30ff422183fd0402100a11fc37900660dd41bd823f0e620584a0d437986f2119a377ce2d1aa237ac93a8e1886f3053c0b0803306f2096c1ed814b0e62186c3b48ed90ef211fc01482870d731b4c96c46278de62ac212dc03307b6096a311d14920561b9a2c3c41505fd055e1ab8725082e4ea427b850b02ad08fe3328287047d06366de818d1a3d055e20b901302ad00ce20b8032870b2fd41c0c6f315710df6336837c86ff4d7429b437d8b0e01e2110d4910575054e0f0862303cd00ce0198eb504ca0df40a9835522be350c28392be82a700cc75a837d04ca473c12d403386fa24641c08221217609948af837d0a0e088485d826306fe053c019814b04ca457c21e81530dde077c53f43778c5603c2110c7252b464afc01287210e4e0df430a862706ee51541c287270e421c94ad18221257d0dde1bb825d02af0d640f3815703c2188e06080e11d01141e233847f892214242ba95d28703551c95f41538e62054c6a1835508fd054e0a990bb04c6094c1be8615070200cc0508a1487031cc4a0041538e8a0df4393862717020df43a287270c4e188c1ab814b07024afc28380dd09a2054cad5918f240d189e30a94cd219618ac95f847b0b95188e1be8b810c460e0490392be8c471c9c3a2837d0d4a188c31585ca8c472e041ac87270e8a50ea283c727257e20442e8447d838e183c2d085110c0911e607b935886fb0df475a82651a860d5495f915f08f24acc233447986fa350c1aa915f29163ad4132814b0e62141c437847907fe439423e81cf0aae1ae2283cea506fa522c1aa814b0e621de423e847906aa1cc46a1847fa57e19ac75a826304a64c9223ed3f107fd11e6810832926b10df61be92bf1096186c283437d86fa4acc1be847d08f211fc373447d86fa19ac373847d215611f423a84cd0db614a2277c6d1265911f623a84cd0a1a19c423e84ef09ea04642c1447d88ea1334338814b0ef2143423e825d142e189c0ed82ff056e46ec278447d88ea1334233437d86fa11e423e861b10964afc2398b3688fb11f495f85079262141a23ec37d08fa11fc23c85611d4a381a266c2650be511f6266901b0e620df423c847f08fa4f0c8b044cd86fa11fc31184c9899a1322311c37d08e64ae452a4479814e11ec95f437d93ce188c512837d166e4a744078479257e12dc4f693fc88f300e401b8479092213dc12e91391d3a12ea59bc61b299e513458fd2bf161b19ac580c88113b928960a586230ef23a2a4f3c623014e142495f490b96da2e4c20e8b3690df038c07287068c47188c80d886f08cd188e311890b22bd188e48586232175242e3909290919b1cec3b78eef1189132623d84c91c0d226e3788bd6911756b45f2478d96ce2c3420f84211601161e05280e91411141e485888a89ef1bb48f886e6885f17cc510927e862f0c5c51b440fa64e30221e9ca5d0de229c21e1c6f116490e063908c448443376c23d84d309aa381a0abc35513ce22040ab415f81e603841a441578e4a27744f3414b87a6103c0a5815700ee057c04981af262226cc3c6833f040a188c9eb414b82ae2d5c0a5415b97a2175c5e5414b82ae103c1e982211e02052c854825306a61f9c0ad80770e620f0c48d858715763552110c42f02ae01dc512838107a6103c1c28a1702b6088428393b508cd10be44d837702ae056c2078a25044200dc03b8731085e132c12e815702b6103c51282210cd600e403b80930a0e4ed423a84f709e1226e03b81570126103c1e988cd0682226c96482ba919b289476587210e4e055c0ad840f044219ac01c807701261cc493f93b508f611d427a84f10da613de82983be84ef067470a4157a642055a137c6f31671055e20783d309ee0dfc137825d04ee2334131815690d33f7c19294150ba913de27b826f07a621a4216845d05262c7a6aaca09157f568c822486980ee09bc129826309ee053c4348433157609742c38a090b0e10cc9d74abb8cca2582434c4f70e92053c137837704c609741e983b505320a5c7448289051a21a407587071e3528263358f1b1d661c1a434c25300ee1cc44348ee31e95277628486ec9203234422248e7a0fe119a283c66b0a0d13de137825d119a094c0148263142613dc47385112869239e27b826f04ba23341bb8253005219ac0a7845f030e103c03b84cb0b9a3e247ec86e68a0f1b9c3768323279513de1378263144a094c0a7807911ce13dc12e83d308ba3dd428348e78e6209bc131825306ee2894a0048e5985e46c23f4d0a714ed1ae685b84668ccf143c86a466197ae1bc45ff465189122f92311c26508cd141e810915c89ef289413782a905560cfc480850708be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x375a408c593093645b4257c4af09364e92134d57d2b0a05fc8948d6f04d11b6630c816303cd1af630c90008c631b3cab2428f86ba0a3a266d32500761c9c26a85d488af05fc0d54405803a197c20285f3093612bc47f93a282a7104c0a9440584fe197c2f9801d0e9625bc98d83c70c4629540bf95830b9a166ca6185f7259e44721ccc3c92a410d463a493bb225d09fe3968ed080e704fc4cc401d803a25bc58e401d803a17cc03988ff0cbe106413f87670db101a63bc90c0803b1d2c01980730cfe09fc32f85f308321af4163801d0fce01a44b78adf069a1cdc3a688af10422bfc1f5882e80d301cc33f827f0cbe17cc20c86bd05a20d044b7931d059e451488e87071eea01a4512427f80e6007413f874b1e7909fe03988ff067901ce13f801d0e6e1f9c3a587790e9a0d4430c839900e649a41bac13f224d0d464b7933884ff17cc32f827f06a225bc98d8a1527f624841ba80f701ca03d49d393bd269a471430c955086a309fc00e85f30cbe23fc4b7931b27f603dc9d782db26e64ce213fc7e704fe0d4439b874d099a22b21a8d31b12de104c32f85f31d9a4ef41df80e301ee0cfc914808708ea535c8da427f8e5a104c916860f0be623fc0e3847d17a626f420288a92836113c22b8a8d2aa252fc15d401d803a1cb430a873700661f9c2f9865f0cfe3aec3a688ad102a09fc4b7931b27f6188c57f8351069a18c499946d9a62a49121a8caff15aa0d44318933084ff1f9c39b801d0c2a1d3445b88390e5a106475d8ad305a2226c2f988ff00661d2c4b7827f1d9a212c1f286d9148a2efc408484b8c2a26dc0aa837684ff4774922401d8e5a3b4432f85f321ee0074019874b04fe25bc98d8a1527f60dd407b80e5277a0d2477683e5223509fe3968ed10cbe17cc00e840d131e25bc98d8ecd27f603dc0728349238a17cc4b7865f2636188c9fd8a150c2a18c442585cd03ce067c0d082ba803b1cb447f85f3003a1cdc3f3874d115e3c140398ee7027e44fc13f40738fce1cdc3a688af104200cc57e807315ad26de30a8b111d09263e2f984af093623fc4de8a051153197c6eb931b142909fe39688ff0be6007432f861512de4c6c9de83bf01c603dc91491c504fe07742fd864c80e7263c0399576803b3b4430a840d038e11f45e989b7003a22a47eb4a579dda294a19ece27206a183c20c86671d0a0cf416882f6949f47e453e4a259d9a197c311884a942f05f49d84a158cbe39dc5468283275d212e32f93fb01ea061c42585cd0ac644724f6c40b05ae1af24b3c30708924332405c20301f113362668415101624c65ec86f5158924869fd837501ee08ec9d7490b91d64fea44dc2d515a5212e9fd954b01ea5182408cbaf0bb6295a407c777217d1f2e81c87ca8fcf1b0c87b42dd9282447416e80f7240113362668a8a8ecf0b5435e46ef888a1a7e1c2825b0bae2f82328cfed1ede34ba2d9c5c509e116b628280f88b0f01745cd456b97961bd455844cd8dea2d821a8c73706a2248220aca850dea2c92204c6f117950fb63788b6087b7053c56143d98dea29721e0c4ad0d0d0e0e8a685728703128c9834375877e03dc9fd4373850a0a241df43598ca22f5a1abc3751cb5083637486eb0cd6144a019c20d0fce00ca132c03b142604ac2e74263a23e073c42b420d841a099401983c104c50d4e92e8a5c84c70d4c85d425d80f22c0401d408d811a03e2129c4eb0b6508360198353041a1cc412e8d431d6a094c1318abf0cd64afa12ec20d04ba119a145c5631c0d097620b861b10962c7a12dc3810de6175c558421b96de1bcc54542118bba2fda106c3c1006505b60b68a948297242c5818ac681df19949b140678de21bcc554403380ce00cc1ed85ad178a019c2d68bc7029600cc1ed80670ece2d0413290f70d861d3445b8839115e208407785ad099a197c31182b9056a23fc1ec8b7d042210fc45f86f70a9e250488e82c708ea105c10d8a6f228a1bec2c38f9b089607c4085820d277a12cc1df8ec727b25344079860f22fd083620b8211087a1454745861b0a461de40f1863b0366522437791371a56261c2b5416183261132077c067099a099401983db06b20a2c0778ac302c212640a7c6f517ad03be033803307b203bc53c821b0bb62f9a077c14b00ce13342d682650516102432f835506ae1d9c5a090f70d861d345be88ad1cfe0d640778161093211d488e86f70dea4d0459240ef80c62a149a086f7223a053c510406780ce096c106825d082a24c4077420d80ce239c12d416d8de62e52033c37300ce052c01983db07b2203c1068c0518122c3c39c82df14ee2ffc50f8a23173a2d0c5f28b730cae0d4444d8383102e20d446194eb072211342258b09062605b408586f91e410e0e4108d652aee0fb42c582c703661a7c5f8420d901e105412e803307b60dcc033814b16820834207874d115e22dc410883916ea2e7c9b48b44841b019c5a0880f06e600cc1ed83d9029629bc408838304221d3445788b7104220e41064211883e1084583420d882a097416f83d9087e1be437d89ed26d23e8ca3d896712d62904108820d1e4127b61ec89e796c6176c521481194ea2c4c5a88b89172a1d344c7842506a2195c45686f7117e1c4c89a861d0b164a6c5c7480f80660f6c222803307b2141c3ccc6f3146e176c5584507949e2f820b0c3550812) (ReplayFast.packedGroup 6 0x2e8a1e5c35b085a101c1e54baf975e184a692c61902c62f4c2db4bbf868211125d7c1631dd513261a080c0890b1324284848497371424a264b67805a281425581630b7512d682f84b50b6d2cce2098d1e965b0d6ca74471fa48248ec9ea841914a205fc3958b2d16661c9c2ce871f208a0a7c7fe8b66966705fc59691132b0645241454b2d8cd63aa2590d1170a160a2a581c06104e12a1e2828f5a94a30d74528482f86b620ba4ffd5a10691263e16a80f0827b167c09e490f8e9248ec9f6859d00750a5eabe95850abe4b34a2b82972a411b6605c86d890070adc15884ba8733024c1cc47999e8a132c871476784a23a444ff8ffc8c5b10b49704613a21a349225bc5090922574a23fc40d0c36200a12dcf051042249a11fc4b72995088612d866f04422c0c110825b0cde08fc5cd80331fa60f5605f84190c3645a46aa81e2847f096c4878221083219bc68f9169029201e45cd8766844335ac83f82208473186c05d931884431e64337825b173619bc05b853b04b6184c3b089590c96347c316875d0066186c337847f0126088411c8079007608fc11782af158e1ba48848527207a078c6348782847f096c29d83d50d8608fa1eac6130ec2347c23f89590c36192c3168093047200ec03c91091dca157c1ea81e304063a04799898e87ab0f5429382bf050e0a2a11fc25b0c261d8468f847f12b2186c325862d012608e401d80790da60a2c282898f047e13c4293878303c508fe12d864b0c262a1c3a688ad1cfe1d7430e94bb0dd21bdc3b6823e847305246eb81a9039a0782110c093035e4b9c2e385bf00f200ec7998a8d238208e411093ae96072c0c0168419006634f48b48d5b02a228147fe8b1b85aa15e2581d3f316651d9e20c8fd328b244e42858766958f09c4117903693673aac37386ed016a421a317c1c3080518b6285862d0c5e3aac05a80f922421c8c03c81c521d5263e03c8d2920422db240ec14925850a2e14586e684b719bc05b825b1aa11286284803a84b719bc019825b094202da12dc25b131e10644be866f158e02dc016861b093a20742fa89b302c615e416a88da958f096c53149b384a2097c58d8ffc93433e94802498f9ade1e6412dc66f04b6263c0ac93f3158d263e4c787331641263e3a688af1e0a4bcc8b1930084b73bb412d41cb881a2f5c39181ca9007347c6eb8d288a7700cc10840f18c1e4c4c07842818a12124433593e6842308444c78baf28961c6430a84130cde02dc4d98341050214ec59689a1171508465d7898f0d8a19bc05b82112a8e1b0c1a0890b07ba024c128825f035e4b9c22e82c300f235c47ef8f330852400c7b14211960608444014bafa3062efc5d74deb817e4c7430d841329592ebe5d7866f016e354683f8a62975f19bc5d78d5126ce350a6a8c66f016e4fcc12d4d438c3602fcaa883411a8635426ebc1c3029207826dec61b08264a9caa88149290d368e28285572ba52f462ab86e6931f263c5e88d6fa0fe35ae33780b69a5734ac04a4d5b82c6501a6aac12d17412c8639b8b2097a3263c5e880bf0c3655446aa8f91068242026aac98f17a202fc30d8d50929f253c7b14d5188260d0498e845d07ba52b26a1cf91210134ae08c8f0c9a534acc37482db0075347e0aa9406988b104c392949d0cda19ac09b8b55188a018c95345318a6e14c4276920c988b19b433587250c3644cc09b86e50a6d2f5e28594348b5b1ba437382d90b59072e30d850b24a64bc40e381c903952f4612d898f177f19bc5d7c5af173715d405b4b93a88e283a493cec11d7e249a4c7ca151f3222bc20991830682208433783c30af62abc12092ab131e0bda5b6cb6d16a92cb67d592b503c12c86596907f16411d9e12887669703121c33c4a458fba35b205ec40b05ae4aac42b89dd014202f44de8c6908f229125bcc857168202f44de4b7585ae0de25b6c2db18d12a1e3998737150d2d9e05e82fe96c71bcc53e4a878de62a1a485c3dd01260d0420882f724e64af22f4d57f121617a20b7c50b08520f9c391816e931f0b1c4c7470585ae235c382837896af0d3c9724ae386c22b8a5a2c35b168353a478192aa966f17942e94b1f858e2d2a584c8171e0a19d49b84b0394c6164c4d0933b026a415a580c57b15ed2bfe0498afe931f263c50a4aff82321602571c66d1bad19a647f9402851f19a414749dd8cd62772016c597005917262e49152876300cc1d84ad58066563a20bc4171d8d2b1e20c8e5c95530c748c44a8d806640c253fc10d1f092716236936a8703271496040f1870203c20b7c16f25e129d607b922894df03947f24a45822639f2512c1e7025a521a50ac6f117b126de41090628d5f1cbc357498f878655dc8a1494f85ae0f9c89d84d70aba397a490c2d721f22a5c58593ae8af71bc45764405aace12fa047c57b011e04721c0c0a3014e180a152d31b035b25bc0d688a9003906b63a5838114aa1d2c87b85f30cbe10141c08779003a06b420c867f15a648fc9d582d127f63c5c1e69457053e498415281db036106b600e817f0e9243dc1e685f30cbe1cb4490835b28ee396c15281ac87030074454838112de43721c0c65f003a0e042f94921a77a3b341e68373077e03dca488e0705760224510490b8dee253a1c0c74902fe2b8c4854269870209a2454c8ff0be6226e8cd84ae90971bd4551482f850a)) (q (ReplayFast.packedGroup 6 0x10b48b5936f19f256c416d82d913860f1c22c81c31e4e1174230875d0ebe06fc07c8529085a0f1c22e803306b633e41e593c7225e0a5ca9e829f052635347158277147114a62d68e2d11da14a22d6c6c30b5a424c0ef8ec91b5246a402984cf09e516b68e281e700c601e455f45298aa64cdc3734459878e10b422e83c708b20a7c14b4459a6de070c8b582db06b656c40df8d570a1a00ec2ac82d9068e3c4c20386e308b21ddc37285ad0f66182c3af842d079643dc294805f00b247bc0f34529a78e4784294460b88b21d7c8b582db19f24dbc20381c31d22182c155923d21262c7a305c3c7085a1172294c8e514a9116620383c7085a11821bac3150a9e3f2c3b586fe85a70a2c2ff42978e9218b2015c121005501dea0380bb026214da02bc20912d1007600e86c300ae2f1446880b721ee09043968b1d137e26ec03b863b1da22df414b8bab0bb62f1c210803304c22b94551834d10564fe482e880d0a9e0c240f8832f1e750a5e00e8057178a234405b86c3297a43dc849806513820a5a03bcbb500ae2f1499c8057178a177452b401d978e015c5e2801d16fa01dc1698459016d0b4e1ba8ba5003a2df403b8ae500ae2f147cc88af1e0a0b4c1208f9316b219fc4254375803a2df403b8ae500ae2f147cc88af1e0a0b4c1208f9316b21cb430d8d11176a22bc7828f9316b2015c5e2865f03962ec49a185e885a700745be807715ca104c02b8bc51f3222bc4108f0513820a9430d82d316b24cf409f92811756176c52981e1124e06cc20d842521e62c7416383c72a0210d419f860a85a700745be865f0e5a015c5e282a50c3634448929338803b015c5e289c106ea007420d8421083e2c745ac835b081a0ff44e681c305a60a942da82db0a5116d625685f28a5338145db8b5485a7106c20f8b59081a108458e835b07fa08bc4e082670e5a197c822401d86ea0b4c31d844700ae2f147cc88b7107226fc4e089bb087e22fc7cd844b0dee0c242a781f102163cec0c4865f128200cc1638edb1d760b6c2ed8bab27262664342801d02a23e2a1bac057178a02dc019845885a7015c2238779176a2f147cc88af1e0a0b4c0198ae506ea0dac1b88f930e220d2c09f8b59081a48c488c8bb086eb111c02b8bc51f3222dc41c8241054a4e6c5ac8edb1f460b1c170857915450b4e02b8bb5178a02dc22c91d90bba294a167cee91d81015e5ad889b176a015c52985b516fa084c294871f0c2e0b3c5de89c106ea2dfc5ac8241048e2a8c2bc82d316cd1c7e5d5889b176a015c2ec8a528b6b232c2944057859e14a44338057163a2f1c3ad803307c625943228ae5215616d41a688031e2224aa02bc2cf177a27041e88eb700ae1bc43be871f17493ade3a1914a96ff2f1c44d8bb50eb6113440688330e1a0d3c73f8b590ee2187430f8ecc91370b3c44d49258da244a244dd4dd10cd14a616785288eb70b3c4338bc70eb62c742108b7e8eb7106c3ad8b59059e2ef4596877c8eb72f1c20f8efd16f90b3e1678ee114a51d5639f93a08b6b18745e3875f0ee62ed430f8bb10e82166c2e591490bfd0b3e5ad875b176a0b3c4e0889b1d7d0b3e3ad8bb51d6e2f1c58e8755059e10845be877512490b3e1a682cf1e2a164c5be875f0b6a04fc9fb4755963a2f1c3ad8bb51d6e2eac0a187411d8e2df436b87549d9b44445d84ecb8e760e3ca278ef49d8f0d3421093f68eb73adc36b875a86eb2f1c1a7841f04264fdc0a18bab0c320dd275fc5d917553ade75b90a515453aee37b91969d6f3adc1f18a529d6f3adc5d585d9176a1b5ca8a4eb78d0a48125e4c5930e824ffca10849b27d2376a5bfc41b20922df21bac37527e92d6e0198ae488b323445e387330e9a22bc5de8ae50de62a8c22c8ba516b609048ad86c096b702fc3a5857910ae0b1c98e8eda92df0d04130896e84db2f245bf841f16b5096613682590075286e50d81869d6b01c404f85451ed93ace182927a9d6304ac7d38ef89d53079c0f1812d21d934e60c981951a712f5e59e8b1f845e00cc13849b3a23e1c9421447098e1e2c7c38441c9881a183c2858bd725e2072438c87230c8e26ca4c0d06d14ea468a24fc49f0cbe26047038da322393a8e7518a629d4f16fc2e38eb09d1701748de86468bd322bc45688751cfe17a273ec2990be5252e020894a9cbf3d3c423854b28ca4a62701c04500fe49540828e029cbb0b4417e4e5b80424f92723d1f50a250d5e39883569c5b155c3834e1984c23f6a51ed281035928e651e8a389adf1d7c8e54b659c72152c71f490f91a210fa3fac6d727a90c2e2ad8638845308a418587f48c47106475b42cf8eea3c52134c2cf0e924c2c9a48631121e05fc52882690cbe466c90e862300be12cc510859d05161752487c34104c24c2c167872d1fb60a14144950b206a02e4742923b121e38141d5904492df12ec15247478aae381a09ec35f027918c633e896f233612548e3460b8cbe4eba14bc255140909a68ba82690c160a5a21ac6cf0cba4e7414694b10ac218c421a8d568c630a3432e87470e5a1b3c7e894b116ca18c26b5c5591f81226e44d93fe9ab71a04341806520893556a488f389243073c17d46138a220a2c07844378e4e0d74739861286ff0dfc2be4435886a06141d9407586b653a488f84371aa224841a180749aa319ac0e180791ffa02e442b4d3d88de) (q (ReplayFast.packedGroup 6 0x15246f981eb13b63d3405680ab042e2eec8ff8e3b1c5e145416f84491b8e15342fb91a31c6a018471c83f50dca2c7c23d910f0d421a022a4c7970f461e542d68e37023638c418481191a8201ac08a8d91007e02646ff80fb0a9239d44438e3503da3774056851b1c7617ec0e68f4d0ae30fe4717454981c2038c06e854d0a9238e471d91f30bf615c475e462d8f2e1e8c35d8e308b5b046c71883090232350403581151b2200fc04c8dff01f6329c2d68e390a9a50a43ca8797108e39d444387a31c6a07c40f581ed1c7e37cc6ee862d0d771fbc710462d8266046406e862d21921d241d48ea71dc518b609980dd0b8e16fc25f84691df1182e9458dc68b5b136c08d8e31061204646a081151b2200fc04c8dff033a16b42e28ddd0c16152471d85231d2618ac2be460b83da03ec7da45ad823235046ff819d023638c4184806b022a364404c80fb1c7e18fc2a793888aef37fc6a08dcf032e40746e3456598b21da2232c50b24a62c841458e070e32180c2ab8f0f0ed10f2e05f91d508ca142c929921b0dd61c8c39287170e3a0b4487583cb1dc60bfa29ac1e5058e4d421dfc1c705ae0efa1f8cec110123ddc1a784190af20b1c1f881b3118114a620e83ae8a07098415244b191a222fa232c1c50b4643aa22cc25101e110d620c82ff05ee02e44c7443384821f9a217cec5238e26921f0c9e307750f2e30d945911da17fa12cc419118245a409683cb0cbe4c5c47f8259163600ea1e5c49917350efe21192ee87671d7c58843afa2d204fc76088091e0a3ddc41a856520c50eb62bb945887572dd4a7483290fc90e9e76c8b0a872f0c9c14ece77275d0a0e74a81ab0503017c0508e9509d214ac7e3814902b212c4702930e84ef014c32391bd03b214ac2ba959f1a5509762fd8a32846f15544af41af850608dc1bc41ad8e6a4a9477d417b8e96234429d83e481130274847407b87ba0d1c19f807b11da155404487011d42160c049946d1275022610488f5135a06b203dc08900f60f740bd8d32811301ec1ee808902f6351c2af81af0146028407389ad2aa2183c31c417b81260072063cead072d0226044807b02f60f741a3833f08de09740638269897a09a415b829d0552399c7158e41137239c2134cd4f0d1e1a5c6a6829f1a81031e19f834707ba05ec044825d00f606242239545109a213c3ee8f29018e190c6a58e6f053a0aa471e92171c5109768b2868b2a8a212442a825d11f602841cb425da2ca158c2a2846f082611843af8ed91616420c27e82030a2a140c5a391a8835f0f742af8268811302240bd83dd0312111c7348e61021a157caa38d5703d2080c10382171bf2069c6f3408980f605ec0d784470312031c3ef88650fb63da41ee83411a9239a40498089056e0a74086853f0ace39ac71d85150d2652fc26386bd1b5211a425941af82f60f7413b407b82f60f740c4844704ba3eec3cd87dd00f6031c0d782778c8639a20d7c18907ba09747dd879b0fba111c03d80c70f2a211c0d789ef07ba17143218e6280f70f740bd8e1103120f7403d825d1f761e5c3d18277232a0a041d385631aae02846c143a787ba385a140c18907ba01ec12e8fbb0f2e1e8c13b91950502383c6c1855f0142355a140c1891f761e5442383dd08de57948bb8dff053e385213bc3dd1c2506be1ee81ae80f701ec1ee946c84bb04140848e1282f70f74053855b1aae081c0bd81af80f606ba0bdc413014e156c6ab820307ba082423087010a060d041a3808700660f84776820702f6097413b8093056e0aa4344828117662a741238ade852f2d0c1088b38850314d458b427787ba029c2ad8269a8da355a12ec29d035d069e3ed87c71f1905ee1ee817b14160a4c0d38d3e835b028c075893b0b05069e120841303120f1c22381ad00a209740d3950108c20d0414f87750d1209a44808d4c84d30624aa4807d03de05fc6f041a784ba111c1e38189035a0144142828d075e47ac1d381a70292055413b954918c609a213bc3c7051a0a148f581a702aa05241d383af183a09a212ec3c7050a0a3412e91eb034e05240aa825d074e0a3414291eb075e0f1c63d8269aa8e1aec13b425d878e0904209950108c20d0414f87751c2a1a2448041ad9c1a3514021954900fa378c0f783ad1cad054e0a988ff17820f1c134415391fe18c46e8865f11fe1cb45e08077035a1d248cd825d238e16740a9927e811b355c04641ad8cbe23fc1e380771236294421a83be82a723fc4298dd1178209748e38483053223fc1e384350e5a06b41d983c711fe10d432f872d20e2054a12ec8a914a9054e8cd865f11fe1cb43a483c7006601dc01c80250b3a4f7414083ab052e386412e842f24fe0aac7c5851108ca054a14bc65f0e5a120c987927e8503009401c88ff0e5a0a04842847321250a0647f923b0e920f1c13b8039035a42141d984731cf909de01d89e3286106b6219865f078e01dc01c93dd077e0e9c70c41378bce21fa03bc45906b656c44e1916b05b20b6c9b7842d079606fc0d6807723c6077c2bb8281026e250a03bc3c7085a11740d6861b08b20f1c203835b006645ac16d842d278e1d2414b829f19ba311455f80770e5106b6203835b2b620f1c4e1916b05b633e4216846108ba1d7413b84670cbe06b41558d5a84ef0f2c1ad936f2b62070c13b8853178909de1e5835b080e) (ReplayFast.packedGroup 6 0x46471e80271c7e37fc320811101f637746e78d6d0fb63dfc0b9408f824e3772013c1191c7a009c71b8091043e350492a87950f36211c7a787dd1e1238e42e28ddd011e38d40fc8dff0c863faa10fc091004e38dc08c8e3d01f6044410f8d911bfe38e42e28ddd0c86182c52287a6812302446ff821f0d6e38e21cdc1931bb9087e01384c51c6d02460138e37023238f46a080911c7201149ba40918b8a4eca013c1191c7a009c06b853f1c721714048839b1a824ecc10f439b9c6a045c26f8e3108ba37fc2248b7c843f37fc6a081191c7a190c10f81739f7a3502048c1191c7a009c29f8e390b8a37742a18e4307e6390407d839b1a824ecc0478dff0f9a1f1c32188710fb6178c93788d102e5009e013839b1a8216b4048439b80121c8439380dd00b20e6c2e88473137a278c78e439b8222364402c80090e421c9c08c8e3d01ba0ea409a85c5287638e40cf8dc7008e43a471d8475137a3c72048c0270012046471e8d411bfe02446ee83a90b8a38e491187dd20b607ac6f983f71e3902466ff808f0d4e1e6c7de408f9bfe07b400481191c7a03ec83388a11f1a0e1c0028df3230a111c04840279bfe38d41cd8d41022e016422e839b1a82045c7188449060e07bc0138d910132002408c8e3d01c20374321808f031206640c98dc71bba171480e8e3913c601c42348404811f02646dd899d1322023c46a439b83de009c6c881191c7a00fc321822fa852087e3cd87dd1fd5009e08c8e3d0222044c6a08e311bfe11240f780268123190c0ce8f812851002608c8e3d0122002465385430a7e14f47218e391c7616f42e191e6801300246a08dff033a046471e86431f86087c71b8dff0012350404881191c7a037465380050082010c6e38e21045e38e436a8ddd0b8e16fc758422f9bfe00246a0809101f617146ee81ed0f59087e0048d41073636446ff819d023238f432181131c6202441178e030f361e7c3ee88650a92035c10f8447089238d48ce943287370e6c6ff44d98232148471e439b8012350401f8091023238f43219429033a1e5c3cd87a30fba3ec46f986bb1c6e136428a851907351aee0048d41007e50a43cb87a30c1704648308e3c801304446c881191c7a182c71b851f001238e46ff8643012203ec83087a70f561f74432856701ae416c35bc1930d4317146ee460b801238e42fbc4df003900260888d911bfe024408c8e3d01ba329c2628e3700b2002428a85191c7611d42fb954b04ba17946f981eb0c1606e408f812701be171c6ee460b8faa21948324009823238f429f8dff154a217c42e8f690f46182c00484be8c1704446c884d981f602b2262cdff0222364408c8e3d01f6147c0258aa523162172260cdf30737553471d422f8222350471c80fb008a01fc3ca81191c7a211c7844091823238f471f863d1c7e024471c822f1b2237fc04c8071023238f453f839b023238f42a084c11a82045c71883031c5e131442f8f690dc627bc71d44c5823238f407d85670a321b8c71d44c1823238f42a080fb0982217c2908566898300fc35b439b9c86130471881171bfe01c408c8e3d09b24bec42f885b098a21f437d839a898b3da426244d99a8200fc6ff8099023238f413e87952851130604c8071023238f41848a7f1bfd08be0488e3900e238fc08c8e3d022638c46ff822f1c76027c2608e43061229fa260ce3b0222350408c8e3d1c7e13642608e3689b31504022942e898338ec2378dff03e2044c7188071023238f42a080fb098238bc55091988983017c71d81130222350408c8e3d098213641799027163d13666a095fb1c41130608c8e3d0f2a211c26c8fce845f37fc0f881131c6201c408c8e3d0a8203ec117879f1efe21948cc856d0c1508be6ff81f1022638c403881191c7a150407d822f0ada390c3718e2f23321a847b484c08d4337fc0888d41001250a2260c1191c7a044c718856d1c8604446a084c109b31a2c437422f9bfe01c408c8e3d0a82217c42d8f690d4209f400984be812338fc048822f1c7613646c886a182261a8226cce3f012208bc71d84d91a82045c350ce3106120c0c305c6bb1c8513666ff84d90f361f744e944d989b237fa117c1191c7a1504350885f10ba3dfc3d1822f1c62044c08b8d911bfe350426cc03f285108be08c8e3d194e0c1c18483031c6a390c71786ff1b2214640578e21045e418471b8065200a350426c860b1bfd136607280dd08e6137c01d84d91d721aac09746ff9c5e046471e8ca7022235046ff96472bf646cc0c48dcf1c42371c1798f7c8d43046471e80fb0ace14646c881132be238c2048c1191c7a38fc2a080911b2204440898e310a9235046ff81191c7a03ec0ce806b10be216c7bf827d000601fa2a4c1192be238f2048cdff1c7e07c404c81191c7a150407d8091110e502442d85e50ace145428c8548812304640358d41012218b632589b48a93174c71d4119822a04646c88d410c5a42443cb87a30a92390c08c8d41022a364408d8e310d423d3435d46bd85c61aee3718e2e8d4338ec87a8e390a92390c08c811b05861a94437462d823235042d6c19d1bfd152608d8e31061204646a0806b022a364401f80991bfe03eca1487950a9238fc2a781f1110d152607d811b023204546c88dff0b5a38dc6a0803f285218b43cd87dd0f2e1e8c7bf819d00d638c407280e3194e)))) (q (q (ReplayFast.packedGroup 6 0x1e5c3cd87a30fba08644e981ef1c7e38d42aa8f5711ea38bc7a68e3083b7136c8d3414b9bfe00146a080550c7602447d887db1efe4242002cdff000a38f402a804b1c6e0fdc00480630152185431d80910c96194ca94876103c6028c0968203029638e429f81d31bba009c0cf901d095e4aa47208c6b11a2076c60241d383da35b410f87d68297018c26f839b02b20252002c055009638dc1fb863b012213a41298e951bba05646ff8d6d0fb61f1c0028e3907360872002c04b1c6e094c6ee809100aa18ec1fb84e91bfe35b43ec87a30fb61f1c3eb81ed00da3a540ac80091dbe02640b8800520ee02b416f851529ae11d471d85810a8a03dc2ab88870692390c1848e3080970fdc243805502963774025827d03a6350213ecdf300aa18ec04890910f361f747d88dfe81af174c2e5404b829637742438055194e07446ff80d71c7211ac025851f1c7a074c6a0907503e7191c71f41d395b2009a025c04b01220e044828d410b4a009a06bcdff0296377402580550c76024406b8515015a1e9c3ee821903e20b0206bcdff0096015431d809103a602b43d087a710761f7410c80d703e238fc8f996331c75074e28f851b1c7a09f471d414b80aa3b7c025809103a621343d3814b20c202b471c8e3d0a2a146c71d85d30bca09f46f981f3098509f62a9800923e638fc6ff907507c216020e9c0550c7602443ee81a79ada37fa0a5c46b009618ec0488f09097e27bc71e80d70a9a38ec7218dff20ee0b7c81686bd1c610156048814b003a01540d38e3703a609f428a85251b22012c1c08d4109c6009c71c8ddd086e02b43d287a10f8e397c7c68e3f256e37ca21bc05504fa074c2928d9107ef03fc6ff4381a12203f484f427d80aa0e040e9c27d0296074c01381a7003a13d46a08e371bfe41d4160c5c51c7d09f60a581d3004e350471d8055003a02442708e3904fa38ec00e805509c238e42a281a71c6e00240a581d3004e3504022806b013e02840e78dff1be60414a14907503d61e5471f88870aaa081c18080f883a7377471d81a71c6e015400e809103a6138c71c89ef109221343d186a71f1a37cc0e78dff1b22012c07f928283a7377471d8d41034e38dc022809113b636440e78dff1be63cc4a1441a780aa007404884e909b6350471c81a71bba0b0471d81d313de364442686a7039e0872160cd411c7210dc1c041a780aa00240d385230581069e00e805509b638e42748d41012238ec0d381cf04fb074c6c841a78012007402a95471bfe37cc0f584db1c7238ec2a284e91a82041404881a71c7e155410380f906021ec20d3c3f713a5015671e827d003a052c6ff8055004e069c6ee421f908e3d3c25f801702e101566a08e3d1bfe087c71f80551c6e13042628d9089830434048803f21221e5c3cd87a30fba02b48ca8fb10a2a1302262cd41087738f40e78df303d62d4a10fce3d0296087c6ee80271a8237fc0f88b52843f38f404881fb0876350410f8f4f02e237fc00286de887705ac30e80551c6e007426f85cc843f0244084843a80ab38f40a580551c7e37fc10f8ddd004e41d46a0421f821a150431e821f1be6049c7a9421f839e087c6c840559bfe121c00e814b098a37742d98027825601540cf8026898b00742628d41034f024c0f68e3d0296024401990ed025a416c0d38df2898b38f4321810d01224954522879a89670d349258ee6886f024429585231b22074c71d4405a0b60fde7a489ee8737018c7db80a3025a11cc259861b039e4e2c85a414b81220e6c1fb814b04fa38f21fbc15914990e6e1cd814b1c7a169404880090b260fdc71c90fb27fe4aa46a09223107e09f42ef43f789ba4ffa1cdc15902964ffc251839b279a42ac720809124290e6e0a890ab27fe128c0318e412a8e024426f8c6b242909f63218dfe83b729c43628a768297052c2be827d073638ec71b846d0b4a024485881db1b22012c28d848b107a2114423879f13de424471c83e189c635021cdc14b07030024160427d8296002413e82c18aa2160a13ec14b00123ecc71c85a51c7609f471f85550b0509f6237809114e637fa129c19f1d2908767c68df283a743d4848414b8b4a00246ff9391093a148c71d814b0b0a38e20a5c091001211bc5398ea11c7d02460488dfe8263161c160411994c61fa2048c091073503ee28f8904812306746a081890012046409980911c824aa40cc80fb1b8d02460c4811929122344361874903fe04cc051819d1a82002485581991b8e015401980950d7205a460281d30122164c73384370b9623ec7434119823206646e34119833a35040c4800900aa04ac019809521da18640488119213649042df93ff04a6124c720954711a20e041f08c0511f6399a08cc189033a35040048055012a00cc09590ed0122186471f81191d2a12740988e3d0c96190487385cb203e1c8471a89cd029611742649550823304ac0c4819d1a8203ee01993ff21d9024626f93fe804f00cc0b4400984fa36440898e31004e38fc6ff81191c7a19042a080090fbe2194af8400984fa364404881131c6204440138e3f1bfe07c408c8e3d0c82002407d80e1043a086422481891c6a0ea42bb427d804e38fc6ff81191c7a19042a080fb013213642b3885d10b621843d187dd043a02b40008049007e09f47108d41055238c419680b0843f147c7ce90608123) (ReplayFast.packedGroup 6 0x2f0c71e821d040e069a0dbc18b05023642065c1b71c7a062c6c881f31c7e156c2fd92031c6e00146e385ab009e032c6ee8dff0c8644f2065c1f31c7e17ec2ad80a7000a002409981cd019643241ad81670775032e0c58d9103e638fc6ff81d50bf60734099855b240638dc1018009014e03e40db8e3d00a6032c28a82f505b22db447d8f1a85eb00146e385ab009e11a423d848b1c7209f6420885f1549032e0c58d91036e38f40f98e3f1bfe190c2fd855b240638dc0028dc70b56024451991f308d2032c71c41f3836e38f4048863d1bfe07c4086821913561f7a0edcd4102120b720dbc1db0bfa329c004818b1b2206dc30080091e26076c6538009031636440db8e3f0a4a029c27d93131bfe07c413e81f31a82041416e41f38602014ca5f803b05be0b44111921b1c5e0b2c36681f284fb18fc0028dc7012211a423a847b1c6e38e42d580ca83b7329c004818b1b2206dc71f85250aa200146e380912406174c2898e371c7211a49218dfe836f14942fd820304ba00dc012866b03aa3a0406090f90c8e3e220c5c0051b8e002405480471bfe03fc0ed80171c7e06dc6f985fb04063a4c7898e370b5609f46ee818b0c764ada13ec5fb04fa073420690db20a506de6ff81db1c7e00146e38017024607ac0d38207043a1ef46af81b71c6e1f6474987d1206508763ed821c83b713ec19080051b8e011c048800901fe07c431f9079002e086428a81db0fb638dc7b48fff1c72138c17a43219a8203f416e42f58ab21602098c5251d3e13842718d41020e04c471842dd9c7600146e38d410082024416e90c31c790b766a080090aa20b742c180051b8e010404885150a4a0e046c842dd8c7600146e38d410082024403f87950f363d3c43e883f1ff2377416e91871c6d0b7631d8d411d26179430e80a7000a371c0208091001210ac7b98e4109b638e45b292d70c4a390c0fe8fa91c6903ee00b80fb1a8213a400e40fb800a371c023809107021bd445240179c7a00146e380470122005c16e8d40802f005c2fb80fa820711d494a85d281f738f42908e3d1c72040c0028dc7008e02b43d58865154a37fa00bce3d1c6e02440028dc720c21e943de81030b56410c00b80fa85bb14841c04281800a4a1c00480050502017c2938475097225548e242c1a2f60b72140d287228909f6aad81cc84a700146e394e30f8a1e8c28e928a843f00148d98dc6836f00146e38123012206dc8218d4103b638da10ec0091e2615440028dc70fa6401c10e8e31130a0c6c1f4421d800a371c09181eb0fa606e42f280091e2607cc7218091021608647498e37000a371c0918091034e410c31f87b91c7e211c2e28e390a9a48620f9c091063a0ca4718819f1c69076e23a805909d24a5a0dbc0051b8e07ac6b08e3d020a2eec71b8e930bca35720d3c1eb000a371c0918ddd034e35040828fe317761f4c71b81b90bca3a4a0d3c005035637746e3812301223a5471b90430f723d3c7c6419f82163fea0b9c0051b8e048c2a5809110fe17947498e3702b33ffc9ed9042824f002405288fb1c7e00146e380910aae37fc7ab810b03e237cc2f382192a7227aa047c08f1e9e01c471880051b8e0244004888706120c0c7218e2f014a23ec71f81271f5242846ee41278f9e00243718e3b014a23ec71f80051b8e049c0a5cdf30246179c0dc4127814a23ec327820107f24052047c009013a026404f809b1c5e364471d8df3064211d4293825d04020fe4789864f26a501560488207034e3772025c0452851001602a80051b22052c048804b1c6e023c71e8dff039e37cc0f5863b021a08643ed8f7f24aa35043ef88651ed21f5c3258159024e3c2471c4127824e174c2b385171c750566048804b1c6e023c71e80051b2237fc0e78df303d6015431d810d04321f6c7bf92551a821f643e885e5229e554c0138ddc824f150c29e8e43024e38ea0a5c091009638dc0478e3d000a36446ff81cf1be607ac02a863b021a08643ed8f7f24aa35043ef88650fae145432590b90ace150c72181279d5a1b8c71a81b71c5d023e0258e37000a36446ff81cf1be607ac02a863b0122023c6a08045020a4132047c0051b22073c6f981d900b60154004808f0aa6138c04a819f1bba1604093863b194e149471d86471c7e179c2a3887e811f00146c881d900b601540048ca71c72023c2ba80950c8e067c2e6408f809638dc2358071000a36446ff81cf1be607ac04d81d900b601540488009194e03040a582f52352191c7108e2f1c7e01441138fff14e621242d2877f004e023a0a5c63b0122329c718810b04321f6c7b48fff03e5012e0028d911bfe073c6f981eb00aa0024025852b03b6052c6a08281056e13a41298e310b0237740858555024e3d4c71f414b8c76024408282190fb61f747bf814b1f7238820a5cfc70a56329c5a782f31d1638c47178b652081012e0028d911bfe073c6f981eb00aa18ec0488e3d021a08643ed8f7f02e638f40258e390a7e00146c88dff039e37cc0f580550c76024408682190fb621b40e98ddd004e16942ef404b800a364402d80a100aa0024239804b1a82137c3258095225205640a4938b1f6d012e0028d91087637fa002c0550c76012c71b80051a8237fc0a58e3d01fa024484884c10f3638fc3ee92c48297052c6f98dff000a350402a80a301fa18ec04880092122)) (q (ReplayFast.packedGroup 6 0x32402c8e37001607c40658e3b012203fc717830f044e390c00d8e9d0fba18ec10c40ff811e377407d8e310602016471b800b000a371c04880a501fe390c18a8e35040a228c0ac8e3881ff032c71d800b0a8e06ec74e81ff0c7604dc6f940fb80120c1c18183091c6a38bc72180a51f51023e06980cb1c76016471b846d000a371c027800b0a8e07c404f80910242538c82c87c510aa023c6a082531b2203fc07d8e3081ff014c0658e3b055238841138e2f2352145427e40fb8016032c71d830706060c2471a8e2f1c8618fc093408f8d4e1e6c10f40898146002418080f90aae390c18a830f0ae238d202cc00b03e200146e380910c7e011c6a0805909d23a540d5808f043203fc0858d911c6214ac7b08fc7056e550c044857d026648e2047c00b03e2032c71d80051b8e1f643e8814b01f614ac0028dc7001607c431f80471a8213a47e3954305be01647b087d71d2a06ac0658e3b0a8e02440998089056e38c457f857d0216259c2a98e35011e38e2044c0a1057a06ec8d48f1a808f0104117400b819638ec0028dc71c7e002c2a28e39008e350402094290f2a3d3c2e294e31bb9011e71f80cb1c76002c2a28e390a7a38f400284e3008e38dc2e28055800a371c2d580cb1c7602446ee81ab024248340c58d90808f04c474a400b8016390c0448e3503de38fc0658e3b013e00146e3800902ce35040208105285206c43cb879b060e0c343d187dd1c62421c0238055040636443218df305e238f45dd8fc71c6d059e0058e43011238d471f80cb1c7600146e38009034e06dc0b98307061a38c484382a90406081c7108df30356048c0b382b71d2a390471b867708da357c24788450f81059e0028dc71c7e002c7218009011238d40d381b702e60c3484382031be6048c1038ddd03de024471e80170c862f0c6c881d31c6e059c71c41b79c7e01c471c806d0d41069e71f8563000a371c0488ca7021a03fc0858e3d1b2238c405081bb056e081c72082a903560a0c13b8e210d12483471b91bb0cee17d42d58a6082e7002c72180891c6a07bc0658e3b013e1ebc3d188870fae011c6c88f6d1082024479d819f20b618ec7188e3d1d3a0adc2748e4102e638da023c1ef000a371c0488017202e067c10b82df1c62111c816400b811238d40f78e3f019638ec04f80051b8e024437b8315001638dc0d38d91008e03fc00b81b11a823a540d585c51c7201c42378f6b1fc209a43eb819f1c6106c603581b0834f022471a831503de032c71d809f000a371c0d38d4100d6010408281b19e3e50a20d3c00b1c6e022471a83151c7e00140048ca702ce38e403881a71c7a15547e3852b09d21064323857e834f07bc0658e3b013e024481f416789be17149ef400b811238d418a81ef019638ec04f80051b8e121c2d581451a82059c00580711c72069c28b8e3d225a138c4d841a7819638ec23680051b8e013c048848b10861efc0a3418b8a3641aa0b3c0cb1c76027c0448e3503de0c540a28d41000a371c2d584871c7e059c08680ff021638f46c88e31056e39040b9883d108e573471c84e3055214b471086890b762e320b9c0cb1c7611b40028dc70b56013c247848b0cee14542c38e2082cf032c71d809f03de0c540a28d4108da00146e385ab009e02447b687af1fc21ef44208f550fae122c28a851b1b22014ca5f82df033e410c7188015235214cc717414580d6041478f804a811338fc0658e3b000a371c004820902e615544b48e2f028a38dc02785ab08da062c6a081b100d6041402587950f2e3dfc41d87e10916146c6c880a111f6390c04492f903d607b42f28df31bba073409981672135062e0028dc7028a38dc2d58e3f019638ec04880090316390c75688fb1b22028c28d906b024637ca0c5c005028a38fc104800902e615544b4818b23a223d20c5c0cb1c7638bc71b80091c62062c27682b11c4245e43fd88591fe6354a0c5ce2f061e38dc720818b1c72138c00e418bab9a1a3c9c041459c7e082400481730aaa25a471780cb1c7600140a28d411d2a06ac2e28e3908de062c720954711f623d47218e331cce4e048bb418b89d20824004855512d238bc15882b71c4238c411380051b8e00243d48f7b1b2105160028dc7008238fc0b99429028a03ee07d8d90828b1e5c79587951f0e3dfc08280051b8e01040358209001215544b48e2f083602440508fc711f608dc47a82df1c860c04718853301120b348bc801503d605120b9c0051b8e024471e864302e635040208fc282e7005c6c88e3d0c86043471f80cb1c7600146e381731c72062c71b851704fa069a0c5ce3d001238fc00b8d91014223ec721810d0c8605cc71c80cb1c7611bc0c58e4109d600720d3c5172b39062e8bb8f6910be41920b9c009014223ec7218209019638ec2af80f906020c6c718856d10c627144418e370dfa11cc26f907a826317140d54103916639d43fe40cb800a062c6c8813100a605cc0658e370a4e137c08140cb82e611ec2ac80cb1be6069c71f81f7000a371c091818b1b2202442d590430f721f043e788710372179428985251c7a18f42ef4173834e38fc71c80051b8e032c6f98123031636440488159050238da098c1a71c7e032c6f9818b1b2213ec00482dd03b638f42a88525026238e46778172834f06dc71b8dff000a371c0658df30246024482187bd03d6) (q (ReplayFast.packedGroup 6 0x10cc1ae835f04da10e408e80a7144200ec23d95852425047601984330e4a0d741af826d0872115c1ad87490832164c37386ed014a0b4401d846d095e16c423984931ad2439c2e88563030a0ea484380b303624c1439286e70dda421c177811c836318ac4eb411d8482158c30e86f706b615f441681b3023a11741588759036223449138e151cda190c5dc446d88da10cc39286ed014a10e41ae835f007655f4a5484d5051511b621c843306be00cc13685932425115e21d86ed014a00ec24b944c8877029c250443982c609b21d9c6e922b21bb2136c2cd08660d7c1ae87250832164c1368971007610e451084730dda0b4430c90c10766289c3fc835f06b61e0c8988e80887310cc1ae841904da25c49e7426d88660d741af872504da10642c986190b6e079451082f30dd909b62c9826d0406476a136c43306be0d6c89f8e80836309b40d8443388664a1a21bc97d007510ce8f0815102c608c2215c4df2a090fa669c83e8880b313c3b443f78e8a42ca1f5ca0f07fd0fa6696819d1bb10f7e1ef91c887cb0f941f5953720a20fa21f2c59328760f942e843f38de22ce21f2c13507c90fa61f4920a87cb167c01b802107ca44b21f5c593225a17448b885ce87d30084012946b030d0f9621c867b09690f862488484877700cc140439b827e4a1a1c0c5931bb50df60e189dd00f231a496d86e886ef00cc1f24345930203ba190c70d063723443a643158e6e3b54458937108661d32187d4bd14090c36893875f1e2909a62e493ff04d22f22129c60904a50c0639b93c4833f07bc0cf404f8832013a17ac3d108ad0b7647f8630859b106436c42a9881a375a0e5c66d105d07260e481ca85070f34528428181922bea06ac70301a909f63a284cc84ef1994504426989462042129c82906ed08c6332837c845f562c893421d8e6e41742108241043908a602184ff1d65087e120813f263628f210ec7e70f1d08664688f98842f107c1d742119ec60aac42b41f7821608a20f9c43d03b7102c5ba41d38b262eba0dcc7610ebe27fa0dbcc09083e2e720d8cf3f15cd069e89282a483174c743bc4181955e28ea0b9d535271d059e03b853a82b35234341414b8e7248d209bc431245d04c67338e64824f1cb46f640fb89a21d14a82933a81af00cc56740cb9616235a064c0ff15fa2b5c06b80fb0192107c13f8ada81932bf406b80ff024e2b5c064893f01962b3c468890f1f321bdc52788af128244745868821058e3a248cd83ef07d606cc1a591c7279217cc2da816924b1032e57e80fb01ae03fc093873315ae032457780cb15e6162c396801d01de26047688adb02621d34361922522aa3a4caa5864a826322bc45688211aca39fc384412781ae043612c850281ff103406b80c915de24fc07d86150bb6007451d8dd710a503ee06492f281df356415240cb81ae038c06582a481c7142c06b80c925e63cdc00e40d795ee00740778af91df62bdc06b8af501c600740778af90cae1cd40648aef127e22d4456888f0de22bb41108afd0bb628ec98893ad15b62bcc2c587130de60d2c53e841921fa03ec25e84cb157a1a6413986f72512486c20d803b117e167c6ea40ef81c603bc57b40fb81922bbc9a295830c3a1c9c57e8f99117e506420f8ad681df1b4c57e8f99115a2aec0778e7f159e084437b934115b5038e57b88d104422c0206bc0c925d1034e2c585e88197098452740c98192293c0658af70192140a065c57b019341fc57240b78822186c05f81e307ba0d045bd90808123096c457408f8c36106405f85350af1022639a888d0d3501feac680d680b33d7c57d4055820e0d12027c0b905f5011e8dc8d4e80373d947c94017883e243a005c42124690026071831d190d00166ff801b008e002c71e86410c3a18b4005801b1c7a190408680cb1c76151c0f8809f01223cec00d80171b22013c71b805f008e0284005861d000a0024653830100b2377403f808f0112390c18480551c61023e71c80cb1c7611bc7b4801b122638f2044c47320560fcc2b087450d5603e42e088b90e52476c0c0925b137a08c41b2407f8036002c71e8641021a07c4048807e80b3006c0058e3d0c8204340f880910f86016203fc7db0431016600294e31b8d0156180801b002e36440278e3700be00246538315061e38d471791a905e214bc2288348809f006c0058e3d0c82032c71d854703e2024428b810d0ace412c43040478016006c71e8641021a032c71d8547000a371c0238e37009e11b428b856710be21044c4404780aa38e400d800b1c7a19040f880051b8e137c0238d4080ab006c0058e3d03e2032c71d80910809006e00d80cb1c76016471b846d0016151c0f8809f000a371c2d581451a8201fc6f980890bca023c02a81ff039a44b4005863f019602440048a4b14e62e9ca3b8e39239e2eb433480b6811f032c71d809f00b238dc005854703e2006c0a28d41000a371c2d5846d0122138c5398e388113022443580051b8e002c02c8e370b5618fc04885de8113032c71d800b10fa2f7203fc1230bce357c94289ea8037032400d8d41000a371c02c8e37009e002c048807f0f3620fc31f91868037032c71d80591c6e11b400580051b8e024400d84e3248638e200dc08f1bba002c30e80cb000a371c00d81231be607fc04494690399006e0478ddd01f638c41548e2101a6) (ReplayFast.packedGroup 6 0x35ec3b58069135e263450089f1083a43bc4b9887b104e35e497583c5128d00a616a82570dc602cc20c80970136026490d86e50616186c95994af019635fc6c081e51af61dac09f80290389032e30d84190e564acc90d80e104ae00940598097039a06f49538417007604fc8f682cd00c605540e280fb01960ecc404924102e6022c2ec878c86170094a4085d3265e0b5601280b30e820b5407a8203040e35f449690f085ab009412b80b306161d043958d7d22fe17e439486390132027c2b1855f0cca36e46d98a1d21ae1a3c6c98db70546369a169c099013a0f446ca42d1879e369a12bc0b304ae025c16b92211aa23fc212bc0971ec60b5c7f881bf231900961df8069004907164c68435128d009601980250166106404b809f0132027428591d50796250c6cd83231c5a19141ea40f181e2269a012c60f0166106404d8099013a269c0128d77295e35ec078ca29083e261a012c09f01e202cc04c81c1013a366c8828dad1b0e269c22481c500d202cc01280f1a56e03c2012c59b0c1e10640f3809f013217fc6d38da10566346c04f80991b0e025c04e8d9b05a2289c16a860f04ae009401d802902aa0d0c3114025804a19ac9ab861284af004c00180d1012e027c04c8063046200ec14584730d1636cc26388510f3e50a2078c59b0e8207140e080690c1e02cc20c872b012e0264a34851101e23a141698e5d05a2474c7f38ef92b9210ec00c40f1a8d2144430786670b3602cc0e28069012e03c412b82d506860cf212bc41905fa095c0f340f1a892144430784190e56079c0aa80f108720b5490d8e9b07620bf2169c09f013202741d3845b1b361b84169445b8a1e1b8c74d82fa84af46441bd825687631cfc77c40cb8136027c04e899f13ea2dac5ef933f226d02ce06580b30136027c50389a7145227ec22c85ed0c3e21e446392f712d60d6c88f40b3803a032c503860f1452269c05980b9012e026c04e83bf130e44dc41388c900d2455c31a8e2713d2187407c85d902ba23a44b583d102fe1e62065c0cb076207040e280b3017208c437386ed05aa421c07843b18762281c22cc09b013e02744d38a29130e27ec76e91368767026c04e8f770766266c500913712fd0ece7bb88730136027c04e85ed0bde441c4c643b1819602e40e18139846210a2065c139256e02e422c83b102720bcc56980bf01964adc0dac1cd0ba61cac3a092790baa391c07a92ba819702fc01c81cf03ae02cc05c8097037e070c06588cf036a499c8448b2d0766268c3788992876728a41d984578de227621d9c09b12c62794a0789f6876304e41798ad3017e341a09cc09702720d7e05980b9017e0efc0df81c305ae4aac06580390462355209cc457017204e401b866b0a221434240847b1d020d7c17886e309de0ec43a7874308b50ec628881cd08f6120495b85d486bf03cc3958f1b275e1cfc1d886d120d104e604b8457256e075c05c80bf083204e48b7835f01e200ec2e981cd07663a0c38e85d486bf02cc05f835f2436070428783a71d3504e60eb80b908321cac16a82f10dca00ec74181390e521d3c3a1873f08b71d44a81445783ae1cac74641d1a9ba00cc0e8443b8186003c04c809d1a2a1eec6cc41d183a224f20ecd0af1239074648c8f9f081a10ec206809b013a54540e8890312f64c7c123845683a33f1430a8773224e2b640ec81d10ca63a4c6be44578dae284221dc93d11d2050c21a8986886f488416b8b92886b448c97543e787be288a1b2c6f10de609a4110836515350eae1bf8f791d22215a1bfc2d707ce26cc96d86ea86cb09dc39786191d1a14ec9cf435d8b3216542cb8039059a00ea13bc2210cde341c2eb86f104422f2a134c6f10a7608843798269170a2a3c01785d7170509a611086f304d209dc77681350c32408c5168aad1506449c53d813f1d8d0cf620c860f086a48f407842778442056a136c355075509a61108cf084a719bc0e9c22108cd06c630d95d30a7202ec21d417394763b04521416588e64e3a09ac02f003903ee05f837f1fa501a69ff8eed0c32449c08e85930e82376c23981511de2106407d8d25005e1cbc03495b3086e0d7477c91c10af205cca93826881f73bb408e85930e5e028ca44928702c605440e780fb0e824ffc2e8847300763be413640fba50e073c30c802f023a10643978769026a1de407d845b1ec64c2c3384135a50e0544051816300f20594776811d29121cbc56c88eb026a0b5c16a83650076115c129941127f504d6776811d29124a1c47586af02a2028c0b180790832073c017859305f61bb478d94910c1a2a9c96d95870c6606c207dd28702a2028c0b180791dda0474a44802f0b2603ec37692b7154d03ee39784190c321da43bc811d1f224c32034c41903ea00bc8808f2c805f04743978eed27fe1294034933b01f600d40178135280101a603493ff094a124c83f85932842054413b81d306be094419e44399f5a0bfa034c069083226649ff84a5092641fc0a8823104ee074c16a921b06be1bb42ae8e9b1242528a034c0691dda047420c85930e5e1d049f7875f224e376c267843904a2470417b8e9b243510e620c8eed27fe124c2528033140a0ea6018802f086d00e601c835f8cda0d7a13bc031014a03a44bb827707650d7e16a83b286bb00ec4de95928563054401d426da382422a08ec5930066))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6014882104b200cc337892925d601a2014c0c3005227a4078c9d904aa099c04f809b10ea43bc32f809713f6142c70f943509ed030e50880c314221bcc47e80f1013e026c43a90ef120e208497581c911f100a64f48a29013e026c43a90ef00060a944108025088e27ec0e4802882e7000c28a86f102e606e40e082a5038b1bd448641c1813e026c43a90ef10423c1412086f5120e00cc47892eb06e2445447c41bd804a111c00182a513ee0efc01981aa837306e40198821004a026c04e89390cfe247c89b8946837305cc04f809b10ea43bc4108025088e0d9c97581b913ee0efc0d541b98cfe261a0b9c82113ca1bd44818033125e4bac33f897a81871bcc48140bb804a111c16b84d7077e02ea012c00302e6269c0128a1102ee14ea012c00302e600944fd80c31f3228a2061c033127a000c04d809f11a21f9c912896b0482098448a93710dea20244ec88730952030a0dac0331271053604d809f0bde256a012c003036a25ac39b89a70a7628443968025080e05cc4078a070bba1d3447485d7003a05344f44025806600940648002804b000c4d381b50a76000c04d809d003a28444c3802501dd06d60b9800302ef08645144173934e22bc410817302ed06ae4c18938826721d4410809b013e03ec0d592eb026506ae43a882112f64bac07d417780061d2c5088167130e4bac1dd4173806622bc7828153000624f44b5813da6e2090409dc0ef003904ce877897e81f7026c04f892f21de24ca078c03311e1030e87789e8817711e410640b3806624ba034c9790cfe273a014c09b013a261c89b89a6804b090498f400394460f9c0e8806913f6000c4d38a0712d628a4210809b013e17b47cb94d2802723dc37a8950800703ec395802906b61d0c00191f5004a02cc07882db081a0f3c9cc80970076501c2334003813e026416880b30052000c1fc80f105b2269c012840d0e56027c0eb876903720f3c72c8e1108923952001c09b013e030c07881dd01f61cac014835b0e8647d403480b305b6025c01d80530176174c61783cf0026000c04d8d311bee2e8c6fd40fb81e200a40e1813c81e303c41e7809b013e02646fc81cf1b4d03c601480b305b60d6c3a1872b012e026c04c91f50dca47b4097803b00b6018c1e78d191af236941fc83511b0641d46d540b3805200940348033079e0d6c206840303861d0c395809f013202747248d9523ea3f640eb81cf1c9a02cc71180f10176017c61785f302e6280c484824715e903c604e872b06b61d0c04f8e4923ea025c0e5803a816702746e4872b06b61d0c04f8e4923ea02646ca809700ba02cc01d8173045a2bd4a3b912711c2032e0a18bde80d300a401281c9122a1bd44ec402980d200a41e7809b013e02746fc8e4926aa03c472c40c3879e37e2034c987145200940148069087a026c04f809d226e107c4138e4f1192030c0ae896a8187026c04e9137104a21e404f861d018625742f6946912b5030e30e809b013a44dc41388c9104a21e404f93410dee030c48485ed28d2241a061c6f3047a29d450840698136027c4ba89af133e25342128f8f104a209c43c88c90bda3bd44cd861d28d100a64d38a07145200a430e80cb130d00a6503809d018600a47058069135e03c41098e5311de03ec21e4069813a030c0148e0b00d225d410988d301f610f44a484211ca503ee1e88e4c80d3027401480c300d202646ce81cf1b9a075c0ea80fb224e265c099843d129a10947294133917a0bd4491814311b103ee01480cb813a026c7d0841f0e72287404d809d07de208441a947b042619144744029818602745148029019604cc50380fb20060f3c0b940cb80d200a40e780c3027610f4065413b813a0bd48018a07027605ce5828e4a82771d0470d8201256a4aec2e7402980d2030c5148741013202740148d97087a080416992bb1b2a4ad42e74029826600a407d4133884210944ba40fb929a107c4a440298132027401440cb813a38248018e510c82281a061c06926aa030c50380f11c35030e0618069200602649aa80f11b61030e01280690186032c50381c108b1032e95d86e50dc61cac065925322fe4dfa065d2bb0dca1cac829874107f5030e0618069140e4d5431e809901e236ba061c6e5004a1b8c0349003140e18fc06183e3039e51fc0d594bf24a60732061c1cf0e56025c31e8dc311d2066c0c78d37169a014ca5f8133039a07fc4408a1a816714948a34069940e1164307915680530f3c6ca402580d202cc0148d7d0132027c04e8d9b04ae00946d690551ead009604f8029013202cc0618db9004a095c6be81cd1ae60b546da800f01a20334067876b135e263420e87cb02ed030e034802504ae02cc0148d7d039a0b5404f80990cc636b42e6809f013235f40e68d73013a366c6f780c301a2027c04c868b0d6a0c446c94069804a095c05980291afa0b5404b80f701ea3a040658259075a51340348e5a8197026404f809d1b3603dc6be80f51d0204ec8bf872b26a636b406586e126fd032e04f80991b6a36e488e876b14321bc44ef402985aa095c012802901ee03d42ae8441019614140da402985aa095c01280b300523fc404b81730af242048c681bd01f505ce0da8ff081f714247fe40298e82095c01286e30e5600a488280cb22fe4aec84c40cb85aa095c01280b30136027c04c8d7f1b02) (ReplayFast.packedGroup 6 0x7466ab8207076d07361f98b2283930f748e3809325cd07160dc826a82674d0497b854f08420d3441c88130f22112c22693711d9e042c0f88132838310345b640d183de0c1c0cf87dd01a106f61e082a483730c6c39a88d11f32301c4688f990cca25845e341038b3a11ecac140038006040a0dac00320b1051600181448357000c79d41a7800650220bbc00314fd05ce001878682e3000c7e441638006431a0a6c0031f9904de00193d08267000c92840fb80064a82078c00323ed03b60018f3481c7000c3bd40db80061eda068c00301b5033e0018f6c819b000c3da40c380061e0205dc0031e4102ce00188ba813f000c791409da48e2e7a04dcab70de62fb204cd09715c1025e13080ee811f023c17382eb1971023e64782e3192102262f08c4e80d31d743b28463204900e635286dc805334741bd9046804b0c6473b8378803315544054013882610c40df813703c2078ca7b91ad2275004609f808e801f07d405f94ac8007000c00988af02ee25ac00988c3115e20d440b8003004a111c3a5800f01a2033439b874d145210849a092f70dee1874008868b0d220064570838d244a44744a08e77000a0ddc0c481710f9a2214804863f0c4a00a42f28e930c9500a60198af48023004c0128835102e004400780d1019a033c37e88990f8e3e0c13d838d02c205c200cc003002622bc39b874d102e3bec3488ae10369004e0198013000601a412080290112006410c835b086627c200cc069048200640448857255600a40128447012e0efc05c8099004a111c1df80390656102c16b80bb0dee0c741bc8725085218344ab800b13e1025e01284470179022641080250136022404b81d9123d025e0448069048200a400c801310423c14001809725d625ec4a487371dce1d3409f87e7035608841ae9420811301a412080290032004c410800304320224975898c8113047449740699e0a01a4044809d026a006204ec92f26e2255a04cc87500061c2c39b814c8113004c782800304320c6c73d894680d30064012844700d20efc0148089104202640d586f112524bac4bc40998052098400c4089803209640714069813e026c43a90ef0b4a004c782800301f628049b8821912b500a604f809b10ea43bc2d28019002600942238003005201a40dc81331402086405e4069813e026c43a90ef003220840128447037a1bc449481d1139500a600980688033000c01480330112006437a80c313d203c409d40898006090409d802901861bc40e2406980061f9c07789c71f32000a014c033005201a448a893d048e2842034c02900321bcc50840298006197c0d382410066006437a868513b100660098f05000623c49b8836b064223da009c033127a004c41092eb130d004e01488751e0a026c04f80b30032004c034824106e20dac09f8711128a022437a85ef1395022604d809f011101a600980190166000c01488751e0a0a9430c8eff013202740344099881a025c4a281c708fa058c0a889bd24ee00ea009c0190166000c0148013054a026404ec6f30de223f2009c3671e0a090411993712726004a04cc90d0dea273a00cc0b300060d9c0148f050132027400c824126e203b425584a9093a2b1c58f81cd1ef223446cf82af1b2903b60148f05003209041b8813f074a0dac38880970c2e02cc2dc89450b32471c076405b8a0a368c37340198052185c0598f05003212ac2f98eff00b6142c076c8750136027c076405b8c2e3c142558eff10ea026c04f93b900b62514076c0690de602262f78906803300a401680970052000c30b882125d621d4444809b013e02640e0870f0e220d3404482db11b607249409089039a121c24e88d101da05cc00c83690cf236346ba89f70dc60fe42f88d8f06ea362a0b9c617012e022416d90890136027c0b985271b7e0da46f841c9812e022416d82b081130d343878003012e07240eb81d51fe204b403c803b034e02240e641d7812e026c04f809d1bea1bb4096807883ab025c29385f3039a022415841cd83aa000a0e4c34d0e1e185c0018097250207240e68527211202240eac22112c5073604f809d1c4a0da46e541c9813202746c483690031022600188d1012e00d4571866d051e34a41398a1d0dee02220e0c0291e0a025c1b6813f2502070446d81cb0006088450841c180523c141b6813f20bd05ce04b816f85b64b2a059c025116e20e4782809705ae02cc4ee8b790482456c1b840b3804a111c1df8025005222dc41c8f05016609045a0872706961c941b689ed15d102ce782867f10ea0dac388845700d3026c04f85ef13ed00a64108173005201a44e480b312f605bc0e0867f13c902ce97580b2838301a40b989c9005222dc41c89e1016621d4782809b013e0704120934b06d501a60b98029116e20e443a80030136027c04c809d21de01a40e481cd01c627dc019813305ae088446880bf2102367c15a8d9481c709040ea803301c507560b7850b10423c14444800306ce0dac0d582210e1e51344688b80839b027c04d887521de208401284470399074697583bf12f1072604f809b10ea43bc4108025088e07240e6c9cb077e25e497580331251072604f809b10ea43bc0dc89f7038200cc07d41c1800600941b38133168a08820dcc8210006027c04c850b02de00cc0d58221017e12ec4688db7056a369a071c0e30005)) (q (ReplayFast.packedGroup 6 0x437c36987950f2e211c7ff8cdb20e60ed466880890dc632ec817928d0712047c6318207030e06248678c7a811330740048cc1020e4d6c66b408380721cb438b8731053208b404192f505e61bb424384f51d3d020e193822d053200e400480830dc6330460e8c3b19760b8c18190e0810b1b8c17d408381060a4434580091982307466a8cd7008a0212041c4870ec614dc396872b051a337461d8cd70a363b2201cc00900720b0c19386b51c5900e6396872b09c200e2009ccd30a5630ea005c0450086325a004c0090e2a1c6c0098083209e002c0048453011209ec60e40898026002421684530016060c0bf8c7b0ec61cac3978731011206749f58a771d46075a005c0830026002400587150e360ee4229959a8107004c146800a8027002c009807f89a20072009c07f00120d1c14d829f2a8e002c0418fdd0ec61c543b2875d0e32004c434846081071c545ae407f80161c5c0ea801c80931d8c3b2875d032e0644202901d18c500260058009004b1b4c00e400980fe057c68b800b0d161c5c04180090692045c089802509a24f0414d829319b2307461d8c9319aa01241ca402580fe002c041802525da1cac397872d011a09dc222408d8e5a1cac3978bb280131c5c38a80f70011020e0af8d170e2e1c5408d81bb28f20d2203fc07f004a020c10482050e2a1c642e740838676110a03fc07f00161c5c15a829b2782007203fc00b004a0cec668871b0eca1cac03f8cd10e5a1c6c3978ed929d20ac4540407f8e0a2c3a012c00b1ee20072005c71b0e56002c15a829f056e020c012945b183a29dc0ce8c7a804b0094046871b01a601fc0f9815f0885034e395872d00161b7438a87191d36459426785ca80ff1cac041802500160ad403f8b0f19a101fe38b86e700160ad414f8025011a034c15582570e2a1c6c3b28719282e0ffca748fd9038606fc1a485cf1d0e039423f807e81a71cac396800b0556009412b8c8b0db9020e395872d00160aac0128257056e0a7c15a86dd011a322c38d808328b601ea041c72f0d861cb41b28c93000a30740e28043044a22bc78285e115122c9c0418ee7049d023638b949080f71cbc531402580161cac39686dd0ec61d943978731067e0d04012807b011a509c645408d8e5a1cbc97e407b8e561cb4005833f056e0a7c15a82ab0dba1c5438c8a17126a0234267807b0b9500961a0872d0e561112005c72d0e56002c5df8717004a337413582b31856010ca4880d31d3638b42b0855d1a1233f469e8d0281a71c5c005802529224ebc1358cdd056630ac021829b196a034c3958c051a1e1b9c18982d5021207941c382ef05ea400c07e8c428213062466e87630e2e1c543b2875d0e32381c04187950bc23d3c2b281a118de173c7c692b718e50096069872b00163014166832b0e5a1c5438d87650e32077c2078109004a0a6c15382b3204a56a474d8145231a05f42e794970c6e4b3458a8ca90d2233aa0a2c72b180a1cb420787390e62016456181450d2232340c2c24717fd0516651824704cd00963958c050e361d940a2918119a22c3c01280050d221a4c66f8cd50ac23a6a0a2c72b180a1c5c07980f51d36337c348829d00090426084833b0686034c16687150e361c640a280f9030a333c8ed92cd1fee0ef20a2c72d0e56077c069872f0e32133cac1811882131cb4395800b0889034e396872b01a6077c16687172922322a069c7630eca1d7466e826b053632d411280d303120f3487f91810bc233a42b2906f034231ba069ccdd056630ac005872b14ee0674644400b80160b340a281090e5e2f8c1b281b90ec61c5c3ae8c0717ee1bc40698bd508ca2fba0a2c00b0e5a2ff2084c71729220a3a005c71729224ebc166872d0e560b44084801d167e23442078e77028a1b9c67f8559001632dc00286fb0df20a9c1598c8d182e010c1008171020a31da100c1e9084e03e46ab94331951002e39a869100150516396872f11a21c5ca4887630eba1c1c8b280f50c920802005c72d0e5e1cac2078b3f2b5a0cac66f85db001648541ee8b9482130b4438b9491275e1cb416986e31a1e0b9c65a83130d2e33f48a4847b0212046c78995bf1d2e07a46158c89028a1be460041099a121b8c68783130e5a1cd466e874d115a0bbc59c826b0d2a1cb4397873115ee2f849bc82b30b1a163c615810902c50bbe684838705dd0bd611290ad21890bbe66e826b056649ec6158f4300861e54afb42e78536337216ac5590ab64a8c67e8697196a39dc1d18cdc85a71c5c38a87190516381c37385610b950b4638b9491275e0b4c378872f0d8a337437982d115610b4e37886c519ba1c5ca4893af05a60b4617882ef18860b4465042d38d8a1c5c3b1875d0de62b145558f9908ca2adc0698ab913a20072168c0490d8a0acc61580fd213e0202166c7172b450ac613b828f9916007213dc72f004e0222135cca1054e3372133c72d0e562e5c59d800b1805098660b8c230d2e30b212bc76512e2345a10fcaaf043e49b2080c10105d60cc211ecaaf039903260dc88af1e0a03247c9821a837b099c0de42338066032210cc36124ed080613b820082df028c0e18079081a0a94343837d093205ba100c74b111607fe2eb8bf483eb2ac43798be083cb0ddc66e41dd8c2a3a320ecc71d0e424aac16b8a97244246320ebc413144a55420eac6d32781) (q (ReplayFast.packedGroup 6 0xb8461b401580161b0c0098050801702a403e801d002a004c01c80b3014a139c00580f7010a1e544238f4301a6002400c8cc7194a3314235807e8033557c00c92d3195503de009801d002a01f401c80b3014a139c00582a3010a1e544238cd525a6334a042d0df0109034e64c92d3192d02960048ccd1942041c02180a4816700e403e801d002a004c00484e109b63334650800b020e029604087950f2e3d3c7a187a32abe32d402a83251942002466680a5022a1fbc62140a5814a428c7ab8c6f07d23e346394039803a004c01c84db001601f42708009199a041c04087970f0a1e547a78f870d1600543b187650eba17842b28ca10012333420d839d058a0afc73b8d711f5632fc1118c6f05c20c0c16481951f1a2e64125403980fa007400980090ec61d943ae80b3199a328427a8cfd020e010c2f08ab30aca340c03180388167004c00a801d09ce1a2c05987170e2a1c642e885e101a647ac11a86e881a7002415d8fab18aa31246298c4b2ac2316a059c68b204101f603e80a98e2e15445e8407d803a30ac27084e7002600543699021185a012c03e409f9856012e1518c1c80330024663955f1959005600c8013003a00543698ca0802b00740258019002a1b4c67e4015803a027c273801519d1027e00c804b14560072042c009285231e203fc2252421012e03f801980321d7402587630c99015602a8cbe81071784626404b8e2a00640098719009615f48298e2d010600246158ccd194233a46868d0f020e010c18381fd0a9e05c2025c01d0e2e012c70390030a2a004c0048085185633346508c430113268405740858e2a006438c808389c2172a03ecc2118463054ab08c1680c3002408380fd1871014600482be809715bc00e40198ec61d942aa801901ba039c07489591751006600480511856004c650806119e63224025879d100a0afc0048ccd19d21124183871b0eca4b447928101197e0b7c621831f1d12045400c83fe80a3004c030800b0e5a1cac36e84e100a20214041810701021e5c3ce87a3100a02a40838515015e022403e8c7f190230c4292935b190502266708ce3187a14949ad8ce481071cac004872d0dba15d428a84e10026002c6108c13183e308c0858a93060e07bc041807108d6302c2928c250a8a3ad404f88410de61232042c01300161cb439586dd09c2014400485e1010a02246108c13183e308c60a8a9300e211ac60e82a3182e089405988011f06030c9639665023e0e1c60781a1213502ce1838f2502020b7cab98c0a8113041c040879d100a0224054cc95116631d2044c10701021e547a180090eca1d74231808918fa31ec1518c77045259941c38c5d03424092044c72d0e561b7408380810f2a3d3c270871b033a01f46708ce308d633441518ca9045257941828163070e33ac08f9025034231940598f8d0a8a31c467285fb04061b8c3e44085801631446238c0d00fb07bc224819d00f9014600487650eba118c0098cc5183631e46618c9100961e547a18cc1054632949639665070e318481285e103423132005c00b1842014460a40838e5e1cac39680090eca02a417f86ee80c31cb43958e9900c2139c36e4061802632846748cfd002b30ac0218009199a0c1c64481ef002a151468195c11d5e310a00acc2b0012333408381708027004c00a82950e2a0abc38b806501121afc01c87170e8e1b9a00ac5e100261cac041872d010a0a5480c873100b2034c0c486c3003a090400480f7021213d42e284cb00c2330c60f8c7d1952338463281072c8e227c2d381ed07161eb43ca834d06de00547a1880925ba1a343894061852a06a403081892a8e052408b803b182e303c111906e822f002408b8c6118f242f46524117820e591c3cd87dd033e31749498c768213034c00980832a8e1b0c00e87630e5a1c543ae8719281a132c2e7864d034205e46238c571ffa18fc1c240f781ee0214069801301061b0c00e940d099617140d48061041241cc1e683dd2a8e1d94084812d1fad042603095470e5a1c5c7fe8b1f0dd103de069872b01061cb4aa386c3003a1d8c38a875d0e5e1c6427a864d0996173c0bc8ffd0ddd0216041801d00261344361808481a7020c361801d09ea034c396872b0e5e04642ba866081a713445c54083803a004c12080090ec61d943ae872b0e5e1cc404184e12b7e30ac66680450bc2159486f87950f2e3d3c3d180d31a3a04ac0968c6f18e606547a3818114ed034e1ee8f4f001233340d08c6f052a32d4644889f070e041c0c4929319d23e3463981cf22e6310c7a68cbe8107007404184f4810b1c5c38a93d281070abc00940398e5a1cbc23a85230971004e01c80090e5a1d943988c1d19a601940418299045a3374a8b808919aa004c3478cdf01a6570404240d3983a002466081070e2e335c37682f31876023601f8ab28027334c032808919aa002466081070ec61cb43b2875d0e5e1cc400995c908ea335c4a59545080a21449a7879f0312591a009c0091982041c66985230026254c66b40898e5a1cbc26d8fb6810700e466980090586139c00e4039807200243b1872d0eca1cc46608c1d19be0c240228083058608b4a8f82df25ea2c0c0f34083983a00e414c80050106138400e4083801233040838cdf2bca335201cc00901060b0c01c87150e36330460e800519aa041c022846b003a) (ReplayFast.packedGroup 6 0x4c60b8305066a1ffc3d1880710ca00e417d9395207614f461686e3184900e6398872d0e5e402c28a80b080571cb416f82e3163e306200cc01519ea00640058c272b82309429e8015004a004c60b8305021e1cb43979395066a145440095c91ed211cc61186932a890066ae0801500ca1cb439882df158d005600580250026305c182806f184e043c00e8009057e1374611853f002a0064ae08c250e5e1cc42f089ef181a3da45d081cf019e04ac690401980123054012800b0ec61d943ae872b0e5e0bfc60582eb0ca628ba00ac013003a002415f84dd002a098460b8c23057630540128305003257043718d131816306401587ff0f1500ae7aa8d2e8033002c613853f004a004c60b830500de043c612846f0bc2244c6068f69034200640674015803a002400982bf09ba308c60b8c15044a009496e88ab0fe2302c4288014804b002c0048ccb183633b4012879b0fba1d8c3ae872b005600e4660804b14ee194c03d404b801206846308e1d18f100e60048082805700943cb87a3001200ac0cd8c4c80570624004872d0e5e1cc49a7802b187200fc83080ad198a14549a3402b83121cbc398800927d604ac042402580121cb439787310c523314862900501023eec6488c39008206246268cc100524d3c05f93468033303c0f68c128027004c005872d0e561cc401580391a1201640288019030a0024005802519da004c01580391a12012c00c90c50f3a201414a8ccb0eca018417b8e77073a339c7928c848097002c0158cd880730a8c66c402b8012009400987630e361d943ae803900960a8c02a82df00fa39dc7448387078e0e741e683a307fe01fc6668ca119d231bc17581f91886073c2b2818d005501fe004872d0e56014490a80850e5a1cac3988bff173a508c046407d85be0a8c396872b00fa0144222407d8012333465082e1197d015602582a300720024005802519da004c3b28055088e0f1c73b82f700c233346508cbf044e1fca02ac04b054600e4004802500261cb439580551cee0e741e683a300fa014490a808900fe2e74046cc95089231d2044c009010b31840c88c7880ff1cb4395867517fd01f6004800b19da01ac6668ca119d231bc021830703f2053468786e31a0614f40b8405580960a8c00480130eca00e417b806100aa0092030c72b00a22b0a02ac0090e2e333465080891a1e0c9c0ba404b80720024005802519da0b1436180091982324c02582ed218a1e7c432804300123304396951f01b20c241838569087e4232025cc9300123304862879f10ca010c396872b0e620a045ff82472a3e0364378856880730094009800b00120a5401c8cc1052a0a6466e8051051208b40048ced00960b7c398872d0e5601641208717081e4ebc16b82c705e62dcc61d935f06724012025c72b0e5a2ffc3b1872f0e62545c97a8cd30a720d6201cc0130e2e39dca8e86e8804b009414a8c1c804b004c0258c2b00a21cac39680091836002c6138bff143e1cc402c810f0eca0b1460a80392846091c17f82f72b8239dc612839d074614f460f8c0f060e07e405d40138026027c01280090016015403080130d161d94684808d1a1e1ad467e807f19ba0a5403e405580c2004c04280550d521ad4687808d8112328414a8cdc8113010c18482ed2a3d01560058085050e0184009868b0e5a1cc40128cfd26fa01fca8b8ca10086437c3ca88472a8a340c3718054810b004c04f407f89e6007203ec2ff1942570402190df1a063fd47e74061802600240128ccc80bf0024676872b00be1b24363875d0e5e3b0c13b405f9122224c400879f066e591c223818906ed006664e829519b1004e009801c802b5704aa28c2480271b0c9e6800b80161b0c0098009057e007400a800b0d8613d4268800b00a21cac361801d002a551c00980090e5e1c6400c831f1cee46dc1c1811880331cac3968bff00121c5c3b2872f0e620bdc56194230032325c1ac85250dd9014638b88d1072e47ea00ac01d09b60024028805f002a02140828c78802b004c030801d09b61cb4397807d201e017c02880151632551c083807f0086437c559879b0fba56f408a872f0e622e840c48c8120fa274c671823719f501fe083811500d6136c58c95470e5e1cc464c8545156601046248ba1031231d4b2380d10f3632543ee823713a6327a030c05f00a2004c00e84db00c2021403f80610086437c3cb87a315661fbc61f408580260024042407d80be0144009801d09b6002428a852b00c201f4042ccc71922010c559407d80c201f403fcc99011a30ca03ec04321be1e543cb883b0f4602bc61f854508de13f202fc0510026002402f85150a4614ac64d8cc90112310202fc0510026002c00e84db002a2c64aa380090e5a1cbc03e81152b82017c67b8c9b199212e402190df08d21e543cd88470fba45dc68285570b0603e431d81e91fd6320a03ec05100260184004807d1936332462090c51f4a1fba03ec7630e5a1d94397847500f9014600a8b190ec61cb43b2872f00a2309423a95c10a4601f69a381e680a301440048c1b0152551c3b1875d00fa04547e3858301f20b7c31d8c130c9a2dc41048c1e80fb007426d8c23002630540048c1b18161fbcafe87a480a3007426d8c2308de15140098c150012306c28a852b181602bc30387a08073305433b8c20803300240478c391866)))) (q (q (ReplayFast.packedGroup 6 0x9e45b8839115e2084a3d8fa32b9e2d2a00dc10b01750066418888301b603c4037838c80270d7c42b400795021d2c1408b6f16ae004c59c874b05022e545408733000e48d400d8098800f1d2c5408b9505022dbc59c8b57000e2834399832d065e006400d924d266a230c17089b6803709cc3a58a81172a0a045b78b39000e2ff433286c30dee50f200cc8cd1ace3b2c2a786fd03e2220c06640078e661b0c3a5801d000e0cac197801500323d7400d8ae080272ce45068b950026007401380078296112c3488006804f1ccc361874b065600541818019119a359c765854f004b042c0f880ba80331b0c139869115aa090499a40158e96418c9af8823048220649818ad480271ccc5fe86650012002c83182cf1046209c4108819119220d457083010ede3c2c2268305031e0484007c54f01f5002e16386e90dee4cd444e88cc80131ccc91a8d27103e48dc2a782272325001e41b881915c1000e38c872f0e561d743b287150ec6000c003801d0126002c27684e326fa0022005c72f003a000c049872b25da0462004c5d10bc2009c62d8c550aca2e2c3478c04800f000c00382ad0bc2001c00182b90016002400187630eca1cc43978ea880131cac004800b14ee1cb400780150032004c624867717fd004e001805301421c543978731269e43b401380350026099200cc0030ec61d943ae872f0aca009c644819318dd0056001872f18a6009c63f819318cd003e00187630eba1cac3978e950ca60462005c00b003900262f0801d000e000c00481a3034a4c22004c00f0006031c00380090ec61d943ae872f002601a415c88d1004e1592009c0070006002438a871b018e0a84034400f800e003c2f0801d0e5e000c38a87190016004c01385ce8027000c3b1872d0e2a1d943ae872f0e621c6453685cb02f613942b2400f8ec61d743264007800e007400180930e561cbc08c400b8126000a003d2ed00061c5c38a872b0aae007427684e30aea337466a8007000a1afc3498c0515fe2e2a003c01d2a8e0c9c87f857280070024005800319da01ac00e802500261cb439587310502001c15d82c304821b0c3698cd9000a31ec1828177001e06247dd80390f2a4b7c7a18014801f1cc4395800924ca3364035830518f605dc66d8281001e00fc2248cd10412012453b8aaf1481003e395872f173a2e242ed8a48800f1cac39882810012002c0018ced004a004c39687650eba1cbc0158305001e111c1e383dd08c60cdc14b841b10020d347bf8f83218a02040038041008a4b741b7873d101220541c88fbf18ea311c63f934f00520f54ae4400f804a002c009800300560c14395873105021cbc00c9025070e08a401e800f007e2e745c48a490372050c995400f8ec61cb43b2875d0e5e1cc463a82af191223449078c47269e00a416f800f21c2572463f403f860a01ac3978177089200fc2588b4917cd00fe39587630eba29dc109865317f100f61c3872b190a327444f82af18da34241cf88d119ce11245ce4019804a002c009800300560c140048ced00d606241e68fbb0f2a1e747bf8805066a012c01f8c851166014401e801880a3321418282f903e23404067854f1a161b8c1728cbc807f00940058013000600ac182800919da06247dd879d100a0cd43cf8865007e01442a08fae80a30f340048ced060a06247dd879d100a0cd4025800919da0c140c48fbb0f3a201419a83370e5a48cc8cf4019801233b418281891f761e744028019066900fe004800b000633b4012801300560c140c48fbb0f3a201419a83cd00d605dc459803f00971cb4137403f8012002c0018ced004a004c015830503123eec3ce8805066a006401ec72b0e620a04004800b000633b4012801300560c140c48fbb0f3a201419a8337079a1cb401e8241048e0afc9b08c00807b1cac39882810e5a4fe45578c010d8a017a01cc72b0e620a041828fbb0f3a201419a83370e5a001c0218f2f27f2467a015c00919da32c463b8039007a011401f802b195630d40c495c11f7632bc3cf86430a7a427201ec0810f2a1e743cf8f4f100a219445992fb195232cc01e83cd207a32dc18485430ada4bfc1078170807b40941c3839f20ce317a01ccc77003a002438b87650eba111c1ee8463005602043ce879f100a219497f92fb196e32cc0ea907280571cb43978731007a0104022803f0086312c6558c35191a05a40e78029125a403a00cc72b0e5a0f5a00ac3d7155e09e40e28f070455000e001800b184e0074396875d0e563b0c60e83cd1826190c5fa826917f1000e2f08c0d002a30840128013182e0c14037800b184e043c3978731269e00646148003185a150c01585150a2e147c6128c0b146609749f585e51822047c0958d231e81000e0058c270026305c0378025060a005439780191852307400e87150e361cac00184f902321b4c2e285af20e60ef481240038016309c0098c1700de00941828015003230a460e801d0e2e1c5461188dd0a7e41cc60f8003182500ae60e85e1181a00940098c17060a002c613810f0e5a1cbc9ca856905be217c43180291f06201460a83371d66111c1c39024803305dc6094015804a00540328019181600ac0098c17060a002c613810f0e5a1cbc19a87ff0f4600e4128804b0a2a14648078e911849012e3b280090032002c6138025021e005460580650056) (q (ReplayFast.packedGroup 6 0x1d40048b3900ea0074013800900f62a0411980bb1f3249b4456813f102a014c98440bb804e01d4004807b0066001a03dc02b0d3d01d62ed831700cf510400e4039a4c60072013c0091801005e11c84b70381005683f801c8023358c014400b8aea055c00587671fa5002e03385788013002409a80268013004401382df0cde1d2c00b801d0a76551c378807500721b0c36282331d9250e45928bd9170e176c3328a5d012600245b080a106fe43e42e9917b09e90026210834d0012002c195801480731bc400b80270a76004416f9439164a2f644ea8b870e9a108445788ad116e10fc45f8821102a20e42a7803916c242bca75947b1cf23e8c0f581f680731064136803901fd005e00b807500f6551c05d801107d902ee01381b9115e21d41ad8b2d05ae447c20d81b3121e1bdc37584fb21de0284014407b8022285200bc01700ea004403d866f0bb60f4a03dc0330792009c20881b9115e00442bd83411ade540420d825a802f004450a86f1037222dc41c88ad1cfe004401382df170e493ca3d8fa3002e153c08581f10612275405d40758812004600e802722d2009c1198221037222bc05f80110e9604fc0a481550d8209042bc807b0316019e05f85751d5644e4371921a802308cc11081b9115e009c008835b22d204fc360824104c5004611081b9115e009c83f823310423c1400889e6809b34ec03a40278de6009c56287331222245c3a58033050214ec1e381b9116a223c45788211e0a22b446884471782059c55c8a8b2a823e4c02686f104862aac03382731d120a24146837315821954392871d035a1a74a7686f70df6049423886eb150e038c061850b0ffa1fdc01483330596187c9918e451c9a106c0e84067809a0e1c002865121e6418c0d98123083605cca29865921d653b42c88028804f1bcc337816d04a606e4337803300ce032410d8b63004e2b12033c0c70de62ae4033866f0bba0c5a063c067018e1bcc51b8a85122e176c1ad8749156226642c98fef02a2023a063c66f070e074a059c5db062d019e7768627081a02cc30a861b0c1e019c01440b3a3060aa4059801f081a347c118822106b6072c041406786ca0d6c0dc8a9929e6019a059c0332306103430d866f247a08841418270816350e43a640afa46200a2056c77900d102a66a88428814b108c4d9911f0ba63712050c1c70c1e0b5c1df913b288e29bc507409f89e2007204dc0bf05ae215c7b1807513ba097c19d89bd03b500467c98ec104820042001c00304f90266001944a811f000c06f408d8006506a044c003089d0216001927e8107000c82240818006114203fc0031a2101f60018dde80f7000c747407380064f72035c003025d01a600191fc80cb000c7f4406180061da202fc0030e51014e0b5830080a33ae435885592239012e0019387151901261a68421115e22b445b8f051cfe205441c813326824bdc180942b089a1be437d8f9503f60cbc0d54039955e487c3c7402b80063b42014c03900520f7c5c74029805600a201ec2d724ae0de423c8329041900ae015803d0de62ada015c049007200f401586f1179e14a405f8b6907c60844855404980722cc4020d241003900f65f680391dc200ae02986f314d600ac31d8bf30092012c020402b80be00f459880510c322fcc01c8beb0ee600ac0398ee680a301840288bda80c3017c01e8bf300822cba028c05f007a2cc401c87730c2a29ac0288bf280bf1bcc029c05317d62adc09a8bdb14d6084c5f98053156e04d40208367083225f40a193f516d201d45984059869a1084406405583321132029cab7000600e43b981dc80a300aca02404b87363b1a024c03d1661010621080410092297c02588351186113431f92f680971084782882126e23b9c025824102820144225832b05da28c420c82f726d20b5c5214051842a20dc41988191cfe2ddc7a992f680973b9c0a09371009a090446f84210e760d3401c92331ace1134310822b106e20645bb81b50b1a504c339865b14ce549c534404988423b1c7798837103201160c78b76808310844f98bdf14ca50140a188091e0a12cc73f883526824bdc225844d062607c42a7810b034d00fe16e801c807b00e45f686d727aa00e2013c34f004d00e601c809b00662bcc5f889fd00722fb401f81b900ea22bc5b48f05069e0dac120803d0de22f3a01fcbf100722fb41108788807300e45c78bf10276000c5f8803f166206e44578f0500662bcc32f81bd11fe090412a836b0696411201fcbf3070e2fc432f81bd021a00cc01c842113f22bcc55b8315043a208c41b88c5065e11349a092f703e21bdc2a78137128244743ee82c72aee2da4206803f04820a942f9816f0c36149c0f1403fa9f2064c31f8d6c807300e45f686f3156e010401f803317e214ec5758341006604746f580bf1b7a5402020cbf10a7606e445788d1007e2fcc020824113161b0409f86f122d22d7a020c341097600e43c4403f807e0d0401c82d721021e2201fc09b007300a45f8896f007200fc00e403997e2197c0de827f11fe2fac01c86c3271a175c1878bda80732fc40a98b310cbe06f447f8bf31f32087c55788af17b609047829405054a4c6c2f98a6b0c3600e41cb849905522b8c01d403f8cbe03bc9db83450cfa0954160403da2b60fc201cc65f08fd00ae4048e7f296a4bda014c03315e5) (ReplayFast.packedGroup 6 0x1d5c92083cf1d4a48ecad9800902a2018c3a4811d0b26403403c80650109002603c9384800f047403f400592aa0072001c0050056001c0014005802610340048097000a186c32f9547276e005401a8021006e070c05881c1019a3b4c16c92af08f2015c03580510b99005632f840d085e007c367850909320052002c40d06b60014aa380130012025c32f82190c3600fc041400580520d6c03980048053197c009400580260014aa38077081a070c00fc65f238e1a1c256803b137a031c16d93a6802b016c7034009801e0162003c00f0126003c342807e800b003c0494003801e024c30d8005000602b2002c0690ef2014c0248077038606cc1dd80050c3e005c013810711e61cec32a85d910f2001c4638b330eda1bdc05b400581c60022001d36f001e013420682192a8e000c072801f03c607845a391d701aa0a4401483ff080602040448a13000a0aa454f80790176005424c86dd17ae0af2002c0d5203e001438e810505161732002c007203e284c06a80a101ea011c02f803702a2197c86c804f000a04c4298842b2419013e267823e808f01e401d808f08ee016a014c00f2a8e1c944de805b093201fa00fc0e5001e103428291d68007003c206954703c62d1c0019003003e02d404940059bd2001402386972456379200fc40d0432021c06080d106c606c2001c40d001e551c5a381e30012000c07f80e10862081c0608c450382033c7034003881a551c0f08b4703c6086400f81130222000c0448a13009a54bc1fa840d168e078410c9547005204ac0468e070e3a173a014c08f00f2381c37386a30d660b0a001c40d2a8e078c0f08b47003e044c070821907fe1174392836321a2000c703401f801e551c02680f901820344507845f06c626f4016820b02d1002606c8009014e037407380e901d6007c014802b1751002620680d900c2013400480f1005203ec2b191be809b103416c840308021c94935400981b20134206821903c607845a38b55137a00ec201800901b604ac1548057041203ec00381110dca01ac1d086ac809b037c07780fa807f2f4c59e8686802701fc007c0b3013204240df81c30026003c026801f23023d9c02740138166026401f8109038606fc00f86150cfe103416b83fd2b0e1c9c392835b175e488400983ab270e42248c68920807f53a4059810906b6038c0d98099003e043443b88c50152135c27d86f721de00fc5c4934100cd043676a80b306aa0a041a5810901324d94009c01f0025042633f892d0121041e30f8027002e1cec1a6858b1dae3bda059c67f01660242027c04f119d02ce16b80bf0c3601a48408779010202ca014c0e301b200a2052c03d014a00cc03d83af0501041607a80e501d635aa081c13500fd04061e181cc81ff179431c40298c0600a207dc605005103de285802881e3143c01440ef8a2200a2071c1c70051037e2d0802881b7168c01440d98c1e00a2069c59b0051034620383ea818f08d4063405180a24822067c7450fd502c620680b0819b10349bd40039faa000a064c06d0369031e14281ae817719ac1f040b7ab4634a2059d571129d0196081806481630d8c3174007800e29da052c007036d02860038c04812f001c0a74093800e0f6a048c0070cc101fe003844480f7001c5ce4067800e2caa02cc0071585014e0038bf88093001c604403f800e2fa201ec00716e5009e0038b42802f001c5f2401589a61404a54400f87f24d52004d3130051001e004800700174a7c00e40098012001c00a8466801304d4003c007021a003a003c0070012141a003c00f021a019c00784190466002400e8093007e009c30a89590092005c12f800b000e028401e82a906fe26f4467855d240211ec8e6823c8093090400bc00f003a009c20c89590c2a00fc00b8007801e106411980091502001c5b780910161001e00480071801002e22a800a800f00cc0048006802f005c050885706be0292013c027001207fa01fc01d0126003c119800906820f7405b95471ade1174485824104a2097c11e86c3058600fc6b88fdf202100fe1548079086d009e00e8009001e025c5f0400f8e96009c0298059001e012454e400f80a601645ef80270bba0074931800f0dea2962007c05300b200fc119802702760904557954704aa007491284a7023e498c5ef85dd00f62e240078bcc80f700fc013813b048208cc00e8aaf2a8e489424a81c880b3009c00e88ff10a6498c2ed85d700a61d2c02c807b145e05244ca407b80fe1bd44ca8a5a80b3007401388ff10a6047c931805900f501fe0a483d880f7176c013803f0276090402982330e962ad40078a9080b3014c37a815a807f009c01f8059004d014e013827f00a501d6931841480a701d4013823300a63e644578f05027a01d40298f99115e3c1401382330276016432f81bd11fe090412a836b0696020a02cc0390829014e013807500a608cc02c85db11a2290432f81bd003a1b0c9c6881d22f901663f382410bb61b0c9c6865f037a0074931917d023e4544007c82b043a53e402c93f90612003a03ac027003a498c4984053803a009c024d2630ad5009e0fa869f0c2a009c03f869f004e103403a8959003a02cc23380178c2a0aa4206943f0aea347c00b8079207a11fa013c0750d3e18ec119800900f6009c39980530bb628fc51a88e3148e012405d874c80a7))) (q (ReplayFast.packedGroup 6 0x42a7830903f6042c00c86fc800700cc0168007000600240a18be7000e0024001814300a6002c5948045000e000c004814300a6206441b80548017001c00480030286014c2108b288013016c57a800b005a1764004400b800e06240058387000604fc02d805915ea1d7c3b0800f0332063c5788035220600446e9400b805a2b3a004c00700522bc2001c013006600240028b01000e00cc0018009031202fc30d8622800700240018009007e0104013802d0066004c006802b009a0b7c57a801505e2002c7008d351b0a37f402180fd235e1f8c3d280aa802b004c0198af5000e002401f841905fa02e4013802d0066004c006802b009a062400a81690256022a00ac02d0066004c006802b009a002c6e0400d800e0024aa38033005a062400a833b008200fc030805f10ae00340ec872506c6488421493eb20d22cdc05740158012000c00492ab005e3d8c02e82d72a8e02c47fe813908ea11ec801809e801300cc02d801315ea29f457e80470dea2bb4016800901ad004e0098015000e00b42ec8b28802b016c009802d1669004e003801300a6176402d803a80273b9c4048f05102a20d400980150bb2016c5fd4015800e3b9c7828835101220545f3801396ee10840b0400b8426011a000c01d005a00040058b39000a01d2005c00b000300cc0098001008d004e00e80010066004c010801714760b7c02d8af50012293a009c001006629f4009800515ed004e00980211475004e0018af50af60026109801e800300c400d80130dee009400d86f70002004c00486910046230c39c834d102e0e44003805b00a6005401b95b9101250140108048802b001c0298489009e00ec00a8ef4806f001c029858d025209d40378657069a0e1c0258241049216a4061836d0fee20246978f772aee00f4006803680971fb49b840238002006c39c834d0cae229c7828ee7000e16a4029401b801201bc009801a8013004c000834d0df21bec0118ecf16120022011c001069a012c02d803b1d960054011404b80261bdc012c41b007a135c03240238de2013a009c6f300030004025801300021bdc4a082c7004a20247bb9577006e008c32f911d00a2120c0ac805700f900969b88241002643da000c001069a1ce4031869504ea00945bb80671daa22549b88ee7048a01a491b806b03f604a4a4180c90f8a1634795814680d7063c77340698002018c0338ed5272d019e39c86fb0df2000434a802516ee10841a68837118a113422592f703e20cbc176836b10121c4c094819301d90096210802480c710841a68ecf004b205c40c8f05106e4dda006d2ab09ae43e416b80630e4a2a5a000c0010096001401e4001869a1bec39c8421003601b4000800d018a0e4ca7c8819049a20dc3f195750895006e02b8421069a1be437d8739004a3b3c5bb869502d6019c30e801b106a229c2c485ce8037113400d844a80cf48cc91b801b83da006a012c7911032232441b8771089a009422540098cae0d34210873900120e3c76581f11036206444788370d3a112c038801a801f176400740278566009a020c29b004d00fe1538026805f0ab40134021805e009a005c0270de619bc019802102022a144b68acf007e085c0058b06806b1d7c9384031802e0072015c02b15a20102011c0350062008c03c82db0dd1002e005809a80cb002c04e406380164602030c00b03b5017e00580bc80075374001405baa2a000a02cc8970005015e3a0800280a7002c5c44051801626a2027c00b170d0136005843c8097002c5ca404980162922023c00b15b501060058adc807f002c589403d80162a5201dc00b172100de0058b50805f0f8c00140118016000c0d9841b0c7610f423c8acd01c6187c00894d3118621d43a085cf0b1217aa016c041000500ae0058ac9159500a60058b8908422b32013c01d255a000a010c3cf0005007e00a9232802f1b6c00140138dae000a007c0cb15e9002e1ef8003800e000c049801d000625540484003803a002c03f800f0066000c005807f1a860292001c00300660e640058deb00fd000e005807f00060292008c20901fd002e009801f04b2000c00b804904fe014c005861f00224ca427d849f0039004643c88c702ba054c013400b8cbe03dc008906d09ee0a2c11d800a80270eec03d801f0092096420f805900420bb417480131f4500869af82e51a4d007e001803c802b187430f801080271e4c831400b81a6049a004c34d0e76359a003c0070016040a003c007061a0f8c00391270ebe08bc9f786d10029001e0048741000e007c776838127fe05942c986171ce600b449b80070e823bb41c0801f00120f7c00985cf203a039c07980e101ea04d45028349012a40a402582870da20afa009c02d0042164c30b8e73126e001c3a08eed0702007c004855f2252004c36887530ec204d45028f5100960a1c8e1943d1552420c95b8f7903c5008600387411dda0e0400f877329f6249430840138146029c009401f801200bc4734015a4be44b411780090e82001c1f2400980123b842e48741000e164c00a8381221640a424d80f5203a531a00ac6d7045d002677086850b921d04003875525c61b2c32e83f70ec208bc8f486810d060d5c1d49094800f001c3fa80088027039c416400980121a140034009823a024a003c0090ebe1d5c0034009a24e001c85880630b26) (q (ReplayFast.packedGroup 1 0xe41a94005800a00060018033147629e4000802d148100060248001027e0f4c8b483168003108477388091e0a39fc40a883526824bdc5bb844b089a) (ReplayFast.packedGroup 0 0x1d002e008400280030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36385 : (runProg 6 (evenMask 217) (s36385,get4 s36385 0) p36385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h54 h56 h64 h78 h80 h84 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36385 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z745 71),(R Z4647 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1497 u125 125),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2344 u125 125),(R Z7414 u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3754,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z943,Z5209,Z943,Z943⟩,⟨(R u65 Z1703 65),(R Z6322 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2607 u118 118)⟩,⟨⟨(R u7 Z337 7),Z4214,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,Z5421,Z1129,Z1129⟩,⟨Z1898,Z6654,Z1898,Z1898⟩,(R Z2850 u56 56)⟩,⟨⟨(R u107 Z532 107),Z4396,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1338,(R (R Z5597 u36 36) u127 127),Z1338,Z1338⟩,⟨(R Z2079 u120 120),Z6931,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z784 u14 14),(R (R Z4722 u56 56) u120 120),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1560,Z5998,Z1560,Z1560⟩,⟨Z2411,(R Z7491 u28 28),Z2411,Z2411⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3825,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),(R Z5253 u36 36),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1751,Z6394,Z1751,Z1751⟩,Z2642⟩,⟨⟨(R u1 Z389 1),Z4260,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),(R (R Z5453 u36 36) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u54 Z1940 54),Z6748,(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u121 Z2957 121)⟩,⟨⟨Z575,Z4444,Z575,Z575⟩,⟨Z1374,(R Z5652 u127 127),Z1374,Z1374⟩,⟨(R u121 Z2126 121),Z6986,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R (R Z4810 u56 56) u120 120),Z864,Z864⟩,⟨(R Z1603 u127 127),Z6078,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2463,(R Z7595 u28 28),Z2463,Z2463⟩⟩,⟨⟨Z296,Z3881,Z296,Z296⟩,⟨(R u84 Z1020 84),(R (R Z5304 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1788 u36 36),(R Z6494 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2664⟩,⟨⟨Z450,Z4306,Z450,Z450⟩,⟨(R u84 Z1219 84),(R Z5502 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1986 7),(R Z6808 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u78 Z629 78),(R (R (R Z4504 u36 36) u56 56) u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u84 Z1422 84),(R (R Z5697 u36 36) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2230 107),(R Z7073 u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3692,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z903 84),Z4862,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1655 u80 80),Z6190,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2541 121),(R Z7748 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4023,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1077,(R Z5356 u36 36),Z1077,Z1077⟩,⟨Z1850,Z6570,Z1850,Z1850⟩,(R u117 Z2758 117)⟩,⟨⟨(R u78 Z483 78),Z4346,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1279 121),(R (R Z5539 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2022 71),(R Z6891 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3203 126)⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4559,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1439,(R (R Z5776 u56 56) u120 120),Z1439,Z1439⟩,⟨(R u44 (R (R Z2266 u36 36) u43 43) 44),(R Z7248 u28 28),(R u44 (R (R Z2266 u36 36) u43 43) 44),(R u44 (R (R Z2266 u36 36) u43 43) 44)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3563,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R Z4670 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1533 126),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2377 126),(R Z7425 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u84 Z181 84),Z3776,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z948 84),Z5222,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1729,(R Z6342 u80 80),Z1729,Z1729⟩,(R Z2612 u118 118)⟩,⟨⟨(R u7 Z341 7),Z4227,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z5429,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u117 Z1903 117),Z6682,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2939 57)⟩,⟨⟨Z546,Z4414,Z546,Z546⟩,⟨Z1358,(R (R Z5614 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2083,Z6947,Z2083,Z2083⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3609,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1574,Z6018,Z1574,Z1574⟩,⟨(R Z2427 u43 43),(R Z7526 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨Z247,Z3837,Z247,Z247⟩,⟨(R u84 Z1008 84),Z5261,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1755,Z6414,Z1755,Z1755⟩,Z2649⟩,⟨⟨(R u1 Z402 1),Z4271,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1175 71),(R (R Z5470 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1961,Z6755,Z1961,Z1961⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z4460 u56 56) u120 120),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1379,(R Z5666 u36 36),Z1379,Z1379⟩,⟨(R u44 Z2140 44),(R Z6996 u28 28),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z884,(R (R Z4835 u56 56) u120 120),Z884,Z884⟩,⟨Z1614,Z6114,Z1614,Z1614⟩,⟨(R Z2501 u108 108),(R Z7646 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u7 Z305 7),Z3886,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1044,Z5313,Z1044,Z1044⟩,⟨Z1792,Z6510,Z1792,Z1792⟩,(R (R (R Z2691 u20 20) u36 36) u56 56)⟩,⟨⟨(R u78 Z467 78),Z4315,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1232 u120 120),(R Z5509 u36 36),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1993 7),(R Z6842 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z641,Z4515,Z641,Z641⟩,⟨Z1426,(R (R Z5707 u36 36) u127 127),Z1426,Z1426⟩,⟨(R u107 Z2235 107),(R Z7108 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3427⟩⟩,⟨⟨⟨Z88,Z3713,Z88,Z88⟩,⟨Z907,Z4878,Z907,Z907⟩,⟨Z1659,Z6206,Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z7754 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4039 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u54 Z1083 54),(R (R Z5362 u36 36) u127 127),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1857,Z6594,Z1857,Z1857⟩,(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨⟨Z490,(R (R Z4358 u56 56) u120 120),Z490,Z490⟩,⟨Z1296,(R (R Z5563 u56 56) u120 120),Z1296,Z1296⟩,⟨(R (R Z2053 u36 36) u56 56),Z6895,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z705,(R (R Z4579 u56 56) u120 120),Z705,Z705⟩,⟨Z1461,(R Z5788 u127 127),Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7256 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3569,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z775,(R (R Z4683 u56 56) u120 120),Z775,Z775⟩,⟨(R u126 Z1541 126),Z5966,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2386 126),(R (R Z7447 u28 28) u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u84 Z186 84),Z3795,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z969,Z5237,Z969,Z969⟩,⟨Z1739,Z6358,Z1739,Z1739⟩,Z2620⟩,⟨⟨(R u71 Z361 71),(R (R Z4241 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),Z5437,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u117 Z1914 117),Z6713,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2947 57)⟩,⟨⟨Z551,(R Z4421 u36 36),Z551,Z551⟩,⟨(R Z1364 u28 28),(R (R Z5635 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2100 57),(R Z6961 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),Z4776,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1582,(R Z6042 u80 80),Z1582,Z1582⟩,⟨(R u107 Z2432 107),(R Z7578 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R Z271 u14 14),Z3860,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u84 Z1012 84),(R (R Z5274 u56 56) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1759,Z6430,Z1759,Z1759⟩,Z2656⟩,⟨⟨(R u65 Z422 65),Z4276,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),(R (R Z5485 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1971 u118 118),(R Z6769 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4473 u36 36),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1386,(R (R (R Z5684 u36 36) u56 56) u120 120),Z1386,Z1386⟩,⟨Z2180,Z7006,Z2180,Z2180⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z891 84),(R Z4844 u36 36),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1634,Z6134,Z1634,Z1634⟩,⟨(R (R Z2505 u80 80) u108 108),Z7655,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩⟩,⟨⟨(R u7 Z310 7),Z3990,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u117 Z1053 117),(R Z5326 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u107 Z1799 107),(R Z6534 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u84 Z2701 84)⟩,⟨⟨(R u78 Z473 78),Z4327,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u57 Z1248 57),(R (R Z5518 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2007 71),Z6851,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3104⟩,⟨⟨(R u78 Z684 78),Z4532,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1430,(R (R Z5735 u56 56) u120 120),Z1430,Z1430⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z7192 u28 28) u80 80),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3732,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z915,(R (R Z4891 u56 56) u120 120),Z915,Z915⟩,⟨(R u1 Z1674 1),Z6258,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u54 Z2561 54),(R Z7768 u28 28),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u71 Z329 71),Z4191,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,(R Z5381 u127 127),Z1105,Z1105⟩,⟨(R Z1866 u108 108),Z6618,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨(R Z515 u43 43),Z4364,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5576 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2058,Z6900,Z2058,Z2058⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z714 7),(R Z4587 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5835 u56 56) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z7314,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3575,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z780 u14 14),(R Z4691 u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5982,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z7456 u80 80),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3821,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1000 84),(R Z5246 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1744,Z6374,Z1744,Z1744⟩,Z2634⟩,⟨⟨(R u71 Z367 71),Z4246,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1161 71),(R Z5447 u36 36),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1928,(R Z6721 u28 28),Z1928,Z1928⟩,(R u121 Z2952 121)⟩,⟨⟨(R u44 Z559 44),Z4432,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1369,(R Z5642 u127 127),Z1369,Z1369⟩,⟨(R u121 Z2119 121),Z6974,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3619,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),Z4782,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1591,Z6058,Z1591,Z1591⟩,⟨(R Z2451 u127 127),(R Z7590 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u78 Z290 78),Z3866,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1016 84),(R (R Z5295 u56 56) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1763,Z6450,Z1763,Z1763⟩,Z2660⟩,⟨⟨(R u65 Z430 65),Z4291,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5496 u56 56) u120 120),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R Z1976 u118 118),(R Z6791 u80 80),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z621 u14 14),(R Z4494 u36 36),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1391,(R (R Z5692 u36 36) u127 127),Z1391,Z1391⟩,⟨Z2187,Z7026,Z2187,Z2187⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,Z4849,Z897,Z897⟩,⟨Z1643,Z6162,Z1643,Z1643⟩,⟨(R u57 Z2515 57),(R Z7735 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3999,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1064 117),(R Z5339 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1814,(R Z6550 u28 28),Z1814,Z1814⟩,(R u84 Z2708 84)⟩,⟨⟨(R u78 Z479 78),Z4332,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u121 Z1271 121),(R (R (R Z5529 u36 36) u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2016 71),Z6887,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3121 u108 108)⟩,⟨⟨(R u78 Z695 78),(R (R Z4543 u56 56) u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u84 Z1434 84),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 Z2255 44),(R Z7200 u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3739,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u20 20),(R (R (R Z4902 u56 56) u120 120) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1695 65),(R Z6306 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2584 u58 58)⟩,⟨⟨(R u71 Z333 71),Z4199,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1125 u118 118),(R (R Z5409 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1870 u108 108),Z6634,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2842⟩,⟨⟨(R u107 Z523 107),Z4379,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1326,(R Z5588 u36 36),Z1326,Z1326⟩,⟨Z2071,(R Z6922 u28 28),Z2071,Z2071⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u7 Z722 7),(R (R Z4637 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1487,(R (R Z5850 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2334,(R Z7356 u28 28),Z2334,Z2334⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3548,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),Z4651,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1498 u125 125),(R Z5862 u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2345 u125 125),(R Z7418 u80 80),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3756,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z944 84),Z5211,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1704 65),(R Z6326 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2608 u118 118)⟩,⟨⟨(R u7 Z338 7),Z4215,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),Z5424,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1899,Z6666,Z1899,Z1899⟩,(R u117 Z2863 117)⟩,⟨⟨(R u107 Z535 107),Z4399,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1339,Z5598,Z1339,Z1339⟩,⟨(R Z2080 u120 120),(R (R Z6936 u28 28) u80 80),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3593,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,(R (R Z4723 u56 56) u120 120),Z811,Z811⟩,⟨Z1562,Z6002,Z1562,Z1562⟩,⟨Z2417,(R Z7502 u28 28),Z2417,Z2417⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1005 84),(R (R (R Z5255 u36 36) u56 56) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1752,Z6398,Z1752,Z1752⟩,Z2644⟩,⟨⟨(R u1 Z392 1),Z4263,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),Z5458,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1951,(R Z6749 u80 80),Z1951,Z1951⟩,(R u121 Z2961 121)⟩,⟨⟨Z580,Z4447,Z580,Z580⟩,⟨Z1375,(R Z5655 u36 36),Z1375,Z1375⟩,⟨(R u121 Z2128 121),(R Z6992 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z873,(R (R Z4823 u56 56) u120 120),Z873,Z873⟩,⟨(R Z1604 u127 127),Z6094,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u44 Z2472 44),(R Z7596 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u7 Z302 7),Z3882,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1021 84),(R (R Z5310 u56 56) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6498,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,Z2666⟩,⟨⟨Z456,Z4308,Z456,Z456⟩,⟨(R u84 Z1220 84),(R (R Z5506 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1987 7),Z6818,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u78 Z631 78),(R Z4506 u36 36),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1423,(R (R (R Z5699 u36 36) u56 56) u120 120),Z1423,Z1423⟩,⟨(R u107 Z2232 107),(R Z7077 u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3694,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z904 84),(R (R Z4865 u56 56) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1656 u80 80),(R Z6194 u28 28),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2542 121),(R Z7749 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4025,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1079,(R Z5357 u36 36),Z1079,Z1079⟩,⟨Z1851,Z6574,Z1851,Z1851⟩,(R u117 Z2761 117)⟩,⟨⟨(R u78 Z484 78),Z4347,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u121 Z1280 121),(R (R Z5548 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2023 71),Z6892,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4566,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u84 Z1440 84),(R (R Z5780 u56 56) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u44 (R (R Z2267 u36 36) u43 43) 44),(R Z7249 u28 28),(R u44 (R (R Z2267 u36 36) u43 43) 44),(R u44 (R (R Z2267 u36 36) u43 43) 44)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3564,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z754 u80 80),Z4674,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u126 Z1535 126),Z5954,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2380 126),(R Z7431 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u84 Z183 84),Z3780,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z950 84),(R (R Z5232 u56 56) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1734 u36 36),(R Z6346 u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2613⟩,⟨⟨(R u7 Z342 7),Z4228,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),(R Z5431 u36 36),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u117 Z1905 117),Z6686,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2940 57)⟩,⟨⟨Z547,Z4416,Z547,Z547⟩,⟨Z1361,Z5615,Z1361,Z1361⟩,⟨(R u57 Z2089 57),Z6950,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3610,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z825 1),(R Z4730 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1579,Z6022,Z1579,Z1579⟩,⟨(R u107 Z2428 107),(R Z7529 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R Z268 u14 14),Z3854,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1009 84),(R (R Z5265 u56 56) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1756,Z6418,Z1756,Z1756⟩,Z2651⟩,⟨⟨(R u65 Z415 65),Z4272,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,Z5471,Z1182,Z1182⟩,⟨Z1963,Z6757,Z1963,Z1963⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4462,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1381,(R (R (R Z5669 u36 36) u56 56) u120 120),Z1381,Z1381⟩,⟨(R u44 Z2151 44),(R Z6998 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z885 u20 20),(R Z4839 u36 36),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6118,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z7647 u28 28),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩⟩,⟨⟨(R u7 Z306 7),Z3982,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1046 u53 53),Z5314,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u107 Z1793 107),Z6514,(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2694⟩,⟨⟨Z469,Z4316,Z469,Z469⟩,⟨Z1235,Z5511,Z1235,Z1235⟩,⟨(R u7 Z1995 7),(R Z6843 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3071⟩,⟨⟨Z644,Z4523,Z644,Z644⟩,⟨Z1427,(R (R Z5714 u56 56) u120 120),Z1427,Z1427⟩,⟨(R (R u107 Z2236 107) u108 108),Z7112,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3725,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z908,(R (R Z4880 u56 56) u120 120),Z908,Z908⟩,⟨(R u1 Z1663 1),Z6210,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7757 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4042,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1088,Z5365,Z1088,Z1088⟩,⟨Z1860,Z6598,Z1860,Z1860⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨Z493,(R (R Z4359 u56 56) u120 120),Z493,Z493⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5569 u56 56) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2054 u56 56),Z6896,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3231⟩,⟨⟨(R u7 Z707 7),Z4582,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5820 u56 56) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7260,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3570,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z777,(R (R Z4684 u56 56) u120 120),Z777,Z777⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5970 u80 80),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u126 Z2388 126),(R (R Z7448 u28 28) u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u84 Z187 84),Z3799,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z997 84),Z5240,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1740,(R Z6362 u28 28),Z1740,Z1740⟩,Z2623⟩,⟨⟨(R u71 Z363 71),(R (R Z4242 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R (R Z5440 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1919,Z6717,Z1919,Z1919⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u44 Z553 44),Z4427,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R Z1365 u28 28),(R Z5637 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6965,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),Z4777,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1584,Z6046,Z1584,Z1584⟩,⟨(R u107 Z2434 107),Z7587,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u78 Z287 78),Z3861,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1013 84),Z5275,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1760,Z6438,Z1760,Z1760⟩,Z2657⟩,⟨⟨(R u65 Z424 65),Z4283,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5488,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R Z1973 u118 118),(R (R Z6783 u28 28) u80 80),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3019 57)⟩,⟨⟨Z599,(R Z4474 u36 36),Z599,Z599⟩,⟨Z1388,(R Z5687 u36 36),Z1388,Z1388⟩,⟨(R Z2183 u108 108),Z7016,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z892 84),(R (R (R Z4846 u36 36) u56 56) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1637,Z6138,Z1637,Z1637⟩,⟨(R (R Z2506 u80 80) u108 108),Z7657,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩⟩,⟨⟨(R u7 Z312 7),Z3995,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1054,Z5327,Z1054,Z1054⟩,⟨(R u107 Z1802 107),(R Z6538 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u84 Z2702 84)⟩,⟨⟨Z476,Z4328,Z476,Z476⟩,⟨(R u121 Z1265 121),Z5519,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2010 71),Z6884,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z3118 u108 108)⟩,⟨⟨(R u78 Z685 78),Z4534,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u84 Z1431 84),(R (R Z5740 u56 56) u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z7193 u80 80),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3733,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,Z4892,Z917,Z917⟩,⟨(R u65 Z1689 65),Z6286,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u54 Z2567 54),Z7781,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z330 71),Z4192,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R (R Z5394 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1867,Z6622,Z1867,Z1867⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R Z517 u43 43),(R Z4367 u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1316,(R (R Z5584 u56 56) u120 120),Z1316,Z1316⟩,⟨Z2061,Z6911,Z2061,Z2061⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z716 7),Z4621,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1475,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1475,Z1475⟩,⟨Z2325,(R Z7322 u28 28),Z2325,Z2325⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3577,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z781 u14 14),(R (R Z4698 u56 56) u120 120),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1553,Z5986,Z1553,Z1553⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7458 u80 80),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3822,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5247 u36 36),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1746,Z6378,Z1746,Z1746⟩,Z2635⟩,⟨⟨(R u71 Z370 71),Z4248,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),(R Z5448 u36 36),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1931,Z6725,Z1931,Z1931⟩,(R u121 Z2953 121)⟩,⟨⟨(R u44 Z561 44),Z4439,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1370,(R (R Z5644 u56 56) u120 120),Z1370,Z1370⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6976,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R (R Z4796 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1600,(R Z6062 u28 28),Z1600,Z1600⟩,⟨Z2454,(R Z7591 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R u78 Z291 78),Z3868,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z1017 84),Z5296,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1764,(R Z6454 u28 28),Z1764,Z1764⟩,Z2661⟩,⟨⟨(R u65 Z431 65),(R (R Z4302 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),Z5497,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1977,Z6794,Z1977,Z1977⟩,(R u57 Z3031 57)⟩,⟨⟨Z625,(R (R (R Z4501 u36 36) u56 56) u120 120),Z625,Z625⟩,⟨Z1392,(R Z5693 u36 36),Z1392,Z1392⟩,⟨(R Z2188 u108 108),(R Z7043 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z899,Z4852,Z899,Z899⟩,⟨Z1650,Z6166,Z1650,Z1650⟩,⟨(R u57 Z2521 57),(R Z7739 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4002 u36 36),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1067 117),(R (R Z5349 u56 56) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1845,(R Z6558 u28 28),Z1845,Z1845⟩,(R u84 Z2712 84)⟩,⟨⟨Z480,Z4339,Z480,Z480⟩,⟨(R u121 Z1274 121),(R Z5530 u36 36),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2018 71),Z6888,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3123 u108 108)⟩,⟨⟨(R u78 Z696 78),Z4546,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u84 Z1435 84),(R (R Z5765 u56 56) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2258 44),(R Z7205 u28 28),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3471⟩⟩,⟨⟨⟨Z141,Z3741,Z141,Z141⟩,⟨(R Z940 u20 20),Z5197,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1698 65),(R (R Z6310 u28 28) u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2589⟩,⟨⟨Z334,Z4210,Z334,Z334⟩,⟨(R Z1126 u118 118),(R (R Z5415 u56 56) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1871,Z6642,Z1871,Z1871⟩,Z2843⟩,⟨⟨Z525,Z4383,Z525,Z525⟩,⟨Z1328,(R Z5592 u36 36),Z1328,Z1328⟩,⟨Z2074,Z6923,Z2074,Z2074⟩,Z3317⟩,⟨⟨(R u7 Z723 7),(R (R Z4639 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1490,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1490,Z1490⟩,⟨Z2336,(R Z7357 u28 28),Z2336,Z2336⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R (R Z4662 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1499 u125 125),(R (R Z5866 u56 56) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2346 u125 125),(R Z7421 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3757,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z945 84),(R (R Z5219 u56 56) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1706,(R Z6330 u80 80),Z1706,Z1706⟩,Z2610⟩,⟨⟨(R u7 Z339 7),Z4216,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),Z5425,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u117 Z1900 117),Z6670,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u107 Z538 107),(R (R Z4410 u56 56) u120 120),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1340,Z5601,Z1340,Z1340⟩,⟨(R Z2081 u120 120),(R Z6937 u80 80),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3595,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R (R Z4724 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1566,Z6006,Z1566,Z1566⟩,⟨(R Z2423 u43 43),Z7506,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1006 84),(R Z5256 u36 36),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1753,Z6406,Z1753,Z1753⟩,Z2645⟩,⟨⟨(R u1 Z396 1),(R Z4266 u36 36),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1172 71),(R (R Z5461 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1954,Z6751,Z1954,Z1954⟩,(R u121 Z2962 121)⟩,⟨⟨Z586,(R (R Z4458 u56 56) u120 120),Z586,Z586⟩,⟨Z1376,(R (R (R Z5660 u36 36) u56 56) u120 120),Z1376,Z1376⟩,⟨Z2136,(R Z6993 u28 28),Z2136,Z2136⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z881,(R Z4826 u36 36),Z881,Z881⟩,⟨(R Z1605 u127 127),Z6102,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2482,(R Z7633 u28 28),Z2482,Z2482⟩⟩,⟨⟨(R u7 Z303 7),Z3883,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1022 84),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6502,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,Z2668⟩,⟨⟨(R Z461 u14 14),(R Z4310 u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1222,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1222,Z1222⟩,⟨(R u7 Z1990 7),(R Z6840 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u78 Z632 78),(R (R Z4510 u36 36) u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1424,(R (R (R Z5705 u36 36) u56 56) u120 120),Z1424,Z1424⟩,⟨(R u107 Z2233 107),(R Z7080 u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z905 84),Z4876,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1657 u80 80),Z6198,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7752 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4026,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u54 Z1080 54),(R (R (R Z5360 u36 36) u56 56) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1854,Z6578,Z1854,Z1854⟩,(R u117 Z2764 117)⟩,⟨⟨(R u78 Z485 78),Z4348,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1282,Z5549,Z1282,Z1282⟩,⟨Z2030,Z6893,Z2030,Z2030⟩,(R u126 Z3206 126)⟩,⟨⟨(R u78 Z703 78),Z4567,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1443,(R (R Z5786 u56 56) u120 120),Z1443,Z1443⟩,⟨Z2295,(R Z7250 u28 28),Z2295,Z2295⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3566,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z764,(R (R Z4681 u56 56) u120 120),Z764,Z764⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5958,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u126 Z2382 126),(R (R Z7445 u28 28) u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u84 Z184 84),Z3784,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z952 84),(R Z5234 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1735 u36 36),Z6350,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2617⟩,⟨⟨(R u7 Z343 7),Z4231,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),Z5433,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u117 Z1909 117),Z6702,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2941 57)⟩,⟨⟨Z548,(R Z4419 u127 127),Z548,Z548⟩,⟨(R Z1362 u28 28),(R Z5616 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2091 57),Z6953,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3611,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),Z4773,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1580,Z6026,Z1580,Z1580⟩,⟨Z2429,Z7534,Z2429,Z2429⟩⟩,⟨⟨(R Z269 u14 14),Z3858,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1010 84),(R Z5267 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1757,Z6422,Z1757,Z1757⟩,Z2652⟩,⟨⟨(R u65 Z418 65),Z4274,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1184,(R Z5472 u127 127),Z1184,Z1184⟩,⟨Z1965,Z6762,Z1965,Z1965⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z596 u108 108),Z4464,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1384,(R Z5670 u36 36),Z1384,Z1384⟩,⟨(R (R Z2161 u46 46) u58 58),Z7003,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z887 u20 20),(R Z4842 u36 36),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6126,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z7649 u28 28),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩⟩,⟨⟨(R u7 Z308 7),Z3984,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1047 u53 53),Z5317,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1794,Z6526,Z1794,Z1794⟩,Z2695⟩,⟨⟨Z470,Z4319,Z470,Z470⟩,⟨(R u57 Z1239 57),Z5514,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1996 7),(R Z6846 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z651,Z4530,Z651,Z651⟩,⟨(R u84 Z1428 84),(R Z5716 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R u107 Z2237 107) u108 108),Z7115,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3727,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,Z4883,Z909,Z909⟩,⟨(R u1 Z1666 1),Z6214,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7761 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4046 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u54 Z1089 54),(R (R Z5370 u56 56) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1863,Z6602,Z1863,Z1863⟩,(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨⟨Z499,(R (R Z4360 u56 56) u120 120),Z499,Z499⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5571 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6898,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z710 7),Z4584,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5825 u56 56) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7276,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3572,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z778,Z4686,Z778,Z778⟩,⟨(R u126 Z1544 126),Z5974,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z7451 u28 28) u80 80),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩⟩,⟨⟨Z189,Z3800,Z189,Z189⟩,⟨(R u84 Z998 84),(R (R Z5244 u56 56) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1741,Z6366,Z1741,Z1741⟩,Z2626⟩,⟨⟨(R u71 Z364 71),(R (R Z4243 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),Z5441,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1924,Z6719,Z1924,Z1924⟩,(R u121 Z2949 121)⟩,⟨⟨(R u44 Z555 44),Z4430,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R Z1366 u28 28),(R (R Z5640 u56 56) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2115 121),(R Z6972 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z4778,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1585,Z6050,Z1585,Z1585⟩,⟨(R u107 Z2438 107),(R Z7588 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u78 Z288 78),Z3862,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z1014 84),(R Z5276 u127 127),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1761,Z6442,Z1761,Z1761⟩,Z2658⟩,⟨⟨(R u65 Z427 65),Z4288,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5491 u56 56) u120 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z1974 u118 118),(R Z6784 u80 80),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨Z615,(R Z4485 u36 36),Z615,Z615⟩,⟨Z1389,(R (R (R Z5690 u36 36) u56 56) u120 120),Z1389,Z1389⟩,⟨(R Z2185 u108 108),Z7024,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z894 84),(R Z4847 u36 36),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1639,Z6142,Z1639,Z1639⟩,⟨Z2507,(R Z7691 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z314 7),Z3997,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u117 Z1056 117),(R Z5328 u36 36),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u107 Z1805 107),(R Z6542 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2706⟩,⟨⟨(R u78 Z477 78),Z4330,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 Z1268 121),(R Z5522 u36 36),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2012 71),Z6885,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3119⟩,⟨⟨(R u78 Z686 78),(R (R Z4541 u56 56) u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1432,(R (R Z5744 u56 56) u120 120),Z1432,Z1432⟩,⟨(R u107 Z2241 107),(R Z7197 u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3449⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3735,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,(R (R Z4895 u56 56) u120 120),Z932,Z932⟩,⟨(R u65 Z1692 65),(R Z6294 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2573 54),Z7788,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 Z331 71),Z4194,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,(R (R Z5400 u56 56) u120 120),Z1114,Z1114⟩,⟨(R Z1868 u108 108),Z6626,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R Z518 u43 43),Z4371,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1317,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1317,Z1317⟩,⟨Z2067,Z6918,Z2067,Z2067⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z719 7),Z4623,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1484,(R (R Z5840 u56 56) u120 120),Z1484,Z1484⟩,⟨Z2330,Z7337,Z2330,Z2330⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z782 u14 14),(R (R Z4699 u56 56) u120 120),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1554,(R Z5990 u28 28),Z1554,Z1554⟩,⟨Z2401,(R Z7472 u80 80),Z2401,Z2401⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5248 u36 36),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1749,Z6382,Z1749,Z1749⟩,Z2637⟩,⟨⟨(R Z386 u80 80),Z4255,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u71 Z1165 71),(R (R (R Z5451 u36 36) u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u54 Z1934 54),(R Z6738 u28 28),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u44 Z564 44),Z4441,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1372,(R (R Z5650 u56 56) u120 120),Z1372,Z1372⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6979,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3357⟩⟩,⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨(R u65 Z856 65),Z4797,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1601 u127 127),Z6066,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u44 Z2459 44),(R Z7592 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨(R u84 Z1018 84),(R Z5297 u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1765,Z6474,Z1765,Z1765⟩,Z2662⟩,⟨⟨Z436,(R (R Z4303 u56 56) u120 120),Z436,Z436⟩,⟨Z1210,(R Z5498 u127 127),Z1210,Z1210⟩,⟨(R u7 Z1981 7),Z6795,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u78 Z626 78),(R (R (R Z4502 u36 36) u56 56) u120 120),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1393,(R (R (R Z5695 u36 36) u56 56) u120 120),Z1393,Z1393⟩,⟨(R u107 Z2226 107),Z7051,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z901 84),(R (R Z4856 u56 56) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1653 u80 80),(R Z6174 u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2535 121),(R Z7742 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4010,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1070,(R Z5351 u127 127),Z1070,Z1070⟩,⟨Z1847,(R Z6562 u28 28),Z1847,Z1847⟩,(R Z2713 u120 120)⟩,⟨⟨Z481,Z4343,Z481,Z481⟩,⟨(R u121 Z1276 121),(R (R Z5531 u36 36) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2019 71),Z6889,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3200 126)⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4548,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u84 Z1437 84),Z5768,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u44 Z2261 44),(R Z7217 u28 28),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3472⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3750,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z941 u20 20),(R (R Z5205 u56 56) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1700 65),(R Z6314 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2596⟩,⟨⟨(R u7 Z335 7),Z4211,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1127 u118 118),(R (R (R Z5416 u56 56) u120 120) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1894 u53 53),Z6646,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R Z2848 u53 53) u56 56)⟩,⟨⟨(R u107 Z526 107),Z4384,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1336,(R (R (R Z5595 u36 36) u56 56) u120 120),Z1336,Z1336⟩,⟨(R Z2077 u120 120),Z6926,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3318⟩,⟨⟨(R u7 Z725 7),(R (R Z4640 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1495 u125 125),(R (R Z5854 u56 56) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2339,(R Z7402 u80 80),Z2339,Z2339⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3551,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R (R Z4663 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1530 126),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2347 u125 125),(R (R Z7424 u28 28) u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u84 Z179 84),Z3763,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z947 84),(R Z5221 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1712,(R Z6338 u80 80),Z1712,Z1712⟩,(R Z2611 u118 118)⟩,⟨⟨(R u7 Z340 7),Z4223,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),(R (R Z5428 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1902,Z6678,Z1902,Z1902⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z540,(R (R Z4411 u56 56) u120 120),Z540,Z540⟩,⟨Z1341,(R (R Z5605 u56 56) u120 120),Z1341,Z1341⟩,⟨(R Z2082 u120 120),(R Z6940 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3596,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z817 1),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1572,Z6010,Z1572,Z1572⟩,⟨(R Z2426 u43 43),(R Z7522 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3835,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z5257 u36 36) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1754,(R Z6410 u28 28),Z1754,Z1754⟩,Z2647⟩,⟨⟨(R u1 Z398 1),Z4270,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),Z5467,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1957,(R Z6754 u28 28),Z1957,Z1957⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z593 u80 80),(R (R Z4459 u56 56) u120 120),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1378,(R Z5665 u36 36),Z1378,Z1378⟩,⟨(R u44 Z2138 44),(R Z6995 u28 28),(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,Z4832,Z882,Z882⟩,⟨Z1606,(R Z6110 u80 80),Z1606,Z1606⟩,⟨Z2488,(R Z7643 u28 28),Z2488,Z2488⟩⟩,⟨⟨(R u7 Z304 7),Z3885,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,(R Z5312 u127 127),Z1023,Z1023⟩,⟨(R Z1791 u43 43),Z6506,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R (R Z2689 u20 20) u36 36) u56 56)⟩,⟨⟨(R Z462 u14 14),(R Z4311 u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u84 Z1225 84),(R Z5508 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1992 7),(R Z6841 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u78 Z635 78),(R (R Z4511 u36 36) u127 127),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1425 84),(R (R (R (R Z5706 u36 36) u56 56) u120 120) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 Z2234 107),(R Z7097 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3425⟩⟩,⟨⟨⟨Z87,Z3708,Z87,Z87⟩,⟨(R u84 Z906 84),Z4877,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1658 u80 80),Z6202,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2547 121),(R Z7753 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4038 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1082,(R Z5361 u36 36),Z1082,Z1082⟩,⟨Z1856,Z6582,Z1856,Z1856⟩,(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨⟨Z486,(R (R Z4357 u56 56) u120 120),Z486,Z486⟩,⟨Z1288,(R Z5550 u127 127),Z1288,Z1288⟩,⟨(R Z2052 u36 36),Z6894,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z4578 u56 56) u120 120),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1447,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1447,Z1447⟩,⟨Z2310,(R Z7251 u28 28),Z2310,Z2310⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3568,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z768,(R (R Z4682 u56 56) u120 120),Z768,Z768⟩,⟨(R u126 Z1539 126),Z5962,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z7446 u28 28) u80 80),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩⟩,⟨⟨Z185,Z3789,Z185,Z185⟩,⟨Z958,Z5236,Z958,Z958⟩,⟨(R Z1736 u36 36),Z6354,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2619⟩,⟨⟨(R u7 Z344 7),Z4232,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),Z5436,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u117 Z1911 117),Z6710,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u44 Z550 44),(R Z4420 u127 127),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R Z1363 u28 28),(R (R Z5629 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2093 57),Z6958,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3612,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),Z4774,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1581,Z6030,Z1581,Z1581⟩,⟨Z2431,(R Z7568 u28 28),Z2431,Z2431⟩⟩,⟨⟨Z270,Z3859,Z270,Z270⟩,⟨(R u84 Z1011 84),Z5270,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1758,Z6426,Z1758,Z1758⟩,Z2655⟩,⟨⟨(R u65 Z421 65),Z4275,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1196,Z5481,Z1196,Z1196⟩,⟨Z1968,(R Z6764 u80 80),Z1968,Z1968⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4467 u127 127),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1385,(R (R Z5671 u36 36) u127 127),Z1385,Z1385⟩,⟨Z2171,Z7004,Z2171,Z2171⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z888 u20 20),(R Z4843 u36 36),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1633,(R Z6130 u28 28),Z1633,Z1633⟩,⟨(R Z2504 u80 80),Z7654,(R Z2504 u80 80),(R Z2504 u80 80)⟩⟩,⟨⟨(R u7 Z309 7),Z3986,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1049 u53 53),(R (R Z5324 u56 56) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u107 Z1796 107),Z6530,(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u84 Z2696 84)⟩,⟨⟨(R u78 Z472 78),Z4326,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1242 57),Z5515,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1997 7),(R Z6847 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3102⟩,⟨⟨(R u78 Z683 78),Z4531,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u84 Z1429 84),(R (R Z5729 u56 56) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R u107 Z2238 107) u108 108),Z7158,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3729,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z910,(R (R Z4886 u56 56) u120 120),Z910,Z910⟩,⟨(R u1 Z1672 1),Z6226,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R Z7762 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z328 71),(R Z4047 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,(R (R Z5379 u56 56) u120 120),Z1103,Z1103⟩,⟨(R Z1865 u108 108),Z6606,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨Z514,Z4362,Z514,Z514⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5574 u56 56) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2057,Z6899,Z2057,Z2057⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z713 7),(R Z4586 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5829 u56 56) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7277,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3574,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z779 u14 14),Z4688,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5978,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u126 Z2391 126),(R (R Z7452 u28 28) u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z194,Z3818,Z194,Z194⟩,⟨(R u84 Z999 84),Z5245,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1743,Z6370,Z1743,Z1743⟩,Z2632⟩,⟨⟨(R u71 Z366 71),(R (R Z4244 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),(R Z5444 u36 36),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1925,Z6720,Z1925,Z1925⟩,(R u121 Z2951 121)⟩,⟨⟨Z557,Z4431,Z557,Z557⟩,⟨Z1368,Z5641,Z1368,Z1368⟩,⟨(R u121 Z2117 121),Z6973,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R (R Z4781 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1590,Z6054,Z1590,Z1590⟩,⟨(R u107 Z2440 107),(R Z7589 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z289,Z3864,Z289,Z289⟩,⟨(R u84 Z1015 84),(R (R Z5289 u56 56) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1762,Z6446,Z1762,Z1762⟩,Z2659⟩,⟨⟨(R u65 Z428 65),Z4290,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5493 u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z1975 u118 118),(R Z6788 u80 80),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z620 u14 14),(R Z4486 u36 36),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1390,(R Z5691 u36 36),Z1390,Z1390⟩,⟨(R Z2186 u108 108),Z7025,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3665,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z895,(R (R Z4848 u36 36) u127 127),Z895,Z895⟩,⟨Z1641,Z6158,Z1641,Z1641⟩,⟨(R u57 Z2509 57),(R Z7733 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z315 7),Z3998,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u117 Z1058 117),(R (R Z5337 u56 56) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u107 Z1808 107),(R Z6546 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u84 Z2707 84)⟩,⟨⟨(R u78 Z478 78),Z4331,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1270 121),(R Z5525 u36 36),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2013 71),(R Z6886 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u78 Z687 78),(R (R Z4542 u56 56) u120 120),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1433,(R (R Z5750 u56 56) u120 120),Z1433,Z1433⟩,⟨(R u44 Z2254 44),(R Z7199 u80 80),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3737,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,(R (R Z4901 u56 56) u120 120),Z935,Z935⟩,⟨(R u65 Z1694 65),(R Z6298 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2576⟩,⟨⟨(R u71 Z332 71),Z4195,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1124 u118 118),(R (R Z5405 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1869 u108 108),Z6630,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2825⟩,⟨⟨(R Z519 u43 43),Z4372,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1322,(R Z5586 u127 127),Z1322,Z1322⟩,⟨Z2069,Z6920,Z2069,Z2069⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z720 7),Z4627,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1485,(R (R Z5844 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2332,(R Z7355 u28 28),Z2332,Z2332⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z783,(R (R Z4721 u56 56) u120 120),Z783,Z783⟩,⟨Z1557,Z5994,Z1557,Z1557⟩,⟨Z2404,(R Z7488 u80 80),Z2404,Z2404⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1003 84),(R Z5251 u36 36),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1750,Z6390,Z1750,Z1750⟩,Z2640⟩,⟨⟨Z387,Z4259,Z387,Z387⟩,⟨(R u71 Z1167 71),(R Z5452 u36 36),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1937,Z6746,Z1937,Z1937⟩,(R u121 Z2956 121)⟩,⟨⟨Z574,Z4443,Z574,Z574⟩,⟨Z1373,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1373,Z1373⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6980,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,Z4807,Z859,Z859⟩,⟨(R Z1602 u127 127),Z6074,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u44 Z2461 44),(R Z7594 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨(R u78 Z293 78),Z3880,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z1019 84),(R (R Z5300 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6486,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,Z2663⟩,⟨⟨Z440,(R (R Z4304 u56 56) u120 120),Z440,Z440⟩,⟨(R u84 Z1213 84),(R (R Z5500 u56 56) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1984 7),(R Z6796 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u78 Z628 78),(R (R (R Z4503 u36 36) u56 56) u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1421,(R Z5696 u36 36),Z1421,Z1421⟩,⟨(R u107 Z2228 107),Z7062,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z902 84),Z4860,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1654,Z6182,Z1654,Z1654⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7743 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4017,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1076,(R Z5353 u36 36),Z1076,Z1076⟩,⟨Z1848,(R Z6566 u28 28),Z1848,Z1848⟩,(R u117 Z2757 117)⟩,⟨⟨Z482,Z4344,Z482,Z482⟩,⟨(R u121 Z1277 121),Z5534,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2021 71),Z6890,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4551 u127 127),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u84 Z1438 84),(R (R Z5771 u56 56) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 (R (R Z2264 u36 36) u43 43) 44),Z7220,(R u44 (R (R Z2264 u36 36) u43 43) 44),(R u44 (R (R Z2264 u36 36) u43 43) 44)⟩,Z3475⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3752,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z942 u20 20),Z5208,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1701 65),(R Z6318 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2602⟩,⟨⟨(R u7 Z336 7),Z4212,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1128 u118 118),(R Z5419 u36 36),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1897 u53 53),Z6650,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R Z2849 u53 53) u56 56)⟩,⟨⟨(R u107 Z529 107),Z4391,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1337,(R Z5596 u36 36),Z1337,Z1337⟩,⟨Z2078,Z6929,Z2078,Z2078⟩,Z3319⟩,⟨⟨(R u71 Z742 71),Z4644,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1496 u125 125),(R (R Z5860 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2342 u125 125),(R (R Z7413 u28 28) u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36385 ok36385)
