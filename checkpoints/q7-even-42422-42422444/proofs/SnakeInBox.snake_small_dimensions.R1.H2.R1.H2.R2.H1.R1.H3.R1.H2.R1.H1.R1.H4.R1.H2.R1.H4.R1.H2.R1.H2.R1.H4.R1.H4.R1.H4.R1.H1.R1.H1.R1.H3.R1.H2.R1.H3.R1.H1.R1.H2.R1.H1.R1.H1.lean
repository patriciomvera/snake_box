import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s31685 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864790088797028359) (lf 57349) (lf 57349)) (node (lf 90067113590792198824411146) (lf 8043744285419708792884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114362699776136) (lf 16442818572) (lf 114362699776136) (lf 114362699776136)) (node (lf 2023603) (lf 828759098391920660) (lf 2023603) (lf 2023603))) (node (node (lf 11543879812) (lf 864774698452910104) (lf 11543879812) (lf 11543879812)) (node (lf 12148170899) (lf 1144014369366818870) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 1103503965234642976) (lf 14295916691) (lf 14295916691)) (node (lf 9445881521099734106302) (lf 101166076461092) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 118209782161559) (lf 112162668904506) (lf 118209782161559) (lf 118209782161559)) (node (lf 102816351084699) (lf 1035933474257403968) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451407) (lf 138003608961118) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195173) (lf 12751536190) (lf 3195173) (lf 3195173))) (node (node (lf 2885984291) (lf 16643981418) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 9150593986731289870426) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 828750301493461000) (lf 131407143297191) (lf 131407143297191)) (lf 3408215))) (node (node (node (lf 1597603) (lf 139646433263623) (lf 1597603) (lf 1597603)) (node (lf 3288702989) (lf 7379535399074901999670) (lf 3288702989) (lf 3288702989)) (node (lf 44535388921869) (lf 137998642249748) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800679) (lf 93468555034646) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957257) (lf 963853890255241240) (lf 5435957257) (lf 5435957257)) (node (lf 9002839869819446395028) (lf 918836585679126586) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 1130517866685792292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3219847) (lf 101166210678822) (lf 3219847) (lf 3219847))) (node (node (lf 101715631349911) (lf 126456722931776) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823350956091) (lf 1008916274808094792) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520556818512) (lf 138001460822078) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309873) (lf 8781650087062056714310) (lf 3309873) (lf 3309873))) (node (node (lf 55528894275619) (lf 8486340038001930223660) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713432342661) (lf 1144050653250650212) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449960523) (lf 891813890416492552) (lf 7449960523) (lf 7449960523)) (lf 3178857))) (node (node (node (lf 13221568645) (lf 139648178307096) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 9150449851752004452406) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 137998776467478) (lf 7449747535) (lf 7449747535)) (node (lf 9372063017957162926262) (lf 104463939911706) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7748434236364146507923) (lf 109962706092076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 9371954898024021098554) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 137999850209318) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326217) (lf 130853293113386) (lf 3326217) (lf 3326217))) (node (node (lf 1270064576834265098) (lf 139651667968076) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 140200686117047) (lf 8265105231896812109908) (lf 140200686117047) (lf 140200686117047)) (node (lf 7181475939) (lf 16845979722) (lf 7181475939) (lf 7181475939)) (lf 3522875)) (node (node (lf 56628540137507) (lf 963864884968865836) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821735768226848774) (lf 1130500272620437512) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076833839) (lf 5903633720499123699724) (lf 61030076833839) (lf 61030076833839)) (lf 3375481))) (node (node (node (lf 9740205143286557491204) (lf 7527091320773662916632) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1369129474381430800) (lf 9371909859828724056118) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14027432137) (lf 1130534358689366042) (lf 14027432137) (lf 14027432137)) (node (lf 2105589) (lf 882793494874718240) (lf 2105589) (lf 2105589))) (node (node (lf 954846693886673028) (lf 126455917625396) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16711688377) (lf 918839883811356736) (lf 16711688377) (lf 16711688377)) (node (lf 9224362949183415074970) (lf 1130511270421233712) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211543) (lf 108864000032838) (lf 3211543) (lf 3211543))) (node (node (lf 1827007) (lf 14630551642) (lf 1827007) (lf 1827007)) (node (lf 9445602264933595545776) (lf 981902373222563926) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13134550210374361710628) (lf 134705073422430) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3260743)) (node (node (lf 12416508041) (lf 837768493851426868) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453641) (lf 1130534357481406472) (lf 44535120453641) (lf 44535120453641)) (node (lf 140753461969072) (lf 111060070252556) (lf 140753461969072) (lf 140753461969072)) (lf 10200743943)))) (node (node (node (node (lf 548869) (lf 864793387331960843) (lf 548869) (lf 548869)) (node (lf 102815948431523) (lf 8265123228703135580212) (lf 102815948431523) (lf 102815948431523)) (node (lf 50033081278531) (lf 1103464382010146836) (lf 50033081278531) (lf 50033081278531)) (node (lf 1859795) (lf 12349243412) (lf 1859795) (lf 1859795))) (node (node (lf 112161729912964) (lf 9150485864056349065240) (lf 112161729912964) (lf 112161729912964)) (node (lf 12550824099) (lf 7896071256936496496698) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 1130534359092019232) (lf 14698569923) (lf 14698569923)) (node (lf 2105599) (lf 108862657576996) (lf 2105599) (lf 2105599))) (node (node (lf 963870386017198226) (lf 123157785346106) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9224218816401005428890) (lf 9371981922920320254016) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025195735) (lf 1103489673596534846) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227943) (lf 114362363281476) (lf 3227943) (lf 3227943))) (node (node (lf 11208532131) (lf 810742497637990444) (lf 11208532131) (lf 11208532131)) (node (lf 46734143692867) (lf 1144034160576118874) (lf 46734143692867) (lf 46734143692867)) (node (lf 1071983720075411622) (lf 7674566185375712411656) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391835))) (node (node (node (lf 1409359877) (lf 102264782405656) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 837769592960401462) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 1130494776001740822) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798647) (lf 12349259798) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 9371927857734559154200) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 8043744288718243676218) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641372183) (lf 1130496976098770982) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 909818391173873702) (lf 3293443) (lf 3293443))) (node (node (lf 101715094446217) (lf 116561655005256) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638576148527) (lf 8265105227498765598796) (lf 34638576148527) (lf 34638576148527)) (node (lf 193520556703776) (lf 16443277380) (lf 193520556703776) (lf 193520556703776)) (node (lf 3473717) (lf 13556842570) (lf 3473717) (lf 3473717))) (node (node (lf 10773348927599370608674) (lf 864785693166534700) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 918844288368394372) (lf 1130484879457419272) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61030076801067) (lf 7231979435594699227144) (lf 61030076801067) (lf 61030076801067)) (lf 3457387))) (node (node (node (lf 11074183301) (lf 7895981166252251250712) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 7896125297933001785398) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 1130494776270176282) (lf 6375989319) (lf 6375989319)) (node (lf 25233924214) (lf 7010510433512864399392) (lf 25233924214) (lf 25233924214))) (node (node (lf 46732801122309) (lf 11543543852) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115288719541) (lf 1035930175990972474) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909840411) (lf 138001058709546) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 107763951239216) (lf 3260685) (lf 3260685))) (node (node (lf 14698373275) (lf 14227898452) (lf 14698373275) (lf 14698373275)) (node (lf 17114325179) (lf 8265123246295321624660) (lf 17114325179) (lf 17114325179)) (node (lf 7181459491) (lf 16443375696) (lf 7181459491) (lf 7181459491)) (lf 3350935)) (node (node (lf 10847144912192639614982) (lf 94565114347564) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023060679) (lf 1130507969201946632) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438291503) (lf 6493974566855176880140) (lf 69826438291503) (lf 69826438291503)) (lf 3473785))) (node (node (node (lf 13490004101) (lf 9371765728147973521432) (lf 13490004101) (lf 13490004101)) (node (lf 12953460909) (lf 981884781439172662) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 1130500274231050272) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 111061412429856) (lf 2007229) (lf 2007229))) (node (node (lf 954862087250813060) (lf 102266795671606) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638576115755) (lf 954868681233039424) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832853197) (lf 16443113520) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 14899675230) (lf 3408153) (lf 3408153))) (node (node (lf 53330676293657) (lf 15033204832) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602263833815416992) (lf 1008923970986836054) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731273252903) (lf 5903588682303826657288) (lf 57731273252903) (lf 57731273252903)) (lf 3195211)) (node (node (lf 12416589961) (lf 9371810779537410097204) (lf 12416589961) (lf 12416589961)) (node (lf 57729259970569) (lf 1103472078054785036) (lf 57729259970569) (lf 57729259970569)) (node (lf 811091) (lf 828744804740546580) (lf 811091) (lf 811091)) (lf 14227767303)))) (node (node (node (node (lf 548883) (lf 105560230330379) (lf 548883) (lf 548883)) (node (lf 102266125508770) (lf 1008905279289163828) (lf 102266125508770) (lf 102266125508770)) (node (lf 99740291233317385855918090) (lf 1130496974890811412) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2040053) (lf 114359142055956) (lf 2040053) (lf 2040053))) (node (node (lf 647215) (lf 918817893578801176) (lf 647215) (lf 647215)) (node (lf 169328347856932) (lf 864793390150582330) (lf 169328347856932) (lf 169328347856932)) (node (lf 186922681647124) (lf 1103478676735262756) (lf 186922681647124) (lf 186922681647124)) (node (lf 17249018081) (lf 8781587017975575740452) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143619768329) (lf 136351925076026) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685107373) (lf 918844281857867848) (lf 12685107373) (lf 12685107373)) (node (lf 17114603743) (lf 1130514569895690302) (lf 17114603743) (lf 17114603743)) (node (lf 3162411) (lf 999906876395864132) (lf 3162411) (lf 3162411))) (node (node (lf 11476983971) (lf 8043600165833586163756) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 1117015860944076896) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 90169080578056) (lf 66527500755045) (lf 66527500755045)) (lf 3375457))) (node (node (node (lf 2483134469) (lf 116558433779736) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511117) (lf 9371783759039157452854) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301325) (lf 1130507970141470742) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712130775) (lf 10067181590) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570224147) (lf 83569998069784) (lf 5570224147) (lf 5570224147)) (node (lf 11437512780695877238806) (lf 9371909862027747311674) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12618104422856248573974) (lf 1130507971215212582) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3457285) (lf 999890383721447462) (lf 3457285) (lf 3457285))) (node (node (lf 828750302635278484) (lf 13422592072) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11732417495893935570990) (lf 9371954907919625748556) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 141302345375905) (lf 1130514570432561222) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408183) (lf 14899019870) (lf 3408183) (lf 3408183))) (node (node (lf 12148056227) (lf 918828888695078956) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 1103469878763061256) (lf 1630279) (lf 1630279)) (node (lf 876621) (lf 7674728314962298044424) (lf 876621) (lf 876621)) (lf 3309935))) (node (node (node (lf 73735) (lf 9150359763266782461976) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 954863183272247350) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 1130507970409906202) (lf 1712209) (lf 1712209)) (node (lf 1153058410315284664) (lf 855785095008075808) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516071190675) (lf 102266661453876) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288719513) (lf 9372062984415078187066) (lf 106115288719513) (lf 106115288719513)) (node (lf 1558295504352788506) (lf 1130514568553513002) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244303) (lf 11812012080) (lf 3244303) (lf 3244303))) (node (node (lf 1319063) (lf 139652204838996) (lf 1319063) (lf 1319063)) (node (lf 35738356162593) (lf 1035944469373681748) (lf 35738356162593) (lf 35738356162593)) (node (lf 7047258211) (lf 1103512764549021776) (lf 7047258211) (lf 7047258211)) (lf 3506497)) (node (node (lf 15503515811) (lf 1116987273641803820) (lf 15503515811) (lf 15503515811)) (node (lf 1035945575462789314) (lf 1103492968507588616) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 17047609574) (lf 7010510422517748121612) (lf 17047609574) (lf 17047609574)) (lf 3219847))) (node (node (node (lf 221195) (lf 837753100285984792) (lf 221195) (lf 221195)) (node (lf 3959857203) (lf 1008906379203444790) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 1103489671583268896) (lf 6107619411) (lf 6107619411)) (node (lf 69826438225983) (lf 122056528871456) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256632912558071889926) (lf 116560447045686) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1414164371814629402) (lf 9371909865326282195008) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008927827197329612) (lf 138000521297968) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3244315) (lf 7305793463174249873470) (lf 3244315) (lf 3244315))) (node (node (lf 10625756967207516176400) (lf 139653010145376) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 5033746499) (lf 1035945568885309526) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798918) (lf 828743704423596040) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244369)) (node (node (lf 101166211170440) (lf 900818888634728500) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912455614661) (lf 1130496974353940492) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023669) (lf 87970862596116) (lf 2023669) (lf 2023669)) (lf 15033171975)))) (node (node (node (node (lf 1335429) (lf 117654455762951) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 98963160858676) (lf 26941055131661) (lf 26941055131661)) (node (lf 13691871426) (lf 1130507970007253012) (lf 13691871426) (lf 13691871426)) (node (lf 8523817079) (lf 828750302432985110) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473613) (lf 954846691000483864) (lf 3288473613) (lf 3288473613)) (node (lf 99517816152213) (lf 7896107285733515526202) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 1130511269615927332) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248821441) (lf 7231916401692590342182) (lf 17248821441) (lf 17248821441))) (node (node (lf 1261025489527685128) (lf 116561118134336) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 864795044787683500) (lf 8265105225299742343240) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 17114587351) (lf 16845881406) (lf 17114587351) (lf 17114587351)) (node (lf 3178801) (lf 114362497499206) (lf 3178801) (lf 3178801))) (node (node (lf 15235113123) (lf 9371765739143089799212) (lf 15235113123) (lf 15235113123)) (node (lf 112713432342723) (lf 9372063005305799114848) (lf 112713432342723) (lf 112713432342723)) (node (lf 1621353597059760200) (lf 7010555456314998652936) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3514795))) (node (node (node (lf 78582687194285503361908741) (lf 10201366552) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 846773498580123788) (lf 8043645207327418089526) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989720716) (lf 1130517865746268182) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114783927) (lf 747682207518474266) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161191059) (lf 1116976278525526040) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 981886980462428218) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553951430) (lf 1130517866820010022) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178761) (lf 107763548586026) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 139651399532616) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 9371981929517390020684) (lf 106115691405495) (lf 106115691405495)) (node (lf 9445746397716005126304) (lf 138001997692998) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3359035)) (node (node (lf 99517413499013) (lf 954857685714108460) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687948871) (lf 1130494775062216712) (lf 56630687948871) (lf 56630687948871)) (node (lf 630829) (lf 114358336749576) (lf 630829) (lf 630829)) (lf 3424627))) (node (node (node (lf 1122313) (lf 810731502521712664) (lf 1122313) (lf 1122313)) (node (lf 11215908654132681342992) (lf 8265105215404137693238) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396576851988690042896) (lf 1130517866014703642) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056379) (lf 104464342564896) (lf 2056379) (lf 2056379))) (node (node (lf 117108257235077) (lf 117659824472116) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526453) (lf 8265042170506912530496) (lf 12953526453) (lf 12953526453)) (node (lf 120410684874907) (lf 138000118644778) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 999903583229689918) (lf 3178773) (lf 3178773))) (node (node (lf 1564827) (lf 126458199326806) (lf 1564827) (lf 1564827)) (node (lf 106115691389105) (lf 1035944469642133588) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258181) (lf 2007144) (lf 7047258181) (lf 7047258181)) (lf 3227973)) (node (node (lf 12416508069) (lf 819754094939258932) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453701) (lf 16845438984) (lf 44535120453701) (lf 44535120453701)) (node (lf 17248690353) (lf 12349177868) (lf 17248690353) (lf 17248690353)) (lf 3408255))) (node (node (node (lf 9887652990688889487364) (lf 7527136356769936703512) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959840787) (lf 1144014369366769718) (lf 3959840787) (lf 3959840787)) (node (lf 6107586579) (lf 1103496268653133856) (lf 6107586579) (lf 6107586579)) (node (lf 141304358953199) (lf 93469494558756) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10268893331) (lf 12214681654) (lf 10268893331) (lf 10268893331)) (node (lf 103916399648939) (lf 9371927879724791709760) (lf 103916399648939) (lf 103916399648939)) (node (lf 69825498701915) (lf 138002266783818) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 8191246185913173721150) (lf 3211553) (lf 3211553))) (node (node (lf 123708011454617) (lf 17046683748) (lf 123708011454617) (lf 123708011454617)) (node (lf 15235326147) (lf 1144031961552863318) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 828744803935240200) (lf 131407143526567) (lf 131407143526567)) (lf 3473749)) (node (node (lf 32438747504683) (lf 8265096207105371308084) (lf 32438747504683) (lf 32438747504683)) (node (lf 114362699792580) (lf 1130511268005314572) (lf 114362699792580) (lf 114362699792580)) (node (lf 2007219) (lf 828752501322055700) (lf 2007219) (lf 2007219)) (lf 868359))))) (node (node (node (node (node (lf 90117) (lf 98962757812231) (lf 90117) (lf 90117)) (node (lf 90068884478223274941366282) (lf 8265105214304626065460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 1130525561656688652) (lf 1663051) (lf 1663051)) (node (lf 2056419) (lf 96766955749396) (lf 2056419) (lf 2056419))) (node (node (lf 13691363460) (lf 9371810764144247308312) (lf 13691363460) (lf 13691363460)) (node (lf 12550856883) (lf 9372062982216054931510) (lf 12550856883) (lf 12550856883)) (node (lf 14698602707) (lf 1130525562998865952) (lf 14698602707) (lf 14698602707)) (node (lf 9445881521099733975230) (lf 7674701308757696561188) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14429642899) (lf 116560715481146) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029098) (lf 105560230625344) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364418639) (lf 16443179112) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227941) (lf 130854635290686) (lf 3227941) (lf 3227941))) (node (node (lf 6644080675) (lf 17046683754) (lf 6644080675) (lf 6644080675)) (node (lf 15235375299) (lf 9371954915616207143002) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 7231844327605877866504) (lf 135805189808295) (lf 135805189808295)) (lf 3424599))) (node (node (node (lf 106663500726404) (lf 139646433263627) (lf 106663500726404) (lf 106663500726404)) (node (lf 97318390292645) (lf 7527109351664846848054) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 1130488178931875862) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800663) (lf 7231916392896497319958) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288604689) (lf 9371909843336049639448) (lf 3288604689) (lf 3288604689)) (node (lf 9002857884217955877012) (lf 9371864826031473524794) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653250196) (lf 16443015204) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227907) (lf 1071957877524906022) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462601) (lf 12885770304) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356211759) (lf 9371954905720602493000) (lf 35738356211759) (lf 35738356211759)) (node (lf 193520556818464) (lf 1130534361105285182) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375413) (lf 114362765934666) (lf 3375413) (lf 3375413))) (node (node (lf 55528894341157) (lf 837764095804915756) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853765) (lf 1144050653250650218) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449960491) (lf 936849886690279432) (lf 7449960491) (lf 7449960491)) (lf 3211625))) (node (node (node (lf 10000375941) (lf 6715389545532692463640) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 8265042165009354391606) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 1130534358420930582) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 114359544709146) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 112161729380396) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 102261695742010) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 1130534359494672422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 12349472816) (lf 3178765) (lf 3178765))) (node (node (lf 10404369013426299748362) (lf 117661971955796) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 17114341567) (lf 963886875201421396) (lf 17114341567) (lf 17114341567)) (node (lf 7181492323) (lf 1130525565817438282) (lf 7181492323) (lf 7181492323)) (lf 3162431)) (node (node (lf 56628540203047) (lf 9150548925446248644652) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 134702523547656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324303) (lf 6493929530858903093260) (lf 69826438324303) (lf 69826438324303)) (lf 3408249))) (node (node (node (lf 9740205143287027277830) (lf 819738701776470040) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1369129474381414416) (lf 8265123229802647207990) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 15101206733) (lf 1130493677161185312) (lf 15101206733) (lf 15101206733)) (node (lf 2105565) (lf 7674737335355692335136) (lf 2105565) (lf 2105565))) (node (node (lf 954862087250813074) (lf 12080463924) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16711622809) (lf 918839884214009920) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956382669815962) (lf 1130512369932877872) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227927) (lf 1071965575314260038) (lf 3227927) (lf 3227927))) (node (node (lf 999903581619568790) (lf 14630600794) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 9445602264933595545760) (lf 981902373625217110) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892455) (lf 138003608305758) (lf 1892455) (lf 1892455)) (lf 3293511)) (node (node (lf 12416589989) (lf 7379562419573154644020) (lf 12416589989) (lf 12416589989)) (node (lf 57729259986953) (lf 1130485979237498892) (lf 57729259986953) (lf 57729259986953)) (node (lf 17181573296) (lf 114358605185036) (lf 17181573296) (lf 17181573296)) (lf 10200743947)))) (node (node (node (node (lf 286727) (lf 102261695397895) (lf 286727) (lf 286727)) (node (lf 102266125508770) (lf 981883681524891700) (lf 102266125508770) (lf 102266125508770)) (node (lf 58829979639883) (lf 1130485979774369812) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859763) (lf 101165002719252) (lf 1859763) (lf 1859763))) (node (node (lf 139271) (lf 9371846792941266337816) (lf 139271) (lf 139271)) (node (lf 12550824083) (lf 8043645209526441345082) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 1130494776941264932) (lf 14698569875) (lf 14698569875)) (node (lf 17249067233) (lf 111061680865316) (lf 17249067233) (lf 17249067233))) (node (node (lf 1253401) (lf 12483067962) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 1116998268758081600) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321435) (lf 1130511271360757822) (lf 15101321435) (lf 15101321435)) (node (lf 3260711) (lf 122058944790596) (lf 3260711) (lf 3260711))) (node (node (lf 11476967587) (lf 810742498040643628) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 9372063002007264231514) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108012517094375590) (lf 87970057289736) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3440987))) (node (node (node (lf 2483101701) (lf 105563317338136) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059277) (lf 8486340043499488362550) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 1130496975025029142) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986667575) (lf 104463671476246) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 1008889886126374936) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 8265105217603160948794) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672326) (lf 1130500274633703462) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3318163) (lf 114360350015526) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349897) (lf 117661166649416) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823216705591) (lf 963882477154910284) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025113761) (lf 1103503967650562116) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506485) (lf 130855440597066) (lf 3506485) (lf 3506485))) (node (node (lf 10773348923200854310916) (lf 864785693569187884) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 954873085387358340) (lf 1130485978969063432) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030076604459) (lf 7305766411889671651336) (lf 61030076604459) (lf 61030076604459)) (lf 3162479))) (node (node (node (lf 13221666949) (lf 774702705502683160) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 8265060179407863906358) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 1130496975293464602) (lf 7449731143) (lf 7449731143)) (node (lf 25233924200) (lf 91270202834976) (lf 25233924200) (lf 25233924200))) (node (node (lf 10182836929063844724740) (lf 126455380754476) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416639157) (lf 9371981919621785370682) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275530) (lf 1130507971483648042) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293453) (lf 108863462883376) (lf 3293453) (lf 3293453))) (node (node (lf 120409073868947) (lf 126458065109076) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325175) (lf 981901273710936148) (lf 17114325175) (lf 17114325175)) (node (lf 15504007363) (lf 1103503968455868496) (lf 15504007363) (lf 15504007363)) (lf 3375425)) (node (node (lf 10847144912193109417990) (lf 1116987273641754668) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023044291) (lf 1103489669972656136) (lf 127008023044291) (lf 127008023044291)) (node (lf 13503516619794991923246) (lf 87970325725196) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506553))) (node (node (node (lf 13490135177) (lf 7084387477402337886232) (lf 13490135177) (lf 13490135177)) (node (lf 1581233) (lf 9371927874227233570870) (lf 1581233) (lf 1581233)) (node (lf 5839167571) (lf 138001058627616) (lf 5839167571) (lf 5839167571)) (node (lf 1810621) (lf 909815092638990368) (lf 1810621) (lf 1810621))) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 8043744292016778559552) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 16845766704) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 1507432) (lf 3490073) (lf 3490073))) (node (node (lf 53330676293649) (lf 126458870415456) (lf 53330676293649) (lf 53330676293649)) (node (lf 1597507) (lf 1008923971389489238) (lf 1597507) (lf 1597507)) (node (lf 61029808365607) (lf 6493884492663606050824) (lf 61029808365607) (lf 61029808365607)) (lf 3293515)) (node (node (lf 828759099600830600) (lf 7896107282434980642868) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729796874249) (lf 1130493675819008012) (lf 57729796874249) (lf 57729796874249)) (node (lf 811059) (lf 82473304375316) (lf 811059) (lf 811059)) (lf 14227767307)))) (node (node (node (node (lf 548899) (lf 1144019866924613643) (lf 548899) (lf 548899)) (node (lf 12483649698) (lf 1008905279691817012) (lf 12483649698) (lf 12483649698)) (node (lf 99740291233317385788735498) (lf 1130500273425743892) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007253) (lf 9932963860) (lf 2007253) (lf 2007253))) (node (node (lf 9961593105863934033926) (lf 918817893981454360) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 169328347856916) (lf 9150449853951027707962) (lf 169328347856916) (lf 169328347856916)) (node (lf 1531270608053633044) (lf 1130500274499485732) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018049) (lf 122056797306916) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143619751945) (lf 139650460008506) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559221) (lf 954873078876897352) (lf 12953559221) (lf 12953559221)) (node (lf 140202699612375) (lf 1103496270666399806) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195179) (lf 7674755370644922777670) (lf 3195179) (lf 3195179))) (node (node (lf 12013854883) (lf 819749696892747820) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115943860034904130) (lf 1144037459110953056) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 57731273498697) (lf 6494001586253917896712) (lf 57731273498697) (lf 57731273498697)) (lf 3408225))) (node (node (node (lf 4630618117) (lf 117657945423896) (lf 4630618117) (lf 4630618117)) (node (lf 103915460010125) (lf 7379562420672666271798) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989769924) (lf 1130511268676403222) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16712130743) (lf 130851950936086) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 1116976278525476888) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 8265123232001670463546) (lf 105015777091763) (lf 105015777091763)) (node (lf 118211661586583) (lf 1130511269750145062) (lf 118211661586583) (lf 118211661586583)) (node (lf 3514795) (lf 96768432144426) (lf 3514795) (lf 3514795))) (node (node (lf 828746454143238280) (lf 126457259802696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11732696719620923932718) (lf 112157300392012) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 1153045214564942032) (lf 1130517868967493702) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424567) (lf 15972810856) (lf 3424567) (lf 3424567))) (node (node (lf 12148121765) (lf 918828889097732140) (lf 12148121765) (lf 12148121765)) (node (lf 43435608825923) (lf 1130491476527284232) (lf 43435608825923) (lf 43435608825923)) (node (lf 876589) (lf 107761266884616) (lf 876589) (lf 876589)) (lf 3482023))) (node (node (node (lf 188423) (lf 9371720692151699734552) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 954863183674900534) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 1130511268944838682) (lf 53331750412361) (lf 53331750412361)) (node (lf 140754200461496) (lf 12349341728) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 117108257235091) (lf 105565196386356) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639129) (lf 7822320312737077985344) (lf 12416639129) (lf 12416639129)) (node (lf 12765570287405265141786) (lf 1130517867088445482) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260687) (lf 130853695766576) (lf 3260687) (lf 3260687))) (node (node (lf 1564833) (lf 119861129461846) (lf 1564833) (lf 1564833)) (node (lf 175926223028272) (lf 116555346903124) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731139264581) (lf 1130534362313244752) (lf 57731139264581) (lf 57731139264581)) (lf 3522881)) (node (node (lf 15503646887) (lf 1144008871808679980) (lf 15503646887) (lf 15503646887)) (node (lf 126458200129735) (lf 1130514566271811592) (lf 126458200129735) (lf 126458200129735)) (node (lf 17248936145) (lf 93467883945996) (lf 17248936145) (lf 17248936145)) (lf 3416479))) (node (node (node (lf 352267) (lf 837753100688637976) (lf 352267) (lf 352267)) (node (lf 3557187619) (lf 1035927976699265078) (lf 3557187619) (lf 3557187619)) (node (lf 5839151171) (lf 1130511269347491872) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884563640414) (lf 10738270240) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10256777027746147745798) (lf 119858981978166) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1414164371814563866) (lf 8265123235300205346880) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1826911) (lf 1130534360165761072) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 107764890763326) (lf 3277083) (lf 3277083))) (node (node (lf 12953329817) (lf 15435874404) (lf 12953329817) (lf 12953329817)) (node (lf 13356277955) (lf 117654858530902) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 81372987424776) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342673)) (node (node (lf 101166882275464) (lf 9371846808334429126708) (lf 101166882275464) (lf 101166882275464)) (node (lf 110514274869385) (lf 1103478675124649996) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056437) (lf 720657311219318804) (lf 2056437) (lf 2056437)) (lf 819207)))) (node (node (node (node (lf 1597573) (lf 117654455762955) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 1144013269855141940) (lf 24741897609229) (lf 24741897609229)) (node (lf 14631403723) (lf 1130517865612050452) (lf 14631403723) (lf 14631403723)) (node (lf 8121147495) (lf 87970996813846) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 9371900836136794882072) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 900822186766958650) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653364932) (lf 1130512369127571492) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162371) (lf 7453277330577507614758) (lf 3162371) (lf 3162371))) (node (node (lf 1261025489527668744) (lf 117660629778496) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1564735) (lf 963880278131654728) (lf 1564735) (lf 1564735)) (node (lf 1144037465621479638) (lf 1103503967247908926) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211569) (lf 13288407110) (lf 3211569) (lf 3211569))) (node (node (lf 8338730055520019054755) (lf 7084387488397454164012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111478853827) (lf 1144040757645852772) (lf 117111478853827) (lf 117111478853827)) (node (lf 1621361843598311496) (lf 7231916385199915925512) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3539297))) (node (node (node (lf 9463472261) (lf 126454038577176) (lf 9463472261) (lf 9463472261)) (node (lf 846771849111306380) (lf 864791190724673590) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465227) (lf 16442900502) (lf 5436465227) (lf 5436465227)) (node (lf 16577781975) (lf 93468823470106) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 1143997876692402200) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 9371927876426256826426) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917328870719638) (lf 16443031590) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211529) (lf 108863060230186) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707987) (lf 13691027532) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953575611) (lf 1117004865827848268) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564843680) (lf 1130534361642156102) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3391803)) (node (node (lf 810742502000967812) (lf 9150539918246993887276) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98530627489893313900199942) (lf 1103475376321282056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 9127657480) (lf 1957999) (lf 1957999)) (lf 3506547))) (node (node (node (lf 9739988966106397196292) (lf 810731502924365848) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1369129474381430828) (lf 963870382527004726) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12396644407632502292496) (lf 16442933274) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2105595) (lf 855771897110446112) (lf 2105595) (lf 2105595))) (node (node (lf 117110136316053) (lf 119858847760436) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 900825485301841984) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675210) (lf 1130534359763107882) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195157) (lf 13154844740) (lf 3195157) (lf 3195157))) (node (node (lf 1826971) (lf 14362165334) (lf 1826971) (lf 1826971)) (node (lf 106115691323553) (lf 9371981933915436531796) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258149) (lf 2056296) (lf 7047258149) (lf 7047258149)) (lf 3162439)) (node (node (lf 11208532105) (lf 819754095341912116) (lf 11208532105) (lf 11208532105)) (node (lf 57729259987013) (lf 1130525561388253192) (lf 57729259987013) (lf 57729259987013)) (node (lf 17181819088) (lf 101164465848332) (lf 17181819088) (lf 17181819088)) (lf 3441023))) (node (node (node (lf 9887797105876965343236) (lf 7822284261949826400280) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282405043) (lf 1035927976967716918) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 1130517866417356832) (lf 14430150867) (lf 14430150867)) (node (lf 140204310388959) (lf 7231916400593078714404) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 100615582834835) (lf 139650191573046) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916399583387) (lf 1008911876358930496) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701911) (lf 138002669437008) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244321) (lf 111063425695806) (lf 3244321) (lf 3244321))) (node (node (lf 123158188531864) (lf 15435907174) (lf 123158188531864) (lf 123158188531864)) (node (lf 13624729795) (lf 9372062999808240975958) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 82472499068936) (lf 127008828350631) (lf 127008828350631)) (lf 3490133)) (node (node (lf 58827026571307) (lf 954862083760619572) (lf 58827026571307) (lf 58827026571307)) (node (lf 936859236700815496) (lf 1130512367516958732) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056439) (lf 6494019607249497178132) (lf 2056439) (lf 2056439)) (lf 868363))))) (node (node (node (node (node (lf 155653) (lf 98962757812235) (lf 155653) (lf 155653)) (node (lf 90068884532267570048622602) (lf 963869283015376948) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 50032947060803) (lf 137998105378828) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056403) (lf 855785094202769428) (lf 2056403) (lf 2056403))) (node (node (lf 112161729912964) (lf 900803495069286424) (lf 112161729912964) (lf 112161729912964)) (node (lf 12282388643) (lf 7379562422871689527354) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 134700912672800) (lf 14430134467) (lf 14430134467)) (node (lf 9445881521099197104318) (lf 104464611000356) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118209782145171) (lf 117660227125306) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224227824150620029082) (lf 1116998268758032448) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12913153249393756520526) (lf 16845832296) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3162407) (lf 8781650082664010203198) (lf 3162407) (lf 3162407))) (node (node (lf 2886000675) (lf 139654620758136) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 1144034160576069722) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846534) (lf 7305631303900850290696) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490135))) (node (node (node (lf 1089541) (lf 98966247473176) (lf 1089541) (lf 1089541)) (node (lf 103915728511147) (lf 7896044233139708969014) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082885) (lf 1130491477466808342) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800631) (lf 7453277321781414592534) (lf 8523800631) (lf 8523800631))) (node (node (lf 5436088337) (lf 981868288362102808) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424645268) (lf 954865382295502906) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1130525563267301412) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 104464745218086) (lf 3252619) (lf 3252619))) (node (node (lf 88520954912905) (lf 136352327729216) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956087) (lf 109958277136456) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457250336) (lf 1130512371275055172) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391797) (lf 8191291228506517274698) (lf 3391797) (lf 3391797))) (node (node (lf 55528894275589) (lf 7379562415175108132908) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747289221) (lf 1103458883646619656) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181459499) (lf 12349145096) (lf 7181459499) (lf 7181459499)) (lf 3309929))) (node (node (node (lf 11074117765) (lf 7084324427007554584600) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 900819988146356278) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 1130491477735243802) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161192) (lf 10335617050) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46732801122323) (lf 117659287601196) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651826838) (lf 1116994970223149114) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 1103478677137915946) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 101166881767472) (lf 3195149) (lf 3195149))) (node (node (lf 12550627475) (lf 119860995244116) (lf 12550627475) (lf 12550627475)) (node (lf 12819325111) (lf 963886875604074580) (lf 12819325111) (lf 12819325111)) (node (lf 6913024067) (lf 138002266128458) (lf 6913024067) (lf 6913024067)) (lf 3244351)) (node (node (lf 10846928735012479320070) (lf 9371909854331165917228) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118210990497987) (lf 138001058430984) (lf 118210990497987) (lf 118210990497987)) (node (lf 69826438324271) (lf 82472767504396) (lf 69826438324271) (lf 69826438324271)) (lf 3424633))) (node (node (node (lf 10268778629) (lf 8486322012608304431128) (lf 10268778629) (lf 10268778629)) (node (lf 12953460909) (lf 981884781036519478) (lf 12953460909) (lf 12953460909)) (node (lf 15101206729) (lf 1130494776672829472) (lf 15101206729) (lf 15101206729)) (node (lf 2105533) (lf 108862389141536) (lf 2105533) (lf 2105533))) (node (node (lf 7822230218758660702340) (lf 136351522422836) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9150449853405433594008) (lf 9371864829330008408128) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15101305051) (lf 1130514568956166192) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 13960151120) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 136354072559706) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595480224) (lf 9150566962934502342742) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029942616135) (lf 1130534363252768862) (lf 61029942616135) (lf 61029942616135)) (lf 3342663)) (node (node (lf 11879620745) (lf 864790091213045812) (lf 11879620745) (lf 11879620745)) (node (lf 57729796874309) (lf 1130488178260787212) (lf 57729796874309) (lf 57729796874309)) (node (lf 974931) (lf 9396092940) (lf 974931) (lf 974931)) (lf 83569594793991)))) (node (node (node (node (lf 286731) (lf 102261695397899) (lf 286731) (lf 286731)) (node (lf 11544125602) (lf 981883681927544884) (lf 11544125602) (lf 11544125602)) (node (lf 58829979607107) (lf 1130491477332590612) (lf 58829979607107) (lf 58829979607107)) (node (lf 1728691) (lf 104463537258516) (lf 1728691) (lf 1728691))) (node (node (lf 385041) (lf 7822338305145354944536) (lf 385041) (lf 385041)) (node (lf 6863008549520194945170) (lf 864793389747929146) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1744981) (lf 1103475378200330276) (lf 1744981) (lf 1744981)) (node (lf 17249067201) (lf 114360215797796) (lf 17249067201) (lf 17249067201))) (node (node (lf 18143619768341) (lf 126456320278586) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559227) (lf 1144019866924957760) (lf 12953559227) (lf 12953559227)) (node (lf 140202833862871) (lf 1103490773108179006) (lf 140202833862871) (lf 140202833862871)) (node (lf 3309863) (lf 13154189380) (lf 3309863) (lf 3309863))) (node (node (lf 12013838499) (lf 9150395803058917769260) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 1035951066443448416) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720617126) (lf 720650714149552136) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3277151))) (node (node (node (lf 4630585349) (lf 109961363914776) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511141) (lf 837769593363054646) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793849485) (lf 1130500273559961622) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114800375) (lf 111060741341206) (lf 17114800375) (lf 17114800375))) (node (node (lf 1812111379) (lf 9371954879332323426328) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 963872581550260282) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12618104422856248672278) (lf 138001058676774) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3350935) (lf 11140923430) (lf 3350935) (lf 3350935))) (node (node (lf 6789122479188201341064) (lf 119860189937736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823216705583) (lf 9371909871923351961676) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345490593) (lf 1130525565414785092) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522869) (lf 13959495760) (lf 3522869) (lf 3522869))) (node (node (lf 10773348927599370608644) (lf 9371810775139363586092) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 954875284410613892) (lf 1103466580228128776) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13355938164155175485482) (lf 104462731952136) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3211631))) (node (node (node (lf 13221798021) (lf 8486276976612030644248) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 918834386253217846) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 1130500273828397082) (lf 7449862223) (lf 7449862223)) (node (lf 140754200477940) (lf 93469226123296) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10182981044251920580612) (lf 11543593004) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107974297) (lf 1116994970223198266) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558297154224275482) (lf 1130511270018580522) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162383) (lf 111062486171696) (lf 3162383) (lf 3162383))) (node (node (lf 119859250946194) (lf 14227947604) (lf 119859250946194) (lf 119859250946194)) (node (lf 1144019871287689398) (lf 1008922871475208276) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15504007331) (lf 1130525566220091472) (lf 15504007331) (lf 15504007331)) (lf 3408193)) (node (node (lf 88859811120685952352403462) (lf 1144008871808630828) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117661167575234) (lf 1130511267736879112) (lf 117661167575234) (lf 117661167575234)) (node (lf 13503584176538181550126) (lf 90169349013516) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539321))) (node (node (node (lf 109961364447364) (lf 7379535382582227583000) (lf 109961364447364) (lf 109961364447364)) (node (lf 1466419) (lf 1008906378800791606) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 1103486373048336416) (lf 6107603027) (lf 6107603027)) (node (lf 1153058959936684220) (lf 114359947362336) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 47832447000599) (lf 109963377180726) (lf 47832447000599) (lf 47832447000599)) (node (lf 32439015923739) (lf 963875880085143616) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305037) (lf 1103503966308384816) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 15973417070) (lf 3162395) (lf 3162395))) (node (node (lf 1297071879269580816) (lf 15033253984) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 4765294659) (lf 9150593984532266614870) (lf 4765294659) (lf 4765294659)) (node (lf 56631493189671) (lf 7010393326728413020168) (lf 56631493189671) (lf 56631493189671)) (lf 3359055)) (node (node (lf 101166882275492) (lf 8265042163909842763828) (lf 101166882275492) (lf 101166882275492)) (node (lf 12101532530700077023240) (lf 1130494775330652172) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 679987) (lf 84672327663636) (lf 679987) (lf 679987)) (lf 14630469639)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116554944118791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 9371954894725486215220) (lf 1417261) (lf 1417261)) (node (lf 120410282221763) (lf 134702523645972) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007221) (lf 130851816718356) (lf 2007221) (lf 2007221))) (node (node (lf 1140957193) (lf 9371864807339775852568) (lf 1140957193) (lf 1140957193)) (node (lf 1387137825643986964) (lf 9371810782835944980538) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 186922681532436) (lf 138001058660388) (lf 186922681532436) (lf 186922681532436)) (node (lf 2105569) (lf 11006705700) (lf 2105569) (lf 2105569))) (node (node (lf 1261025489527685140) (lf 109964048269376) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953559213) (lf 954873079279550536) (lf 12953559213) (lf 12953559213)) (node (lf 14967070935) (lf 1130517868430622782) (lf 14967070935) (lf 14967070935)) (node (lf 3244331) (lf 111063962566726) (lf 3244331) (lf 3244331))) (node (node (lf 15235080355) (lf 819749697295401004) (lf 15235080355) (lf 15235080355)) (node (lf 97926090784102505085681668) (lf 1117015860944126048) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755017) (lf 828753600028393480) (lf 66527500755017) (lf 66527500755017)) (lf 3440993))) (node (node (node (lf 2483200005) (lf 119856968712216) (lf 2483200005) (lf 2483200005)) (node (lf 846773498580123812) (lf 7527136373262611120182) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989769868) (lf 1130512368188047382) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114783975) (lf 87971265249306) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094675) (lf 1143997876692353048) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 981886980059775034) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068487) (lf 1130512369261789222) (lf 135804653068487) (lf 135804653068487)) (node (lf 3547567) (lf 12349423658) (lf 3547567) (lf 3547567))) (node (node (lf 828750302635278472) (lf 13422641224) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11732696719620923899950) (lf 1117004865827799116) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1013431976714698912) (lf 16443293766) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473719) (lf 1071978764487688286) (lf 3473719) (lf 3473719))) (node (node (lf 11611185285) (lf 9150503889449974857772) (lf 11611185285) (lf 11611185285)) (node (lf 47833655337027) (lf 1103472077786349576) (lf 47833655337027) (lf 47833655337027)) (node (lf 827469) (lf 7674737322161552801800) (lf 827469) (lf 827469)) (lf 3359091))) (node (node (node (lf 319495) (lf 7379508360984463310872) (lf 319495) (lf 319495)) (node (lf 35737416622125) (lf 9371900852629469298742) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395977) (lf 1130512368456482842) (lf 53331750395977) (lf 53331750395977)) (node (lf 2089211) (lf 101165808025632) (lf 2089211) (lf 2089211))) (node (node (lf 117110136283283) (lf 109963242962996) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622839) (lf 7896107289032050409536) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 16845717546) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 909831590682116158) (lf 3293455) (lf 3293455))) (node (node (lf 1826977) (lf 123159664394326) (lf 1826977) (lf 1826977)) (node (lf 175926223028256) (lf 1117009263874310228) (lf 175926223028256) (lf 175926223028256)) (node (lf 6778806341) (lf 16443490398) (lf 6778806341) (lf 6778806341)) (lf 3547567)) (node (node (lf 126456052375714) (lf 9372062976718496792620) (lf 126456052375714) (lf 126456052375714)) (node (lf 126458200121538) (lf 1130517864806744072) (lf 126458200121538) (lf 126458200121538)) (node (lf 17248936113) (lf 7010555458514021908492) (lf 17248936113) (lf 17248936113)) (lf 3359103))) (node (node (node (lf 614411) (lf 9371783742546483036184) (lf 614411) (lf 614411)) (node (lf 3557187603) (lf 100062672486454) (lf 3557187603) (lf 3557187603)) (node (lf 5839151123) (lf 1130512368859136032) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884563640382) (lf 130852622024736) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10256777044238889312274) (lf 12214632502) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1414162721943142426) (lf 981890278594658368) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690034775) (lf 138001461477438) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 882809987549134910) (lf 3293467) (lf 3293467))) (node (node (lf 15100813465) (lf 868452) (lf 15100813465) (lf 15100813465)) (node (lf 13624713411) (lf 1144031961552814166) (lf 13624713411) (lf 13624713411)) (node (lf 108203214755541699262988326) (lf 5903633718300100444168) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375445)) (node (node (lf 101166882259080) (lf 7822338320538517733428) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912455614601) (lf 1130500272888872972) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007267) (lf 6272631656766815633428) (lf 2007267) (lf 2007267)) (lf 819211)))) (node (node (node (node (lf 1335443) (lf 123152013983751) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 1144013269855191092) (lf 26941055082509) (lf 26941055082509)) (node (lf 14631395522) (lf 16442884116) (lf 14631395522) (lf 14631395522)) (node (lf 8121147479) (lf 720658410730946582) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731785) (lf 8265105198911463276568) (lf 2214731785) (lf 2214731785)) (node (lf 9002857885867424759972) (lf 9371846811632964010042) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 1103492970386636836) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3187075) (lf 891813892429758502) (lf 3187075) (lf 3187075))) (node (node (lf 84122774184073) (lf 119859653066816) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356244535) (lf 963880278534307912) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 1130525565012131902) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 130855172161606) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 7379535393577343860780) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 136347495776356) (lf 117111747289283) (lf 117111747289283)) (node (lf 1621361843598295112) (lf 7453277314084833198088) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3391845))) (node (node (node (lf 10000343173) (lf 10201415704) (lf 10000343173) (lf 10000343173)) (node (lf 846773498580074636) (lf 8486367065097252634678) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465223) (lf 16845553686) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 855785094605422618) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 9372062965723380514840) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 1008908577824047162) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 16845684774) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227913) (lf 111062083518506) (lf 3227913) (lf 3227913))) (node (node (lf 1270046982567772170) (lf 126457528238156) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 140200686117051) (lf 1144026463994724428) (lf 140200686117051) (lf 140200686117051)) (node (lf 1153045214430625952) (lf 1130517869235929162) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3440955)) (node (node (lf 1368103) (lf 8043744281021662281772) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1130496974085505032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324327) (lf 999873891047030792) (lf 69826438324327) (lf 69826438324327)) (lf 3539315))) (node (node (node (lf 79791760533807327459983364) (lf 6863008534118911098904) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1369121227842879504) (lf 8486466144289054965814) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396644407632502259728) (lf 1130525562596212762) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056413) (lf 7305793446681575456800) (lf 2056413) (lf 2056413))) (node (node (lf 117110136283269) (lf 123157382692916) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622837) (lf 900825485704495168) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 138001058758704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277077) (lf 936857586492899398) (lf 3277077) (lf 3277077))) (node (node (lf 1564823) (lf 139652339056726) (lf 1564823) (lf 1564823)) (node (lf 106115288670369) (lf 1117009263874359380) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139018789) (lf 16443621486) (lf 57731139018789) (lf 57731139018789)) (lf 3211591)) (node (node (lf 12416589991) (lf 7379535397975390371892) (lf 12416589991) (lf 12416589991)) (node (lf 40136939708425) (lf 134699302060040) (lf 40136939708425) (lf 40136939708425)) (node (lf 17181819056) (lf 107761535320076) (lf 17181819056) (lf 17181819056)) (lf 3506559))) (node (node (node (lf 81000834017446539126980612) (lf 8265006119719660945432) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550840499) (lf 9371981917422762115126) (lf 12550840499) (lf 12550840499)) (node (lf 14698586323) (lf 16442982432) (lf 14698586323) (lf 14698586323)) (node (lf 140204310388927) (lf 7674638258362913259556) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12282175639) (lf 105565599039546) (lf 12282175639) (lf 12282175639)) (node (lf 105015911276715) (lf 1008911876761583680) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701903) (lf 2007224) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277089) (lf 114361960628286) (lf 3277089) (lf 3277089))) (node (node (lf 1335331) (lf 136354877866086) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 1008926170010091610) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 6125039683181291503624) (lf 135805726941383) (lf 135805726941383)) (lf 3539285)) (node (node (lf 58827831877675) (lf 954862084163272756) (lf 58827831877675) (lf 58827831877675)) (node (lf 110514207752328) (lf 1130514566540247052) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023651) (lf 828755799856988180) (lf 2023651) (lf 2023651)) (lf 837764092583575559))))) (node (node (node (node (node (lf 286725) (lf 864791188308672523) (lf 286725) (lf 286725)) (node (lf 90068884532267569981440010) (lf 9371909858729212428340) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979623499) (lf 1130534357749841932) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056371) (lf 882806691967041556) (lf 2056371) (lf 2056371))) (node (node (lf 13691617421) (lf 900803495471939608) (lf 13691617421) (lf 13691617421)) (node (lf 12282388627) (lf 7527136375461634375738) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 137999447556128) (lf 14430134419) (lf 14430134419)) (node (lf 17249067257) (lf 8781532974780047196196) (lf 17249067257) (lf 17249067257))) (node (node (lf 14429905047) (lf 119859250413626) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 1144019866924908608) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913288357382577635406) (lf 138004682702958) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3211559) (lf 108864805060676) (lf 3211559) (lf 3211559))) (node (node (lf 3422871587) (lf 8264952087519248678956) (lf 3422871587) (lf 3422871587)) (node (lf 1613893) (lf 9371981937213971415130) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 7453205256490795139080) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359067))) (node (node (node (lf 872488965) (lf 100065759117336) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 8043618185729653817398) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301387) (lf 1130493676490096662) (lf 121510062301387) (lf 121510062301387)) (node (lf 7986798679) (lf 96767089967126) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436219409) (lf 981868288764755992) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 954865382698156090) (lf 1499191) (lf 1499191)) (node (lf 52232641470487) (lf 1130534359360454692) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260675) (lf 8191210143922015158310) (lf 3260675) (lf 3260675))) (node (node (lf 101715631349909) (lf 139650862661696) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823350956079) (lf 954875277900152908) (lf 69823350956079) (lf 69823350956079)) (node (lf 1585320401457250336) (lf 1130517868833275972) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424565) (lf 122059347443786) (lf 3424565) (lf 3424565))) (node (node (lf 10773132750418740527108) (lf 7822284272944942678060) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 954875284611965122) (lf 1130480481410842632) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7181262891) (lf 101164197412872) (lf 7181262891) (lf 7181262891)) (lf 3342697))) (node (node (node (lf 13221601413) (lf 7527046284777389129752) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 9371846809433940754486) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 1130493676758532122) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161192) (lf 7674584212968361459744) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46732801155093) (lf 119858310889516) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 1144016568390025274) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905947) (lf 1130500274902138922) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244301) (lf 104465416306736) (lf 3244301) (lf 3244301))) (node (node (lf 14698111123) (lf 123159530176596) (lf 14698111123) (lf 14698111123)) (node (lf 140200551866551) (lf 9371909876321398472788) (lf 140200551866551) (lf 140200551866551)) (node (lf 7181459523) (lf 1130534361910591562) (lf 7181459523) (lf 7181459523)) (lf 3277119)) (node (node (lf 10847144907794593103878) (lf 981879283478380588) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007083520195) (lf 1103486371437723656) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826438291535) (lf 6125039685380314759180) (lf 69826438291535) (lf 69826438291535)) (lf 3449251))) (node (node (node (lf 110511187370117) (lf 819738702179123224) (lf 110511187370117) (lf 110511187370117)) (node (lf 1450157) (lf 8486484158687564480566) (lf 1450157) (lf 1450157)) (node (lf 123159329734856) (lf 1130496975696117792) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007261) (lf 891800694129475616) (lf 2007261) (lf 2007261))) (node (node (lf 954862087049461892) (lf 139650057355316) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1531963) (lf 954868680830386240) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 1103496269726875696) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 114361558171728) (lf 3293463) (lf 3293463))) (node (node (lf 35736342700049) (lf 139652607492186) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602264933327044768) (lf 9371927891819419615318) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029942616103) (lf 138004682096744) (lf 61029942616103) (lf 61029942616103)) (lf 3457353)) (node (node (lf 12416491657) (lf 864790091615698996) (lf 12416491657) (lf 12416491657)) (node (lf 44535120437257) (lf 1130491476795719692) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 130851279847436) (lf 974899) (lf 974899)) (lf 83569594793995)))) (node (node (node (node (lf 286739) (lf 105560230330375) (lf 286739) (lf 286739)) (node (lf 12483657899) (lf 9371927873127721943092) (lf 12483657899) (lf 12483657899)) (node (lf 99740291179273090748661770) (lf 1130494775867523092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224480056518695862450) (lf 111060607123476) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647185) (lf 7896125281440327368728) (lf 647185) (lf 647185)) (node (lf 1482805) (lf 8486367067296275890234) (lf 1482805) (lf 1482805)) (node (lf 186922681647172) (lf 1130496975964553252) (lf 186922681647172) (lf 186922681647172)) (node (lf 2105593) (lf 8191291207615796346916) (lf 2105593) (lf 2105593))) (node (node (lf 13745439023113) (lf 12483117114) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107381) (lf 9372062987713613070400) (lf 12685107381) (lf 12685107381)) (node (lf 15101321431) (lf 1130512370872401982) (lf 15101321431) (lf 15101321431)) (node (lf 3326247) (lf 130855037943876) (lf 3326247) (lf 3326247))) (node (node (lf 15235063971) (lf 7084369473998944649260) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 123152416669792) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 7231862342004387381256) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 112160387203096) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 9150422830154240180278) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 138001058545686) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 114359276273686) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 1035911484024848408) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 963872581952913466) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12618104419007622332438) (lf 1103486373450989606) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3449251) (lf 130853024677926) (lf 3449251) (lf 3449251))) (node (node (lf 720660063086346376) (lf 123158724870216) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216672815) (lf 1008918473428697164) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709890896033) (lf 1130534361507938372) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359031) (lf 130855843250256) (lf 3359031) (lf 3359031))) (node (node (lf 11611185315) (lf 900814490588217388) (lf 11611185315) (lf 11611185315)) (node (lf 954875284611965060) (lf 1130488177992351752) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 876645) (lf 7305793433487435923464) (lf 876645) (lf 876645)) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 774702705905336344) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468967) (lf 9371864823832450269238) (lf 7449468967) (lf 7449468967)) (node (lf 100949364644900102929465414) (lf 138001058578458) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1153058410315284664) (lf 96767761055776) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182981059645284720658) (lf 100067638165556) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 12953526455) (lf 1144016568390074426) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224209946) (lf 1130512369530224682) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211535) (lf 114361021104176) (lf 3211535) (lf 3211535))) (node (node (lf 1319067) (lf 136353669906516) (lf 1319067) (lf 1319067)) (node (lf 1581121) (lf 1008922871877861460) (lf 1581121) (lf 1581121)) (node (lf 126459072495778) (lf 138002668781648) (lf 126459072495778) (lf 126459072495778)) (lf 3440961)) (node (node (lf 12282290339) (lf 1035922479409578028) (lf 12282290339) (lf 12282290339)) (node (lf 126457260597442) (lf 1130512367248523272) (lf 126457260597442) (lf 126457260597442)) (node (lf 17114718439) (lf 6494001588452941152268) (lf 17114718439) (lf 17114718439)) (lf 3187075))) (node (node (node (lf 106507) (lf 7896044216647034552344) (lf 106507) (lf 106507)) (node (lf 3691421747) (lf 8486511180285328752694) (lf 3691421747) (lf 3691421747)) (node (lf 5704933443) (lf 1130507970812559392) (lf 5704933443) (lf 5704933443)) (node (lf 2089087) (lf 936836690403262496) (lf 2089087) (lf 2089087))) (node (node (lf 47832446984211) (lf 112162400469046) (lf 47832446984211) (lf 47832446984211)) (node (lf 1414164371814629418) (lf 963875880487796800) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832804045) (lf 1130525564072607792) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 130854232637544) (lf 3195163) (lf 3195163))) (node (node (lf 1297089471455625232) (lf 136354475212896) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5033730115) (lf 9371954913417183887446) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 76974940848136) (lf 61029808136231) (lf 61029808136231)) (lf 3178833)) (node (node (lf 96768164659336) (lf 900818888232075316) (lf 96768164659336) (lf 96768164659336)) (node (lf 12101532530700077006856) (lf 1103475376589717516) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1666396739890462770) (lf 828750302298767380) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 14630469643)))) (node (node (node (node (lf 1204357) (lf 1008923970718318603) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 1035926877187637300) (lf 26941055131685) (lf 26941055131685)) (node (lf 119860459299010) (lf 138001058529300) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023543) (lf 6493974572352735019030) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 954846690597830680) (lf 2214731789) (lf 2214731789)) (node (lf 169328347742228) (lf 7822320309438543102010) (lf 169328347742228) (lf 169328347742228)) (node (lf 117112149942421) (lf 1130507971080994852) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105537) (lf 130852890460196) (lf 2105537) (lf 2105537))) (node (node (lf 1261021641035644936) (lf 112163071557696) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12685058221) (lf 9371900862525073948744) (lf 12685058221) (lf 12685058221)) (node (lf 17114587355) (lf 16443228222) (lf 17114587355) (lf 17114587355)) (node (lf 3309867) (lf 8191264204709729747014) (lf 3309867) (lf 3309867))) (node (node (lf 12013887651) (lf 9150404810258172526636) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 1144037459111002208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 7010510420318724866056) (lf 66527500738633) (lf 66527500738633)) (lf 3490145))) (node (node (node (lf 4630814725) (lf 123155503644696) (lf 4630814725) (lf 4630814725)) (node (lf 792728653582860428) (lf 7896071254737473241142) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990904631520952460) (lf 1130514567211335702) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114783959) (lf 720660609754202138) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013707411) (lf 1035911484293300248) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 8486484160886587736122) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976533143) (lf 1130514568285077542) (lf 122609976533143) (lf 122609976533143)) (node (lf 3383707) (lf 101166479114282) (lf 3383707) (lf 3383707))) (node (node (lf 828750302635262088) (lf 136352864600136) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11732696719070832541742) (lf 1144026463994675276) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1153045214564941984) (lf 1130525565549002822) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522871)) (node (node (lf 12148056197) (lf 9371864818334892130348) (lf 12148056197) (lf 12148056197)) (node (lf 56630687899719) (lf 1130493675550572552) (lf 56630687899719) (lf 56630687899719)) (node (lf 827437) (lf 108860778528776) (lf 827437) (lf 827437)) (lf 3391859))) (node (node (node (lf 581639) (lf 8264952076524132401176) (lf 581639) (lf 581639)) (node (lf 35737416605713) (lf 8043744286519220420662) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553310987325458780586000) (lf 1130514567479771162) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056411) (lf 7305766425083811184672) (lf 2056411) (lf 2056411))) (node (node (lf 99516071190661) (lf 116560312827956) (lf 99516071190661) (lf 99516071190661)) (node (lf 136901614297241) (lf 8043681241621995257920) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245001371) (lf 1130525563669954602) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 12752191550) (lf 3326223) (lf 3326223))) (node (node (lf 1269911) (lf 14362116182) (lf 1269911) (lf 1269911)) (node (lf 175926222913568) (lf 1144030862041186388) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806309) (lf 16846143582) (lf 6778806309) (lf 6778806309)) (lf 3178821)) (node (node (lf 11879637157) (lf 8264961099116549947444) (lf 11879637157) (lf 11879637157)) (node (lf 1646665) (lf 16442785800) (lf 1646665) (lf 1646665)) (node (lf 16040730801) (lf 96766418878476) (lf 16040730801) (lf 16040730801)) (lf 3383707))) (node (node (node (lf 1155085) (lf 7379562404179991855128) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 1116992771199893558) (lf 3959873587) (lf 3959873587)) (node (lf 6107586627) (lf 1130514567882424352) (lf 6107586627) (lf 6107586627)) (node (lf 1720444884563509310) (lf 999887085186564128) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10256777044238822162438) (lf 126456051843126) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105016045559979) (lf 981890278997311552) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034767) (lf 138001998348358) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178785) (lf 108864402407486) (lf 3178785) (lf 3178785))) (node (node (lf 15101075617) (lf 16643981412) (lf 15101075617) (lf 15101075617)) (node (lf 14161584323) (lf 9371981935014948159574) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 6493929528659879837704) (lf 131407143526599) (lf 131407143526599)) (lf 3391829)) (node (node (lf 1400875) (lf 918833286741590068) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 1130507969470382092) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007251) (lf 6493992585651732906004) (lf 2007251) (lf 2007251)) (lf 15435874315)))) (node (node (node (node (lf 1597587) (lf 123152013983755) (lf 1597587) (lf 1597587)) (node (lf 3288703013) (lf 7084387493895012302902) (lf 3288703013) (lf 3288703013)) (node (lf 1679437) (lf 134700107366420) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 90170020102166) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473609) (lf 963853889852588056) (lf 3288473609) (lf 3288473609)) (node (lf 9002857885867424759956) (lf 918836585276473402) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 1130514568150859812) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 12349390886) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462613) (lf 12885721152) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356244527) (lf 1008916274405441608) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332689952801) (lf 134702925938750) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260721) (lf 999907975907491910) (lf 3260721) (lf 3260721))) (node (node (lf 29140078338083) (lf 8043618180232095678508) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111747322053) (lf 139646433312868) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449960547) (lf 855785093397463048) (lf 7449960547) (lf 7449960547)) (lf 3457383))) (node (node (node (lf 11074084997) (lf 136349643374616) (lf 11074084997) (lf 11074084997)) (node (lf 3288719403) (lf 864791191127326774) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 1130525562327777302) (lf 6376005711) (lf 6376005711)) (node (lf 16577650871) (lf 12349292570) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 100067101294636) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 1008908578226700346) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 1130525563401519142) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293449) (lf 114360618450986) (lf 3293449) (lf 3293449))) (node (node (lf 1270064574753816586) (lf 13691076684) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12953575607) (lf 8043744303011894837332) (lf 12953575607) (lf 12953575607)) (node (lf 6913040483) (lf 16443326538) (lf 6913040483) (lf 6913040483)) (lf 3473723)) (node (node (lf 30239724199971) (lf 8265105209906579554348) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217821732469624815622) (lf 1103478674856214536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076833871) (lf 81373255860236) (lf 61030076833871) (lf 61030076833871)) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 7084369463003828371480) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11215908654132681342992) (lf 9150548930943806783542) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085556937) (lf 137999044902938) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056381) (lf 107762877497376) (lf 2056381) (lf 2056381))) (node (node (lf 810731505810817156) (lf 12080414772) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953526425) (lf 9371846814931498893376) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029609626) (lf 1130507971886301232) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162391) (lf 13289062470) (lf 3162391) (lf 3162391))) (node (node (lf 1826967) (lf 123159932829786) (lf 1826967) (lf 1826967)) (node (lf 7121298999747529801888) (lf 1144030862041235540) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6778560549) (lf 16846274670) (lf 6778560549) (lf 6778560549)) (lf 3227975)) (node (node (lf 11879637129) (lf 837768493448773684) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874311) (lf 137997836943368) (lf 57729796874311) (lf 57729796874311)) (node (lf 15973613744) (lf 108861046964236) (lf 15973613744) (lf 15973613744)) (lf 3539327))) (node (node (node (lf 112711552835717) (lf 864774698050256920) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170915) (lf 1116992771199942710) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 16845635616) (lf 14295916739) (lf 14295916739)) (node (lf 9445881521099734106334) (lf 96768029491236) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14429659287) (lf 109963645616186) (lf 14429659287) (lf 14429659287)) (node (lf 105015911211163) (lf 9371954901322555981888) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451415) (lf 2056376) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178789) (lf 122058542137406) (lf 3178789) (lf 3178789))) (node (node (lf 2617548835) (lf 139653412798566) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 1008926170412744794) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941351) (lf 6493974564656153624584) (lf 135805726941351) (lf 135805726941351)) (lf 3359063)) (node (node (lf 58827831861283) (lf 9371900851529957670964) (lf 58827831861283) (lf 58827831861283)) (node (lf 114362699792520) (lf 1130517865075179532) (lf 114362699792520) (lf 114362699792520)) (node (lf 2023635) (lf 93468420816916) (lf 2023635) (lf 2023635)) (lf 94564711235591))))))
set_option maxRecDepth 524288 in
private def p31685 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41961b884a90785418e2b783bca0c3195c223844b19ca3e1c671505f8b560dc42648412a0bb024c366869d0e32097282dcf871a6d416637180f0a0af02bc0ac8c4aa0ab31547c38c56a0a7016c00280f0a0a316ac67c504f8fa21c6a826d0490125411e8238092a0971efc37150498dc61efc36850478da63dc407846ab8d561c82822c0090779410e2d58c36a08301c40398c4aa07f325410b8cc8a07b1f3c36f501d80a6407281bc053005602740888ffb80b6024c7fd86b88de71ebc3794ff18cb6177264ccc99176e0f7464d48c78cb240e2350c65f0cb2231c7f886a1206e40ee11a90398322084a81bc6a12022341a81ac5630785404632c865506b20ade15b834c8d43330c81a8cf3206e231c350822719b6091c03980550cb219540b08d651fee024c36886a50e123ffc1539010a06f40d467981531912196432a809d17c2057481b9011a0220d3281bc6070bf607a416150359fe2329c661817f118e08540ac8c6100e240dc81a80a302a6322281bcff702c2359281ac24100aa196432a80931ffa1b441a786a5069a1c2415381c49fe31a8446382150cb21954114822f19b633cc039823f02c205740a98d65188632247fb80530146024c36886a50e123fc46618ffd1ffe40ce1a782a706993fc635088c70452336c039822f19e608fc0b08d651fee0574621805302a6322405180930d9a1a7438c821504b2196432a834f1fe20d324e2c9c50e0940067fe8ff7200140be3e787048d43301c463902d02a6322404b806f0cbe40bc66d823b02c205740ac8d6518863184350811120651a860298ff70d42024c12381d7198540ce0f28be0a0631f44377502f980e231c81681531912025c03782150cb2195c1118213194e0084018815918c201e4361869d0dda05840ae841d1aca310c6a380af099204fa816c65f0cb240ae11c9029847a409e0c58212a04b1f3c3ad5023887a015c04986cd0da21a74352876f0ebe115c27a83baa0431f4436748c7918e341a350c0af00a61a82463d00f19b6196432a81531912231c6798359069a0a9c15c82b71886330c0298185048e078c0f481c5194e2f84382802b013a044480fc69d0d72016a463d00f19b6231c10b8ca70432406c603501d815e024c350c6cd0d9e1b4434e86a10d4a1bdc37786e302de04fc27a80f2a03701140405019838a405e37287af0e154056078805b20271b7c4e2c7cf0d7126f63e886da918f271432b86050bf605840ae81591aca310c4638d471f0e26f2804c26b06d126f669d84c3095226f24e2d0090cae195430285fb02c205740ac8d65188631842648d471f0e271469d501186b2341a4e2c4c309522712807c659041d4036214841aa0171aac38650098cae18142fd816102ba05646b28c6109fe13246a38f8709862312803cf8709854016386900381261aac36a500182aa35927ffc18503893ff612c80930e323fee3e786cc918f318432b84c9118d3fe602180809fef195c22484451feb34ec7c38d469fe7180c2fd81d30b0d3d2630c8f489fe30adc6834fef8caa17427f6c5d10bb91cde34485cf0d011ad6309839f09de126a0cac6b50e6d064e0c981950c1d3fae2488fe98ef61924359c6b30f953f9e7df86b78d6e1f527f2c26b0d2e178a7f1c10105853f8630d85950c893f7e3bd82710d661cac1494fdd8c3219da7d5cfab0e713f6e1498fd98f863f5e3e987249fab1f0c3244fcf8c2a3f3a357c7c50d5e1d3c1a9477f8efe1ade35b87c10c913f4e34e876f08b13f4631383b709553f3e13d829e9f9b1a3c3198fa88c9f1844347864e9f971844347864c9f9317b41494fc78c3219227e2c18f00453f0e30980c309391d2e35b874a9f831e5c359875106a93efe31286769f7b05a41aa4fbb8d6e1d2c1aa4fb98e961cbe3eb872e9f6f184417186509f6b1f543eb87229f6709bc1494fb180d60ffa7d7c4e90cd93eb607682ae8f731ee42f746eb8d661baa3c3c7871f571f5c3e04fa98c2219327d3c6af0e660aba7d2c5ef0f161f1c3dc477589561dd47d1c7d70efd3e8632c8305060e0a2410647278f8e1c9a7cfc01d003e153a7cec19904193e6e31580ed09593e6629087958f8a1f1c3ca4f978c4a0c941564f9588d6123a7c9cf7b1f23062c1064f8f867a0c127c6c15306c13e2e14c8f89816e037a20bc37b082d3e1e1bd841c9f0b185416c831305393e0e05980de9f0336e41ef8db68ca71a443294f7f800e000412081c71efb097438287cf0e310c2632c831106113dee32c83088e87090c12f83330e321f3c3a14f798caa1a347bbc3150cd93dd61e7863b07990496092806c9ee71d847b8c7af0dc93dbe187827d0539063e0c6818f0c1d12ee31d83cf09753db6326862f0c620f527b5c4ed08693da62fe860909791a4e34986528a4b13e42924f6782aa3d727b2c0b301c13d8e27684389ec318443294f5f8c2218b432845318caa196456744c1898217fc25d452f8a6214bc3364f5d97a613245ed4f5b897a12ec31d8f589ea30dd47a84f5987e23d5e1b983ce9eab0fd41e74f5387ee01b27a8c425082d3d3e1fa83cc9e9b0644105479d8fa61e727a5c4ed0cd93d263238f478cea3d163e08f438fae1f527a0c61d0c913cfe30f86489e7b11fc24080229e0b19242f382909df309dc18e82ee9d4f3c1477c856f1d4d3cee0c881d49e7313d479bc4710995) (ReplayFast.packedGroup 6 0x85c6588c97030a079c86e82071792306438a90db021e1efc35e805aa1cb055c298865f0c0e17ec32d865906c20b045488a2d21af0c9467a4867989e31340fc885b10ce31424edc4630bc1219e121865903f220344058531042a083c625821721ca311c5d781d9013e31240c282070e2a1c4c3df87d10e121c6c7ff832504c1216e10a8659201e05646258c4f212e054c0ae90e510e63114174cc2302222eba0fcc2e902b207e462742798c4613ec33b41f985d2085480789db04f21ce43eb87230cae195484b815302ba05640b08c451846312c8208c5d03f243945d781111176219c45382cb0a02216c81b90e085d3276c1748c5102ae30c410a900f199607e486e8c190156435a870c2710521276e174821513b605648078ccb03f2287286fc1d903ba325c10b8cde943b056410a900f199601cc0ab8c3119ea287410b821b19be07a45e4815b029e34746379037088a112421f909b1a21435668884471a45287667a82150cb2325c0f18cdf21be2fdc10c8ccb031608424edc277054e0ba413c87390fae1c8c10a86550cb23144807834d189605740a98c23188a313c84b82d906b243946268baf042e0444148885a85d3085432a865905d2276c195831d161a43dc32a831b042a181c32c90e71f0a2874107865521ea323a4edc2e904f21ce43eb8723042a19644ed90e1064243541078cc8a1ab435416782cb13ce43ec14850d5947e4354877829093b70ba418d86070bf6276a13cc6070bf609e418d82e905ea09dc4edc27121fa055c870832113b643c40ec90d5058e28fa4edc6070bf643fc86a8f850582276a87fc65f0be6181c4f38a3f05960a7287ec2150cb243de1078c4a85d307e417490f721c20c8487e8c4f21ca07640f18baf18923134028809f1ffe1a7634e8704a1fb311c62790fb147e29d40d190d4a1f70b3c16589e703462c0a87cc151188943de174831b0cbe195432d832b063a2c3487b8c4f03b2078c62483650556054461150f78c0e19546238f85143a43d60d18b9e85d30c6c32f86550cb60ba4195831d161a053c879c26b06c9439e32f865b21d6197c32d81e321d90ba60ab82e90636197c30385fb0cb6438419090e721e207640f182c721da28fa878c1570cbe181c2fd865b21e1439e0ab865f0c0e17ec32d90e721e30b0451f90eb84d60d82873c60721ce0b2c7c28a3ea1cf438487389db147e0b8453f861921d643be0d18a74a1db053c1b250eb852243a639687550f9a1922873c2cf0b6e2c0a870c6550b6e2e7a13cc2f105e609e413b81f921af435c8708159175e313c872c1e903ce313410b8c46a1c7029404950e1842a2f24870907717ed438610d8219192e079466f50d7a1ae3144870814f18dd43860ab8c31013a044486d8051042a016c35c87cf0e0a3ffc65890df17ee086c10c8c9703ae337a86fc6570cb2053400b8080a1bb195c32c90d8a1b7195c32c80291832436605a814ca1af0144039815902ba05840a98c2318ba311404e811101e21b7c37287cf0f5e1ae436980930892111421f90b518ad435616782d913b5434e13b832b05e1434621780848fab1f5c3ea8fdc8db71b6c3e886baa19f09c417887390fae1f0432350cd989616ac62b4f5d9eba2eba131c26304a6197c32a865b0cb2433485d834ca19b098c85e86070bf6432e0ae82c2a193180c2fd8655218f162c2e850c5847e090465450c3a0d632a466781cb0ad2336285ec2531fe2197c32d907d2177054c1b4507d8caa19641a681d31fdd098e80782530caa196c32c907d1fe2054c0ae815902c2174482085e308a242ec0f081d30b0242641a6834f04c61c743df86bd218630ac5d58c25187e08fc02890bd20b9430e84c8053217e319c6418c75047e112482e50bf80a6430411f905d217a34dc5ed90bf1ac543060298bbd19b2333c85fc11107c6018a85ec449088a2f3c85a8d30a177195c30185fb185232a46328cbf0b16014c11f80a31f0e41742228cb6a147112422290a2a0fb425c83e50b981462f9a83ed0bb216e054c0de900f0c0617ec32a90b90132029c05185d117ce31ec83e858aa17742dc0a9900f213242e612081bd00aa180c2fd865502c217440ac858b20820ec485c905d2162111466b50b98482015432a85d10ac63df483350b784a63fc2855c2030126408438947118f9e1c425f5d0ab17d62fc285ac6571f0e426c61a80272167044402d50b18cae33447c38ccea15f195c20d909b083e009c03d50ad8f7e1c22855c21d0432323a854c6fb214f1efc35e50a58cae111c22590a3996e3e1c65a50a18126427e366869d8d3a1c64130509d8ace15bc69c509b8cae3e1c20d8bfb085234ca84cc0a3013e2eca84bc6590caa0b7c169834ca1273f6432346c5a1261b1284ac7132127413c12e4beb842e2faa092c03d02493f6e7ed8646a123028c82e508f996e15bc698508d8fa21b12845c6571892315c2b78f8718a9422665a85651981421e051815518c942163668092a107091482e508180e601540c2906704061c1c83fc7d10e2541f601d83f500d941ee049807b20f31b343e786c2a0ef00ec0405075888e112c69846ad8eca024c35686d6a0e71b4404946a581261b34368869d0d4a1ae43af9045a08a017a838c093077a1b44837c7bf0ebd41b6355825ca0d7015402b8cb4a0d305f41095067830a071a806c6572019)) (q (ReplayFast.packedGroup 6 0x414a891d129049a20240a78051013a02545f390dd20f23034633810f01563ffc80b80f0933344a4126880900a219544cc87af0da61c2c0e281cb001a158c04985d1148711347fb4999a25220240ab81590c0e17ec0de82c7027207e40a7912b2246290c13386550cb228c4807899903fa319a521c80902ae056430385fb037a0b1c0a7815b0cba180c32a865b0ce213fc27c8c890ba2175c643858b18f614e41f58a590792290a895d1291012055c0ac86070bf606f41638657224e09ac51c5129901205640a780510cae196486d8c6f013a0444889c05b0d721f3c36f9112a24f195c32a865914d60c84513512598ee3e1c63a51238dca446a890c093066a1b4c3d78746a237014432b86590222444e07880a902992026889814f02b2055c028865f0caa196c32c8c2518620274126911b06ca443c1a8911f10120cac409511f82ae053c612815918620d440ad8c3f222a428288ecc390bae310a80fd01f0d99446e0ab815b187e44540ac8c31049a053c612809d00a2446404986cd0f9e1ae486e8c0b0052044c02d511980e601bc6159117a0f22f8a88ac657088a112461b8f871869444e0a7815900a2195c32c82ab21b631bc04e811100b61ae43e786cd0dbe30641238ccb2223084c00e814c983305640a78c6f022202740ad8d1d00a2195c86e8c19015603cc2548d0f1f0e344403a84450125443e66f82ab1859443682586f0a043005404990210d3d442e36a82010e2f1e3c38b510982ba0afa883c6591926409c663510585723e12881d10318c108460c58210a2070bac66d5101883a33923acc7bf0eb143fe36b83c10ecb1d243b250798cb2089c10746dba0f2024a065c02900a2027402e86db019543f604e814f18c943ee66382eb19bd0ade32a8659056d088e7f78356842319641118210a17b043c85e50a9a15205b287cc2eb027943de028809500f2017487ad0a70d8d43c605780f0a1df0bac10050e789ea2e4a872c0730401437e19083528e771f4c39d50d780a202740b680f120961bea85ec1131849420638b907d8f1e1b2a117c22f20353fbe3e2874e9fdb238c7f5c83d018e253263fc717002a1e3c3544c3d802e05325eccc3d18fe04445ec4fbb88da3faa359c6b30ef51e563ca85229f0b195432c835906993df630c86468f131f4c3c44a69a0961c5239ccfbb0e711f163e387c4902331440ab8c30901b1e143cc87dc8eef1f4c3bb474b821a0a4a174c271052507e632b865903f20ba4406881102ae1d2c66f8c3100a6053c63780a302b634745348ccb0426231c0108cb1083a09046888075088a4172534c0a30caa01cc11f8a691a4617442b1905d2102112465885811a1d29a62268a6894e310746884a69847e01cc848499583b233d2433c21319951d2e0ab865f0cb61d2c43390ed1439219e32f86070bf60b1c16088c703b20b3c11a89948e97197c30385fb069e265442d82c70582231c3a5485b869e196442d88670a61287632c8a68932b195432c89a313a60c844d54811901a314417481f90cbe196c4ca8c4910220d841b282cf14392656628865f0caa196c32c88c7132a29c44d189d3064226ac167836094e3197c538499598a2197c4ca8a71846a07646274a6990b62a424cac6550cb226544d14a1d8cae19540a8815502ee308c62e82ab150229a427c8a7093c3015432c8fff038a41a46254811901a278440890f893c3312462886070bf6196461182c70556216c5164811989201541748c4d101a314412181f90cae181c2fd86550cb20d440518a9110222bdc586885b1ffa0b1c280815f18b9203617481f90caa19647f88159189a20346248055048227841a68fef054e054c2b18c450396028c7be49e185d207e40ac8c4d101a3fc41a78c490482015432b815302c231148648c5d01463e1c62b8075088a3ff2406c2630cbe231c85e874b83b208d2174c1f905d205640fc82e90caa19643a5834d06b2313a3a5c26b03f20ba40a98c450c0e17ec0ae8c230e960b0c84b81e9175e0444133884e8e97058462e815d1846054c62281d703be41f44638c47175e1a846259041089a092c81b42e984ce1d2c62882e90caa274c190826b13551d2e17486070bf619540ab880d03ba0b1c3a5885b04ca26564e9832b1329216e32a885b063a0cac586485b8caa2a041908a3e8e9720340f181570c0e17ec0ee82c7192e348442d874b0ab629d23a5c2e904a609dc3a582f090b709ac13389aa8e970d4c3a58738901b055c17486070bf61954160880d04ca274c42d8994901b181c2fd82c105d219544068a3f161a216e1958cf4901b181c2fd82c105d2195467a8321063a2a02174c65904ce268a0fcc85b02b2216c40681f9189e054c6228659212e07a40ae82e910e5216e40681f90a62181c32c885b18a2313c0f18c471586068c4f08f8505962a44433c3251459216e29886070bf619640ab885b058228b413590d71521216e0ab85310c0e17ec32c81dd058e28b442d826b1521216e10a900f064a332c6588247143920360fc85310c0e17ec32c885b10ce055c872880d19be3fb45488325145a0b1c16581d913c2324c0d18ac29fdb197c32d90ec901b196432f865b101a43b45484fd99fb20a42406d0e502ae14c430385fb0caa196c32c880d064a28b416381d31fd9203612b8255042a403c0ab8659101a202c6188ccb21be) (ReplayFast.packedGroup 6 0x1be40798c9b82de303e252851d0a3526961a786590caa0efc153834d19620c7419286550cb2244a1dfc111013a03ac077805103f6312403890f10dbe1b943e787af0d721b4c1df8093134a322c555c02b00b5269604e805100b600940138bed045e0204655822921891d1e0138078877f195c30386030bf619548528c99198632fc2e88161058e32c4893885b081632dc7c3858a83f7044404e80ef100e07ec6268747188e08441df8c4a8e8f044404e80ef00a219540bf901520a6093c3c78c610e1a26920fdc80703f6044404e805121e21b7c3e786b90e8e2fd4013805a900f044404e824120291d1e028811121e21b943d7870b0dbe1f3c35c809d0caa1d1c80a805b049e001c0158807134b072440bc5630ba1201e66d8211194d1d1e088809d077f091c80a432d8ba233ca0fdc051022207ec87886df0f9e1ae437287af0e16044404e80510caa405402d8241048e093c003802b220e072483c85630ba2336a0fdc111013a03bc80a8241048e313483c8c4a81df195c32c815b100e03bc6078cbe81df1d1c0a7815b02b2055c32f86570caa196c46381fb065a03bc222844d087e11247fb90b10ba2160469c8c751a1e34cc69885d70836426c806842506ca08e467184611a4a0d4410c83e913490cb632e86570bf6196c302807300de01d46338bf119a242c47c3900d0952130c29c8cd30a3e205a077c1fb118e03bc3a3814f02b605640ab8051077e332c633809d02220cb404986d119361efc0029058865b231c633865d0bf6195432d86590c0a09441218cdb198e17442eb85810a72334c2618ccf0a3e12a45b7832d1555326e3a3814f118e319c088809d19350efe3a3814f02ae0efc85e811118310efe1df80ef0e8e05640289037000a436c0788249209940de1df80ef0e8e014432b865922250efe0a78059013a426404a83bf18d1407e124823f19bd326e028901e9833437460643bf827207e40a7809d014231ec5f3900d183231da0fdc8c701de1d1c0a7815b02b2014468e8c8319ae0274039824903f6024c36887bf0dc6446a0fdc15b0cae19648888c9b1a8503be3a38807029e056c0ac80510cae0a9c0fd8cbf1a3a320c463809d0222335c680807304920764652802b030240dc02d86b90f9e1d6c34d91111a863e1c20e8d3700420dac1ba81d5002a34b42b180ef07ba0efa888c6550886111c69b8d6521fb16042e850b38b56350a0fdc8070cae19640fd8c0f981e444465450a384863ff2607c807181e32643a3814f18ca04440ac8cb121fa014403982491ff5303e01490dd181d40d6028802d07d2017264cc657214507ee32b86550cb207ec222844d08923fdc2e88581193634c20fdc747029e05640288c990eb61f3c35c81fb005640d48598c6ea06b07ec0158c990eb61f3c35c88c70e8e053c028903518ce42ce04e90b2a17f094466d503599321d7c3df86d1029e014402c8073049244cc049809d213207746344c198b56175c64441fb99321d7c3df86d1029e056402881fb03b2446464b8c6300e6092489841fb99321d7c3df86d1118e053c0ac8cc903f601cc8998c9683f705643a388c7199232643b087af0dca1d7c3df86d10eb61f3c35c82a7027207e40a7815b02ae016432d818903aa075c81a8cf900ea16ac89485810bc611448998c6f1832337c04e81fb217d44ce028824918d644c604e8092a25f231c32d85dd0b02333c6718c751a1e092404f90d986a2098281ac6570cb2326e20e801f02993266153874700a2195c86c9035193206240ec81d519f2158c7c3841d1a0a33dc1b583e30779326602880590cae327c7c3841d19360dac1ba84a919320eea88cc8c71992076464750358e8e01440ac82a721b240d44638657225e3344858841d095233641b59118a06b195c6888f87083a343c010836b095240d40ea512f80e643643a3814f00a2195c124903718ee3e1c20e8c8718ea0dac254911987c60eea86cc8c70e8e04e40fc814f02b201d486c85ab1996319c1288cc903b240dc64750d9854e1d1c02890d92232158c83291290b02326c0ec8cf6a253329c0ec8d06a23319540ea85d10312329a86cc075118e1d1c0a781590caa44642e88075118e01442b190650b02343c63a90d9199d44666918c8919b6436612490368e8f201c09c81f9029e056c0ac815700a230a46128c31187e231c04e9115185601cc12480930d9a1b443e787bf0d721d7c3a382a721b230dc2d589991885436602886571f0e107461a802106d60dd40ea8c330ac641161ee83bc8e8f055c0ad8c3f222a056461888071852231c6158249029e309404e805100e6024c36987af0e8e1b443df875f0d9a1f3c35c8999188619c419a8351185e0774616499980a219542e885810ac630d462083e32089202628f845c900f053c0ad815902ae01444048999184a30c461f809d049a4454403911901261b443df870920d319647ff81c520d230aa403c15702b22664618824d029e309404e88090c0e17ec0de82c700a2197c32d8365185a0d44403911e9333053c02c899921b2027484c8c68a1b320240a781570cae1964894824d202a42f408890d9181944b632c8fff038a448e8348c66a02b0144829878f0e1a0714007800720292666404814f02b6014432c9129049a448c4cc8c830222414c3c7870d1ffe0714895d06919ad414e02886bf0dce))) (q (q (ReplayFast.packedGroup 6 0x2b404e8c0b184a30bc09380e083f7000c0af8c29066603bc611807102c230c41268155184a027430385fb058e014432b86030caa07ec1a8885b0e3e30b41988c430ba2158c2eb81c70b1630e43868f870f1e30dc36a843b01250cc619980ef184601c4126809d00a20cc4386878f0daa1afc049840b0882112c85a8c36866309340e38567188107ee001815f18520ccc0778c2300e20584618824d02aa309404e86070bf60b1c02886570caa07ec0e38563077e17446168c430ade30d47c38c37088e024c36686cf0f9e1f443618713066230ac17585ab040d0efe19980ef184601c4612809d1862014432f865b04a60d9450e9113188616fc89143338cb205f40c28213185507ee028800302be058461880ef184630a40aa8c25013a07ec12687050f9e1c641998261221d0cce0af800302aa309404e80ef184601c4614816118620934028870d0f1e1b5404987090f7e1d1438a86cb0cae180c2fd8655066230ac0c282eb0666081c2e18c430ba2175c2c58c391f0e10ec61b433181de057c611807102aa309404e8659041e41e410a874717c507ee038824d0cae1964834870d0e0a1c243c787cf0f7e1b5438c874501260cc41758c2b0426083c0108215083a096461b8c2d088e10ec88e40038c0e17ec07581fb077e28e4851831b05560b1c001870b18be025455582ab063603ac077816313c202bc155824d00a2196445482eb066a07140be817f0426441c647822f17e10cd632b870d0e121e3c3df86e70e8a03dc19a84fb09fe1bf40bb8a6298bf0aac00180af00e2093418d80eb01de0144555816313c2449c0bf81c50e1a1c243c787bf0daa1b9c3a2809301ee140c19a4bd98cae111c225912493c30c6c077865902c63404677835d17b2287a385c1fb077e28e485182ab01d6181c2fd831b058e000c1268051013e1a743858aab13c23592555c2ab1556000a4f0c071049a195c32a865913c2335c1758a271462401c51649e18cae1964109820f0042085420e8ffd088e350a385c051049a0aac04f869d000601c4077870b11522784338844d2241278632c900122060854107469d8caa17442b1869d0395000e12680ef152a278438687050e121e3c3e787bf0daa1afc38c8745066a19c46308003189a027c130400381de01442eb8c5918be028421f83eb0126000c02f512791520bac883912706ba23aa893ccc904223252454c6570cb222a451350a3a1463462891c24f00a2027c8505113848219542e885630d3a071a851c1fb14720efc0778153188a428c8898241048e31a46338269201d444e02886550cb231ac1ac8c69013e444c64485d10ac6098438e87bf0e12071c8339122a237084c63351138b763fc251cc1fb01de28e48898c5102a6311288cc15502c231ba889ca39069e428c68c50db879e0f5c02f47b78fa61edc2f750d78482091c66f8ccb214b099c10750a3877e07ec32a865902a60d34153870b0482091c6348c6720fb099c807470b80a203ac02c870aa03734740a98c8294730efc0fd80eb01de181c2fd831b058e28e454a8aab1aad401e32b900703961c343c786d50126102c2e18d431aca3e1c86450078caa158c2de85d11ac92f66038824d00a219641758cd70426083c83c817d042a300c0e28095004e01e483e870c95570aac12680eb00a201640aa870b97b243c437287af0e1644b254acc5d02aa311251cc2ab224e1954454832111f522a627980eb0bf6195432c8605146213fc25e8a24877f07ec07580ef0cae181c2fd86550cb218146248c6502a605541638cb1197e0efc38f84c9196e3e1c20e8cb509860084254821319520bac512832515611c7e32b86550cb2449c18e832515750efe0fd8c6502aa32fc64c80eb02a632c430385fb058e03bc624807100a2195c32c83bf1952084c1078021042a107465b84c90dfa09a4655809f21451bf632b86550cb228e457c832b15150efe0fd8c6502aa32fc0758153196203bc62486570bf6195432c860505d60efc54a8a8b099213fc65b900715110efe0fd8c6502a632c41248155197e32641df8cab06ba32b21dfc0ef189201c4028809f1ffa085410c821717da406c64541fba14a0efc0fd8cbc8dbf1ae435e87cf0f7e1b7c37d80f3115205c20fdc1610222027402881fb1556435c37d86fd0f7e1ebc35e86e30e121c7c02d811100a2001407984a502220274028806307ae436c8838cef048e419c254856307a6338a86dc09d0482098286bc09d022205b2555c111013a42a455548a98cae195427a84fb212e22a20fdc1fb054e3e167c28cfe9557014455550a5877e044407790a521b6435c62850dba14a436c088809d049a405286dd0a501de0efc0888c4921af02bc86b50bd85d60cc2852c16501d603bc0b190a5217a32c2862d0a70e3942f685e8bed01de31241df8111013a014432c816d134a1bf419482eb0f5e32a438f820f20f2085412c8caaa17b03bc6248071077e044404e80510cb205b44d286fd05d61ebc65486c9041e08543a349a5815e01c4378813c877f195432c834f077e0a9c1a689a5214b0aac68c505981de3144057816501d6058c088809d00a2197432b86550cb6017435c87cf0dbe03cc252853d0a35414e37d816e90cf19640be818510cd41362178082a06f0dcc1e64ca78222027437cc05100c51bc632b86550de21bbc3df87d10dc6) (ReplayFast.packedGroup 6 0x574463805100b230ac82b81110dbe4302130c0030caa05740b288c70cbe196c32c8369069a0a9c130823f199109860778003118e410402880930d9a1b443e787bf0d721d7c3718999022243c462741fb918e336411f80930d9a1f3c38c90d904c234841a782b71a09000e077805103f60cc40ae815108ae000c6248c65196232fc64c8071013a024c36687cf0e320e5486c8caa872b0cc40a8800318ca02740778c4900e2115c02881fb197e326404986cd0f9e1dbc1ca85d7198232e4409c51f07d61172001c4570caa0e542e88563066205440fd80ef00a21964001881318ba320c038809d191e32cc6778351222605f40c28c5e996719542e886570c0617ec2eb858b1a9a3e1c21d8d42991f024c36887bf0e12196436590672255317e1098cd69027115c32a83950ba2158c198815101de014432b86591026311404e8c0b1846084c010817d083a1b2c03a8c569847410462581850d95302e32b844508924152409c4570caa0e542e8856306620544028865700e2204c4338aab0d96111422491249557027c0508c690bae31ea433c65902fa061488d481380e2000c22b8655072a17442b180510cae180c2fd8659013a162c1d88f87102605f40078185042642c422284c901261b3c3e886ef027d204e36581c7087e11143828d3d0f9e175c38c90d919c920460498351213d000e22b8655072a17442b1833102a205740fd800300a2204463788671a3a01c404e86cb0e17195c22284491a223e1c68744578662057432c8457049a435a22bc33102ba19646588249048632a48528caa872b0cc40ae8395049f115c12782511961115e661824d1a450e56385833102a205740fd80ef00a2197c32b865b0cb20e546618c611a4635947fb807101261b443df870908ae336c109802102fa10746a384c9038a0a9c38f90f30df9115e0778c6100e201447fb80930d9e1f44377865705d604f40a08011000a13246a38f870836107469d841f06ea41ec6978c0707ba40348118d52872b1c2c198815d03f603bc32b8395197e347462e845719ae0bac40984470896278682d8d429027115c66b818501de317403880510cae024c36786d10fa21efc389875f040e16ac6a18f87083a34dc1b583750ade1d1e8228d2c88af03bc62e807100a2195c32c8213004205f40c5841d194a350c01584470d96024c2b1856f0d9a34dc3e789e0872b1c2c198815102ba014432f86570caa196c226874706ca0e54409807101261b443df875f08ae2aac6328cb1196e32ac3388c0a95572aac32d865f02ba05441b286570caa19640be817f10ce084c883867118ce3344605c35109922be2555c44d00a201c404986d10f7e1c2436687cf0e32196c32f815d02a20d940e282a7184619c46058aab18ee132438f4c238cb2332c66f820f042a0972605c67115560d4451c871e955701c422686570caa2be48918a3989923392409c65b0cbe0cc40ae815106ca11340778655189231446228c4d0ce20d444099122872b0cc40ae81510e8e11340778073072a31246288c45189a0d448914747889a1c2c07780510cae1d1c0fc8c491472410462590cd012616ac7c3841d0da2422c62a836b06ea1efc629875f208928e607780510cb2084c83c802102fa2f94037802701261b2c36685630ade1f3c62a89e18d72436a3a3c44d0e16014403880930da21efc3af839508ae1b343e786c30662057432c8a390ce227842648cd1041e41e410a874717f928e603886591996083c83c82150e8e2fda50ec58707a5278632b865512cd22a632b86551996334433884c9170d115e02886570cb2100c20e802106d60dd41098ccd195222a48584395889a1c2c028807101261b443df87090d9e1f443b487130d9a1f3c361833102ba195c30185fb072a3e1c20d841d0b1e107c22b837508a2403450e89e1215d28760388cb317da00b403d49e180a215bc83348a98ade411222bc657066205740a8844d00a201c404986cf0fa21c4c3b48395083a0dac7c386d10f7e1d7c22b8c6518f631d41f0906288af07ec19881510cb6197429c865702ba1134028807101261b3c3e887130ed20e5420d841f1f0e1b343e7876f0d86195432c84570ce20bac5658ac10a3e42bc2b78cb888af3454687851f07c2115a1cac071089a22a465888671a2213242d583949153195432c867105d6168c56743338cae19641998c6e8ebb16ac55c470b866205440ae81fb01de195c32c809d013e02540508c4518de320c6448c6917ce31ec83c900d18ce0cce63b82eb0b56132455c433183f6000c07780510cb2308c6148c3f00e20ccc88a83311856084c010870b1886093c3ae86cb013e025488b8c2c8ebb17ec30285630ade30d425e83d48e17000c0778c2303f630fc32c8331185630a41079115066601c402886550ba2158c1df86cb0482099c61646cba00a071a198c00303f630fc88a8c29066603bc611807100a219541238331188617442b181c70e1a1e3c36a8093077f027c0508c2d0bae30e2198c0031852091c0fd8c3f222a0ccc0778c2300e2014432b8655066230dc26485ab171219c46188153184a027404986cf0fa21c4c3b48395840616e42084331866603bc611807100a2195c7c3841b083a30d420f801f00360dac1ba856f186600b41ee83bd0eb61d743af87cf0fa21efc3ab869f0da20e5400a8093091a)) (q (ReplayFast.packedGroup 6 0x12a41b58371083a30dc0a88c768653410432b86550cb21d7c3b087bf0f5e1b4437280930492319c6258cd302a21164615841f015e12a420d80f719a20cbc19484c91575115e0288003118e03bc82086550ba2158c19683e30eb6018c2eb876502aa335c22b8d4c8ecb1a940288003118e03bc82086550ba2158c19683e30eb6018c2eb8c6718f6115e124845d0126147436b876508ad1a960288003118e03bc82086550ba2158c19683e30eb6195c3b886a508ba147422b875f0ec21efc3d786d10dca024c1248c4b19ae057c28d8c2b094a0444404c0af01e5115e02886570caa0f041de84a506e2146c22b46a587c60cb403186550bae17442b180ef0006231c82086a48ee3014400188c701de410432a85d10ac60cb41f1875b00c6175c40486a599a60924352475b8cae1dc43b987bf0e921d7c36b83bd01260dac1b88249083a3342196c063000603bc1968c512022313a196c0630caa175c2e885630eb634846a7815302ba05841f08c8718820cb46b1475b80c619542eb85d10ac601441f188c1131e26546378d1502a230c405784a907821d6c3b087cf0f5e1dbc372845d01e614740858cf506ba05ea4cac063000640440a98c6a931f446480d48c187c6018c32a85d70ba2158c0288657118213cc0b081fb1a2a0444057898f077a1d6c3b087cf0f5e1dbc372845d181e03ca4c7c00920b123060318003118234748088d0091830f8c03186550bae17442b18051131e0574460832d815e0cb24c7c6571a2a147c22e87710f7e1d7c1de836b06e229c2460c16500c6000c07781630e8f4044617432d80a204443a34063800603bc028865500c631341968cdf02a605740b08ff118d230b467785d10d7a0444057856319e2338c1f184490e8f12a40798f7307810cb600188c700c6331c0778c4d0cae196c32c82eb065a418467986bd0bc633c467183e30886339420d846111fd0cb600188c700c6331c12480ef189a0bac82080510cae024c36787d10dde1c4c3b4832d19c63e1c67286ad0d7a33cc2d58205840a16e420746bd8caa43f2356c24905d600440098143081a081a196c0ef0006231c8208063198e092402880930da21efc3af865719e20f8c19683bd06d60dc4880432d8caa158c2b2832c878712a43388ab080c703bc00188c72082014432b86550cb6018c7f885d10ac616042f184510d5a090c3a3815102aa1af404986d10f7e1d7c460898f1ac6310483284a91a8a0f0c1b5841c931f0f8c35248c181de000c46390410486014404986cf0fa21bbc62a8d37199e30d417580af028641742648219213634c235ec65b0bc6114400188c701de197c32b86590d7a315469b8ccf1a7211141758d310836426c8068f5108c2086411c8d2507d2267235ec65b0bc6000c46380ef0cbe195c32c844908862a5466b8d631a860bac1f1841b201a118460182390d791d1e35682430cb619547f880030bc617442c0856300c603bc46390410cbe195c32c8c4518ce321c63a82eb07c61a942218c7708364034230823917ce1af610c899c8d4b014435246ad9fe2000c32a85d10b02158c03180ef118e410402891190d5a319c6378c8718ea320c11f815d07c611246128093095243fa356c06322323fc400186550ba216042b180ef118e4104028815102a630c41988d211a1e34741f184a908921ab41e04395888e0e5222bc0510cae350c7c3841d1a6e0dac1ba8746872b195c5ec844d089605544f042619f0e350a031c65b00c6177212fd0751a76110c6a341fb9a3a057c618406384c203bc00188c72082014432a865b0ba216042f1825f042a0e5411f82170432115c0fd81611ac6300c031900d0d72350c3e791112109115e001845702be32940ec8d0083f7097c1ca8219042a196c00185e30caa17442c080ef118e410402886bd00c634e40fd8c05088640346a246bd84be0e5410c823f0cb6000c2f186550ba2059407788c72082014435c86bd0f9e1efc366871d012644bc86c844317ee1b7e8068d1088af044461381d9185d018e0288063206a016c1f18d25004a43445fd4395800619542e8858104c2231c02c8cd702c2057c1988ccb1856436486290c084bf196c00185e30caa17442c0826101de231c82080510cbe115c11c900d04be335c6678cd102c2110c198905c84bf196c00185e30cbe231c22b8239201a19542e8858104c203bc8208051047e1b7c0b0839504be0d4462a8c5708863ff236fc0030caa17442c080ef118e41040288d371a86110c82e425f847e196c00185e30cbe231c22b8239201a19542e8858104c20594077904100a2195c32c8365072a0d441758ffd04be2a2c548871d0e36102c3df87d11a8a34c435e871307c60804003805e88af000c32a85d104c20594463865f0cb61964131836506620e541a8899b135a0cac0e9898e872b000c32a85d10b02014468e8d211a1e057c1f18c3104ba044439080630f1e1afa15bc35105d6266a130c003118e197c32b86550cb6098421f844d088a11247fb90b10ba216042f18d311a72106c8068f512136118411c8d2504320fa446042618cb617740778003118e410402882610662024c15b86cd0f9e1c6486c89948663407c1218cca856f024c82e86cd0f9e1c6486c8ccb042e325a130c0030caa17442c080ef118e41040288261056e0d3c198823f21410cc600182b7069e) (ReplayFast.packedGroup 6 0x104c67c436b80a20dac00483cd07ae017222bc32919ed0ef600188c719910e5636787d10ed21bbc8208657028204fc0088cd505d6343c6918f87082634420b6c00300c60ca413080ef118e410402884570e8e1dcc0ae874903f61b5c049413b8652018c0778003118e410402886570276054c0aa83bd03f60cbc13080930d9e1f4437787130ed205b41ca8f8708b20bac3728d430ce2168c29846e585d608162d586ad04091a9661f84c9186d11666b284c90dc90e560ee8cf682db03bc00188c720820ca409d815303f60144031815504c2024c36687cf0ede195c35e85d71a7234dc69983eb099211644cc8d3082770ca4001865702da05840af81fb02761a943788f870d7a4354175898f065a0e524c7cc43088e30da196c05106591bc60af8161065203bc00188c72082014463a8c35131e02bc08886f08d4b231c66786bd0ec107ee0fd82490496343c35e8d2283f7231c6658ccf0d7a1a9209dc16d02be058419480ef0006231c82080510cae024c36787d10dde1c4c4c78f870d7a1d9409d813d001e02bc1039043188504ee0b687650da21efc37186cd0f9e1bdc0b084f30cae195409d82eb03f631ba3b2c6d10f7e1b8c36687cf0dee058400188c719961d94633498f986a333c68780af21f10e561ca8c8890271efc3514761a162111c66d45cd8d4a1d820b6c32900c603bc00188c72082014432a8659065e09842e681630e8e1a8412580930d9a1b443e787bf0dee1b8c4098c3f02da320a409c003118e0ca419780ef0b9a058c3a386a10496018c13090410cae13244c78f8718ee204c61b498f865203bc00188c7208231d461a8813822240723a3c063000603bc0b1901106521af467b45cd8006018c1948261118e0cbc077904100a2195c0ae83bd05d6092404986cd0d9e1f3c3e8876f0dde1c4c22b813d000a003c10385cd1a6e35947c390b28b9b03bc00188c72082014404986d50f1e1ec436687cf0d720ca403186550cb2132437286711336017c2e68593158d098632b8747148634dc88882608e8f1af42eb8d37087e34ca372c6571fe9115e194806300061af42eb8d3718ea34e44098d32877b195c6878d1d1f0e1324688432fa162132466b432981de000c463904100a20ca419783bd18c2312c4ce824b01250ef622b83290006231c32b8659131e1d1c1de8ab90dca05846658d2314e227862d58d108dcb195c4c787470cb20ef455c865515762a5419483b101de180c2fd81630d4216f42c28ab6877b263c3a38a9508ae01441de816122320cb461843bd931e2a54197832901de000c463904100a2058c35083bd0126092c37280af18550ef61de898f952a115c19483b10006231c32b85fb0c0a05940a98155131e332c6918a711862130c2548d110b5613245b14747952a115c197832901de000c463904100a22a6c3a3809317b20ec432b85fb0caa1814261816313c21a823a3ca9508ae018c0778003118e410436787d10dde04fc057874718612a6e54a8457065e0ca40778003118e4104028813b1536024c3728bd982c21d86665824b1a451b9600188c701de014432b81630d42092c6338c2b19ae12a4264850719a21b9420e87af06d60dd43b083bb07ba333254dc4570cae195436686d10f9e1efc37b86e3077a13cc0b0911903f707ec0888c9b0a0d0ef636887bf0dc61b343e786f7152a018c00180ef00a2195432c8163202231ac1de816d822205b481990f0877b2a5432b8c3f099230dc20e83bd06ea30ca54ac457065e0ca40778003118e410402880eb02ba07ec6658d230496024c36787d10ed229c482f8d1094e303bc00188c720820cbc02884570652348c665824b0126195c20e83bd06ea342a4f0c24b1856335c2548b630b8a2d9a043c65d0cae0204043801b008e107421944578652115c4d6c65b0bb5269604986cd0f9e1ae402f499d865203bc32b88c1083a0ef41ba8c529333107c20d450780a20444079445781de000c4639041065e014419486a501261b4c3d7878d0da21efc37186cd0f9e1bdc22b88c11332141c66d49998652115c46082eb0006018c4cc83e313370774682499981de000c4639041065e014419486a501261b3c3e886ef0d9a1f3c35c805f000a04f24cac60509e617ec1d884c30cae195432c8abb156213242548c369183000c46380ef0ee307e48668c60882716ac209450799a2141c3b8476581de000c4638c4b00a21d923b8c003118e319c0778c4b00a21d6c66b876582be30ac08890f1134a0c740b6475b8cae195433884c912cd141e0a881551856335c25486710992141a352c249217d115e197832901de000c463904100a2195c20d8425201a107c22b8cdb199a09441de809288af0cbc0778003118e4104028824901260ef45fc802720f50ef636687cf0d72014401683dd00bd0cbe1948003118e03bc028844b0892318466d86a11aca348c0aa815f05d63224621832d82222692194c3b100c6000c46380ef00b2197432b86590bae0ca42248443087a35346698c591a9e34f40b083e30836107468a837505d60fec6938439153615741178ca08653018c32a85d70ba2158c00180ef118e41040288657065a0ca466c8d4f04920f84049875b0da211643df841f0ebe106c1de83711a890ca619680630caa175c2e8856301de000c463904100a2195c1f1875b0d4a115c19483c1077a)))) (q (q (q (ReplayFast.packedGroup 6 0xccc3528b86866717ec301858f0cae0ccc6618cb5197e3304264856514cd0cce30285fb0986195c53d8a6714ae42741998d3a94f713246b2909d14f51d862fd86030b1e000c32b865517722f845e78f5d0ec22f6a5c3c2650df9204e40986c68db71b6c03e475d8f1e1b9c07b47478d4a1d1c37e875d06ba341a352c4c90d4a0aac65f47698ed22f225b3c8e9064a23f21b7c659055630d46218a4306dd1a86001865917722eac3508be096c7195c32a8cd7065e2ade3388a6a9473336c30185fb199e163c51c8a7b8b4229ea3b4c1e919e90e5630385fb058e000c32b865917722eac5e48f5d0ed10dae17586550cb20dac2d58acf0ce20e521b5c5fb0c06163c69d8d650992195c32c82eb0eba0dac55b4aab83d20afa554c0a50d952a8669e80a518ed2a6e0018bb3014a2f52454ccdb0c0617ec667858f147222a24cdc99b0492091c658499b9336332a54cc0030dfa3d740f48cf9152b132468041438402003c0c28143196e132465f46dd8f5e1b72521ca43188529c623285e28663407c1988cc693c317ec30183b10b1e335c51c89e0948716ac6154a3999b615bc65449e18caa336c6548c2b0ce20aac53e499d8c0e17ec0ea81dd0581266e1268ca89333024c7e986cc86d70dac661499586a22a2a4c7c219133d1bf638f86fc91830d4437e477385a60afa3b4c2eb0556289a3b2c20f19951d86338856f170d1d7632b86550cb20bac3388aba8e8f195c32c8d3719ae35947c382eb0eba350a378c6570caa196455d8ab309f62aa2372c2471ffd1b7e134820e8daf32a483c8bec8d5b024c82480f28013024c36686d10f9e1efc35c875f00120eea350c2ab0b8716ac51642058dde1c4c3b4820488af0c6c32f865b0cb2338c0aa8c7506ca104e1a88a908823118c2f140098012017a102c2eb049201c41024405855640521e1c3c30026333a1e1c3b10886004c66843bf8486093465543bd8aca2b221caccbf1aca180c2fd86591a6e163c1b7c56f15910dae2b48d66865b1a8469142bb804e01f215bc65b0bc509865fe82390283086415b40ef8576162a046c65904260084031c6570839004e30185fb0caa231c863400381de004c04f80950142000c6268be518b240342eb88c08007004c0508095013e000c32b865900c6054c0aa808d21360504130832d06d634746a18d6505d61d721b5c32d0282004c04a80a1011a426c03181530cae195432c836b15722aec1b7867113c10dbe0018013013e028404682611abd0dae196806302a60bac68c432d80060ca64638cd484c31af467185d71a65050600980950142023484d8d4100c6055409dc4c91aad0236031815502a6054400980a1012a000c46386570bf6195432c86050762130c0a0808d04c20ca41758ab915522aec19985ab0ce204ec1968c3e866735942548c42865318142fd83b10986195c68e8c311a4634545fb84a9201a27845b142618c0a17ec1d884c30cae19546658c2b19ae336c254867116cd02360a0860500c605542fd81510762130c0a980130142025404f8003118e05b4130832905d60cb409d84c9011a33ba196c32d0666300c8068d4c8667195432c83c2865b301c8068d528277351c6a186711329023600188c700260254050806302aa05b40a9832905d6054413080af02820234077904106e213246b285ab0276075c65243299a3a34545fb84c90dbd09863528be3201a30e20b6ccd717e2334c264900d19a10506302806302aa17ec0a883b10986054c00980a1013e000c46386570cb20efc0a0816d0652175c87d826119dd0ca632b86591a2a3534175826189522aa20b6c003118e004c04f80a10282018c0aa8153012a07ec68a82eb02d907ee2eb8bf519de403451c416d80c6054400983bf0c0a05542fd83b10986028404a80590cae19646a68bff1a9e132425483e31a7a2a6420d842b07f5050666385d719a5018e009809f013a000c6348063202231aa031c013013a02545f380a118f6403463b8003118e319c0318c890b56195c32c8c6f02820bac1b78ab918e610142178aa08283004c04e809517ce028463d900d18ee000c4638c6700c632242d5809f18d20234077904118de0ccc1758c8302be3094057813b03ae318a09dc0510056060463f820680c7004c04e8aaa8027000c07786570652004c62a8f870d7a2302009c32900c603bc00188c72082014409d814102a2054c0aa81fb04c2024c36787d10dde1c4c3b4832d0d7a195c1968f8706d605b41ca80af02860bac68885ab0826104400985b9040505b6621816d1a450dae32b8655199642c466b8cdb0ce216845c4432d986a333c687816d815e0bac0a1414182760ca40778003118e410402886570caa19640b6816102be07ec1b586f11f0e0ef40a086ef0fa21b3c049898f21aa0bac55d8ab9065a170c6444141827e050405782eb18610ef6001832902c207ec07788c7208201443b0876501250e566188c370d5a104a1b5c00302da1af4378416d8006231c1b5816d065207ec350824b00c64044664436b82da000c031832904c204ec07788c72082014404983952022057435080ef0006231c820805101261b3c3e887690276195c1de84571f0e0dac00880af082630da1b5c457077a31ac32b8f8701de000c463904100a2024c36887bf0dc61b3c3e887690d9a1f3c35c813b185e141c08884a506d6) (ReplayFast.packedGroup 6 0x5440aa82c7186e0dac6a1414199a2061409dc05519ca31dc1a880a32225026e32a85d1010e181c30185fb0cb6026c0a88155058e05040a183950076178c2c583f500da05cc09d86fc828705540a88563077e32a466b8c2b00aa132405782ab0e3e0cd40e54141810e05041998cea8283197c11c86070bf60b1c0018657177a331c6548cd718561324155832f1322079c5f5409b8caa17442b18087077e01c432f86070c0617ec32d865906ca026c0af82c70dfa05040a182eb040200ec2f1858b07ea01b4085820704be31948438c2906a243640298a910e42102c801425f85d601c402a818520ce1c243df871504bd081e1df8cab185a443c02a9067202e43c2100c0030cb22ee45e08bb317560d441558a1e8287057c0a141418cb6197c04383650c0e17ec32a85d10136057c16386fd0ac60efc03886590472050c1758421040231940a08bec84030154833818500aa1c34384878f0f7e1b5438a82070402102c10c90b90125108630385fb058e1964655910f11d1050e1df8cc71952319c615805506a2028c155869c8247197c11c8003177a16845e0409b8cb6197c04383650842116404d82eb0bc6050c3508cbf0992048a04dc65b0cbe021c1b28ca90286026a130ccd119ca197c32c826086670bac04383bf00e2197c32b865904721a9419982190132267c3fe89a30992102c65f8093030a442a352c0030cae19647ae898f174d16860018659176605045d3416d8da6024a0a1c0550cb6197c0438365077e01c432c842108b205b417586a102461324641835101462a4420580930d9e1f4437787130286085c65281e71a01048e01d865b0cbe0d9432b86070bf6196419786fd15160b1c1a881231ea6079c6398c630b42321a350c03b0cae181c2fd865919de132419786fd058e048c7a981e719c2324c67885a18aba2ad20b6c03b00ee196c32f836508a20efc03886070bf6331c6338cd702da028c4608445065e024c15382c70da2048c3df806d0e120fd486144598cbe196411c845905d6168435084c91906050460146a18cae1964545899f06a208645f345a18cae196467784c9120d116632b8cc718ce335c1a884c91239108600186570cb22ef45e08bb31eba0bac4ca43338cbe08e432b865917ea300c264899f17d6079c197c65f0c0e17ec32d82bf06c21bf212fc201049f085483b409b8cb6197429c8657198e319c66b8cd306a2132428f8af2810f19641278c51010e42943b840879892093402a8c5700ea195432c85d70ba231642b1843b010e41e41098be502fa097a043cc570bae316421d86550ba2158c624832f0136021c5f2432f849a0154611424f849e0cca043c5d7010d097e04d86ca849f093c0018bd303d233e2127c32f049e097c30386030bf6196421082c708b205542d0821120f2084c01086a10dbe01c4001865717722eac5f08bb3176e2e9c02a82ab088e00c404b88f920f6101c47946a1865e26b22d0c45902aa108419786070bf60b1c350865f0cb619642d082eb0d4a16ac42d86d715211a9632c8cc318860aac47445a199b632a461582ab0b4223e222cc6070bf61084163832f04be0ec4301865902c611641098021135a1a9436fc5871ea91a9600186570caa2ee45d58be11eba2f6c1558ab688b3116417587470dbd116666d8ca918560aac5b14421865e097c1d8865902be10842e183f50d4a006410984588d4b180c2fd806d01fe287222cc6570cb21a9417589070cb211642d5890e8dbf195c32c8a2d144e16ac22c46a599b61d6c66b45c380062f843ad8bda8843057c0a8832f0cbe196c21085c303d20d8c54c45c38c0e17ec55544218cb6197429c80030cae19545f08f5d17b62f545d986710a3e2e0a197c32f1a810dae15580af049a015432b86550cb20bac0c28a271462073427f875d0e190cbe32c90a50c0e17ec19782c70bae0dac043c267010d0dae32e8659086a0dac175836f08420aac65c85c317d9108632c8c390b862f8a1b5ccd319522fc46158421055623ba197c659214a057c2eb815104be0ec4038899b06d60cbc17583bd0dbe32fc0c286a48dbf054432f865b09921bf436bc1e906c51a9602a815f02a219542e885630bae32cc6418aa91a990cbe32d865d0a72195c32a865919a6319c1978cd70a3e298c5c1832b1565170e2108900877b196c32e85390006195c32c8f5d17b62f545d9851f15650dbe32b8659145a289c2038a2286d7057c2eb865b0cba054429c86070bf6041c15f81e900063d745ed8bbd05d61bc212fc25f0667000c3b4425f8bf64324301858f0c0e195432c825f196e351c84786df2192351c84785fb0c06163c32a815f1a8619c44bf425fa192093c2fd86030b1e097c83580710c0e19643b082c7066605541b5836f03ee084483c820f042608540be83bd0b8632d46148c650dae322c1b880af0062025c00a881300f1170e1558c35184a2f8c2b780970d950ef647b9089213a23da1b7c5fb0c06163c32c85c306de32d46548cc105d616ac1de436b8bf6180c2c78cc3188634ec1558d670ad223da199c6070bf61d8416390c90cb20dac3528333041d1d862fd90c90cbe181c32d815102be1d840f482bf06c62a5437e46df858e30dc1558a2b14fa0bac1908cd10dbe28f21b7c2ab06de0bac61545c38cb228e417585c28d43000c5de82eb0d411a964548cd68667)) (q (ReplayFast.packedGroup 6 0x443c0bf9019049109860ab8c25185a309c05183511ffa085410b900f185505c6001865f0cb62f245e0814f04860d940b8424f918e015c4078c350d7a290a0b8c07502ae000c5e0909917562ecc029835121ba2ea4055810d02b62f6c22280930d9a1b443e787bf0dee1b8c0b880f101e60a9c27a86fc849302ac08680f081eb000c07a81dd03be2f12103c01f0759080601a801481eb021c0a780f483f7196410941cd83f630ba098c003178903d6001876920fa17cc32d808702ae181c2fd82c701ea07a4103865f03ca0a741b18201049204c40e642498bf6180c2c3824f027207e40ab8605016a056c130806b097a0f4c12490511a0d098632e85f30c0a097c24d80e4839b093c09c81f902ae17ec302806d07ea12fc67c86570caa073422f851b049216ac683424f8cae196461e424993c2333a0e6c6fd1486101c0e682ab195216ac6614207810e055c30385fb058e03d42eb81e903ca099c80782018cbe196c1b1808702ae181c2fd82c7133633e4301860703361bf40ab8143027207e432e8075081610342038cc9185e07ec0e684350866437401d8cad030a3ffc386878f0daa1aa4100810b00da0e6401180a9002a081c606803518c5081e8718cfa84031b54373809301e202ac60680a5183507ee1558cac839b080451a414380a6015461440f5827207e40ab80030cae19545dc8bd317662eac02a824d00ea0aac04d8be1088e16ac5de900f042241e410a8bb7174e025c01886db080e056c535867117b5026e03a8055000619642eb8bd5153610ec04986d10f7e1c2404d81cd02fa06141098bbc8137195440b40878006021c04d8baf03c2313a04dc087000603d404d8087118e197c0fd8207028607840ed823519f2055417586570cb2337468084c9133e085c64a4143840e0bac0fd809b010e231c0018249028607645e2414380062f0432f86570cb22edc11a81428493000c7b342078652021a0fdc08703be07ea102c021075907ee00181dd1789026e04d8087000603d65e481e119e9026e32d865f01360d9404388c7000603d45e98c7704c2231c32f907703b608d207ac09b01ea3fc2091c0fb018103d6043809b0cb6197c1b280f5118e0cc482086550d7a048c2e881fb040a0bac0e981e103b61bf411a8249049e41dc10382b718d202645f342b78146025c5fa424f8886102c22b424980ae33da103c0930d9a1f3c361820719262fd4018821b00f1081e5f5905c840b331c63383c3199e028c02b881083f719542e886bd0cb6197c1b288c70662410422c807703a61bf426481fb190634dc88883510146015c0e3c24f1ff9048e04d82b681eb231c00186570cb22ef45e08bb302460bac07a83510d7a2a4454582b7179e101c5438bdf08c210bc54283db1799026e0438003040e021c00181c70492026c04388c72082077c102432f879212fa102c8c70b9a000c32c8be1177a111c2d582eb101608143e886cf0f5a024c54d815f065e2f3c2e58bdf0ac626747ac8189179a2edc2ae8ac2865f111c00185cb0aca2f7a124c0870006081c0438655013617442b186bd0bae231c8208657065e334469e8aa11a6235141248057087a0f7c04986cd0da21f3c3df876f0ebe117460783c0865f021c32a85d10ac61af42eb88c72082077c0018bbd15362f545e78bdf049210ec02b837107be41c204dc0870006026c103c1df1791026e04380030136071e0ef8bd28137021c04d81df0b85026e04388c70bae077c0018bbd05d60ef2043c1c702aa071c04d8c5700ea021c7f88c51056e313c6248c4d18ba302c0018baf077e04ac0f38c47040e02645f2803b00da0fd4864420782fe081a0e3c09b1892015462b8075010e31441df8c4d0cbe196c1b28c450146071c63084471021071e0518c5106a2312402a81f9038e102c46082a70d39071e03a80a300aa204204dc087013634440e38ff102aa0cba103c055040d0cbe68e84c919ea000c5e486590256079c15b825f1a160cbc009821307ea0cce00c806c865f325c66f865f0cae332c11a8217138e1574690425f80823d4a0e3c09b010e3fc467a8cdf18de028c658824100aa000c5e486550cb2079c64b817f0ba2158c0e387050f9e1c6412e8215042e1d92103c655102e1b2a100c65506de0c845274143842e267a04dc08701363fc20a0c055038d04ee32f86592052083a07ac0030cb22f845de8bb30b560bac209409b810e026c32c821301ea05f401083bf0c0e180c2fd86550cb618140a881550ba20b1c2b1813b0bc6162c25e8f4e827705540a8800317723d745ed8bab00aa1c7c0e380af05560cd207ac09b0cb2084c0be808701ea04ec65b40f58cb6021c04d8659041e084c0be8021003208541df86030bf619542e885630282057c07a81430bc6162c1fa8f4f00da12940858cbd00aa071c38687050f1e1f3c373871904b60d444048c248287000c5dc8bb3213201541a8911281eb158c0be802100320efc00186030bf6196c5e08cab185a443c02a80af039a178c2c5870d07ea3d3c3c7806d094a1b9c08580f48283196c32f8365004200641df80710c0617ec0b181430282178c2c583f51e9e03fc036414180062f6c22281408287008400186030bf6196c5e08cef0992178c2c586fd020e3d3a0a0c00317722ecc84c805506a23ff204dc0870c0e17ec32a85d10ac6026c65b8cd10282) (ReplayFast.packedGroup 6 0x202634b826b0bb91ff623d83c28faf13ec29147d38d2a119429e47d184de0c9415747cf89d61f1e23d84428f7f0c4c336473d8e7a1c9c17447bd89e610ea3ddc31b06091ee631f81010979133e27c8797099d1ed633285da8f6701ac20047b18d2e40223d7c6970cd91eb60b485288f570a4c2f386488f5311f420647a7862219b23d2cfef06a91e7e231853285eb09c417a479984ca0d823cbc7630f151e3e17a878d8e7a1d8e3e2864889a311b4268400d80aa1d8c837900b20e600340a0478589d2104a3c1c04701051dee20d841d06ea3d8a3b8c02d013e0fa402f476f8132108c019807c8a7700ec04145358a76198c29a476d855603c23b4c48309ca1424206476786e612dc1e64765a0da1b9a297c52f02f510f621e843f08923c4a21ecf25087a3c5a3b0c5770afa183a3afc54f0c1d1d761bf837d0c1d1d6e27684328eab17bc177475388f60efa3a4c27b05391d1e08f80de8e8b11044cc47418bb219b239bc0950e67009c02d472d89de19b2392c0e101d202dc14e472188f61ad238fc02500c11c56795844d1e4d1c4e13882ee8e1b13bc22144318862020a385c02107511c2633285e28bdf1a742f746dd81e6443409f4015819a1b7400a470586e60f52381c18f03751c0630a861105c91bf62e1872283f31a8c0fc46f788c2178a378c04504660202270c01d01760a7c0dd44df89c2405c26f426180520982377c37307551bb683686be86f31a7c1aa437786f20ddc30746e58d0e3d7a371c72f0e451b7e11f82170302425410146db8d1e3d8236bc6930a411b1604c86c500f10b1608884de857b0af430082c48d97015436546d580aa444a369c61f219d12ee25d84bc82e301540b846d180e643ba367c24321b1032e05680ca8d9b01bc87b46bd8c223db215dc06f0575103e32c8f8e80bf014402f405b80a2016a030c05100c10176028805c827b01c409e41c580aa071203ec06f00f9080e0398202827f01c409f407980de01e203ac075081d0eee02b83ba8783015c1e041c980aa07220e5c055039503de02980f681e7014c079407b80de01ea108c61104211ac63e387b88d531f1c3c146a78f8e1cca2d5c7bf0b551a963df87028d471f3c84244e38f9e138a350c7cf0f551a7e3aa87528d3b1d543a0469b8eaa1cb2349c7990f2d1a163cc87848d071e643bd40398f6600e2340c7b30f5119fe3d9879e8ca71ecc3b345c38fae170a227c7d7089d19463a487a68c9b1e3c3d846058f1e1e922fdc7af0f1916863e885a08be71f4438045ef8f7a17ba2e6c7bb0bdd170e3da85ee889f1db422740398d6200e200ac6a7002916ae35180148b431a7c00a44e38d360052130c09d00a20982270c0550dc9137e05780f180a603c226ec29b0092049c06f44db808e4132251c62f1f51128632a8736893f1844329449d80923e2a24dc6110d250a8630a82a085471854151445d8caa1a1222dc6550d010c1632c830488b3195433f44578caa1a0a221c613093910ee32b84dc8843195c26f44138cae1382206c65709b5101e30984a28787184c24f43bf8c26126a1dec61309410a7e30a829e854b1854152429d8c2a0a721cac6110ca10c2e32c830a860f196418343038cb20c0a1b8c65709c5024e201809286df18bc7e5436b8c2a3dba1b3c37b07990d8e0018bd286bf000c5e6433780062f0219ac00317790cc60018bb8865b000c5d9432980062e9a176c00317910ade0018bde84c342a402d424f80e202b409e4249862e08d2108c6310c990806827871283f31dbc22d413b849a015485e813b1ffd0736331866b06c105c612682eb1ffe0cdc09dc7090f7e1d1204dc3670cca0d7a049c08702b2021c7c280870bf6181c865808702a601d40b08093027607a404d414388c210ca04dc2a7013607e404980870cb20d640b0815304a60c6c001865717663d745de8af715720bb41a9874d0fa61c9484b82cb114e1d2c506409b8126021c0b0815300ea026c09dc21120f2403c10a81e900062ebc5d98f5d176e2e9c0578031012e01e409f86c301eb1f3c376409b810e054c0f4800317722ef412385ab01362f82049c087220a000c0f48baa810f05c467c8093029e021a049c17119ea021c07a8171026201d409c86070bf6055c16081f90cb6197c1b086fd0816024c46381db066204ec1988cdd18d6014c0518351207e3ff209dc07502ae3094616826106a2093a049c0870272181c2fd815702e20b040fc865b01ea197c1b086fd081601d432c8143039a0efc09d820119ba0adc63590270cb2028c1a88ffd0126287c36881fd0f7e30443718248856f4374043420182ae309461680a3223d05c6043814f02e1071e0378099043a00c403c4171810e03d40b8800317a6078465b81e7193e05fc68883bf02ae30dc02982ab038a1c143e787190c0e17ec1638ce5027207e432f865b0cb20d9463b80a306a2287c12c81fd042a403c668417182e207840f3814f02ae050c03a8655027632c46378cdf1a42325c12080a302fe056c68e870b0d96158c2b385d1065904ee32d865f06ca055c0a186070bf60b1c0b88075027207e41df86fd0816103420382610276319463182ab10ce44b4386878f0d523064055820082770efc0ab81430276437419480a306a2071a09dc2b702760cd41a88beb1ff90cd65fa8c93198e086c01886da8653050c6558c131926))) (q (q (ReplayFast.packedGroup 6 0x332619086d2888f13a420a842b085201fc2238cb88d0310fc82e45ad8d0216b265cc96d0b5e25a2509ca110b5e284a223c44718f3253454cc5af129127f64fd85af13f927c610480228f1f0cac36946798b7a2f12223c227088e19e43c749e99f9212423c7c5e30cc2136409c865703ee1a5c344868f0292008c55b861713d216bc485897704e21e3a4f4c9231302260c48783210c923eac179444789b2195c2238679803a052c1094447844e111c33c85de93cf279c2d789e48cf3089c0a781590bc619e454c44478456089c1148f09088e053c0ac89f10d1231e434b8e7d1d1e3a0c72389e91d2131e62af88de93e319b41b2845d18f2344c6738d4b1aa227a61a8867113d1111e784822b044e053c0ac8215088e19e63308023156e082433c85d10afa18ec31e83f919720e3c2d789f09973277c50d89d9140a0cac400c4fb1dfd111e33683650be231e46898ce71a96115c1a880a3048627a440084fd1ff9001e2238006800b090c00249a38c4a268a270c0b309c101d624187b880df01bc03a4aa980aa2aa2654c60b1971317630e8ca898870f8c6214c5198ba31425f1c4eb17c52fb63098bec970f1a2c5c344d388e2134a538c69514e1098608982608d9f028c36740cb8226032a366c0270d9901ee017807a9543027c5504cc7864a3efa15dc0950575103e186840e9987195c32c814d003e10740ac808697eb1a245fa4431808610c2660c43b0c1a3dea17ac07100e60bd265fc283057d32f62ff8fa899730c1418583111f3932de0598017003e0eac61fcc3f075132d6305858a996709f418783049963144c0744cad8d16115a655c04901cd32a623584ae994b13ac2214ca1989a3e0262ccdbb189b316462649e1804e278264fc47d0875326e3078377193315340114c978d2e17824f0c09513c2016a64acab70425324e0c481d4991f17cc3834c8b808e0202644c53f0b22321e6238646990713bc1de4c7f88da123a35bc6b70ce51b0e357864a837f028c35640f1805e01bc055807b012e1b1c361904b0b561a8c0df80f098f712a40794c779e0e0f9c78c4c7587d6399a639c4e908691dfe30e877f095501ee04b807a98df18fc1634c6b89de11ec1de4c4387be310a634c6950a71319e3bb849298c705fc0e24c618d66192a62fc601098531466288f0698bb0f741f18f0c98b30f841f18f2c98af1f547be4c55a1263eca629d0e905d131461f48f1a989f1f0c7eb8fb2989b3c641f58f1a989718c4624c6911f51311e2e187c098870f6c6d84c418c1217f425f4405849a10125fbc69717ed16367eb82968b1316342fe8588987f13bc3e34c3d8d1219b261cc1111bd530de30c8672986b05fc3654c3386423f72618cfd7052130be0638494985b0b8c36d4c2b86360b1a614c47b097d1a1e31686871f51309e0868d789847308c08881131bd1308e6f7810f1c31306e60d8f1f0ace3c8260dc5690ade3cd260cc6770daf1b5c3ee4c13864a3efc608c353181f1a7c3ef4c0d9fae0a4a605c19d04a607ba603c30f0cd9301619e830d06c9289e063899e8ed718fc3ae400d84820032365c2410d951c5e304860d03351bd6109820d05061b4618883048d9300ec036464d8036008479e83c288b702b409f413d8c72116a03ac245013241ca003c0750b9619343b5400585d60864003813d000a003c51340078dea1bcc38b86c90da2001c03c4a27847e289a601c0af01ed2ffe1c1860e97fb012c1ff83a88323064410646dd815e043436e4bfb8f4a192a2a9c7230d36170c3e685530c892fe646f8839018e25225fbc659061a19b25fac5cf17e318d422c4bed88f618fc3074beb8d323dda5f3c3d507f92ede31f84bc8bcb17942f38bb68e7f18e41a0873e97cb120c20683af09852f8e23e852b029e10ea5f0c63f09712f7e14080d505452f6e27c84ca97b30b6c0358132840f005c1034bd5864a0d525e9c1b305492f3e75b8ddb04323b12250c635094105e60bc83688b9b1734341848e979b031c5e4d0e905250cbe31d832e978b0cac7a44bc18f863f5c8704bbd88da12425dcc62b1f592ede248877d85261a6c3be473f8d1a115a340c6810e7d2ece13382389757187c5d54baf9f4e1f6a5d3cba7055d2eae1578ba98c922e9e0ca87cc8f7f18543df4b878a1a14da5c1c4f909990176013805d21ea0aea5b1c63107292bce35887da932b0c544ca4ac38cd60da255cc04701092ade0cb81990c1d2ad679c84f50f121e4c2914ab388321074555c4e901d12aa61269072954302640518d68953712cc1be83d495333c2c28f8e5e952b0d54545c74d0e9e3f5c3e28f0494f700fc0364a6b8d2a1772533c38f1e191f563ea87c094c716547998ead0ade3c6a25ac485096a0dfc3074a57878a008a521cf3b03dd28e63d28f3e944f08645134a3180920392513c0792102439250fc58103a92876348866c941b02bc09e49e1a1ea01e2356c0530d59271e0268022935b152c31e860e840308fc12c820121c9268e1958fe6933f11ac248499d8a46266e34987dc932b09941b4499185c2126a4c7c1b305392406275866c918313ac1df48a98c323eea074c4830875038e074801701c5229e23e86b490b7184442d43af86f60f3a1d3c3a700360eba42dc68f0cd9205e27c85229027139c23e844289a713fc269481188d61ddc247480f88fa0ef2405c63f0581) (ReplayFast.packedGroup 6 0x2cfa4fec0c7108120062c687c28fab123c25583d90a411e1e011828b0ef7121c30745ef99423162268c0c71055133e27c8c568603099c32c831101e210745ae830107023e1c268819d0452133c2f78c4708061dec0b28801083a0dd41c18209062219647c3843908a211840a986d10dea09b42fc86010cda174c2c281d50faa16bc3c38b91163e298c5c647d592da1e1e2948c310f2517be0a9815118be1b42267c2290ef6107432c831116ba0dd41c185ef1f0e311c21c875508c21f5446c85af12d216bc4a484030b5e133c1a2897912c225dc3c388f4899f082436886f502c609b426748d98b5e247a3eac92312da0c443aa87d50636260c4b1898112ea24d427c859718ad1f5618887550412196436886f50bf2180433685d30b0a07544c1896311f225ec27c83251d4d1d5632c83490fa9134618880f1083a0c041c08f87080608f4214842d0eaa13440b2815302a21b4430084c311b216bc55a896891b327f44b6480191b22372268c40301e23e1c2f7841d07020c0432c831116ba08f4214842d0eaa134418d8349068a05745ed85af100225a25edc96d129a260c5a5c963130223e43c3c46d1e7e1e1c5ed44d184120c4432c86d10dea1f540b1826d09a22d2c2d784cf81d6133a5a5cb710da624744928927123e11b430c85411f4a2f6a268c92301d613444c147558622196434a8c690cda054c3aa4ab58b5e258455a895693fb258c55a895a91b3236c55a88d8900325e4400861712c225dc47a84f91fcd20062618800899f25dc4bc84cf11e913464c088f9099f0c945d5430184ce03c417f8139062219644fe83010ef610741ba840316ba16bc66884270faa13445a68b5516962d5c30c84ce89a325844bb897909a218643cb4b718b5e2bea5aec68f16ba216a180c31105fe0c0409c86590ef610741ba83830702100c668842708c21f5442d894d19a6185c49a898112ea165c5b84cd38c1e25b44c18d5509f2258a668c4391993198c2f1477b88c61dea623c66316b927f6078841d029e0bfc180813907060e042f783110cb2100c214842d18d227f42f186610d1e183c30b85af12922f964b089770f2e13424fec7d50bc61984347860f124627f42ef4b7192c6260426887870c8d27f62e889ad0c76260c4b688f9064a27f23eac68908ae17c433645ef86221a5c13485ef0faa2d7621385e28fab19645f2833b0eab17e436845ef85fe43b22d6c68908b9163e3ea864881e303c45ae84e9087618242ff85f708d203a43aa8cc913ce195c2748be50b1e1a542d7891f12d2255c4bc903903ee13ec2d685870bdd16b631185bb0ba219cc2c587db07621aa4255458f8cae13a45f29039082a07dc201866d044a08ac6238461079a431c2c785af123e16b42f7c97912160c842f745ad955a2dd45b883210b7a16b2664cb5d09d210ec2ff846901d2100c4f381f70d122fd422b8459063616ec2d785ad0bdf242c2f789728b5b2ab45b887130a8616b22f7c2710e26150c31385ee989f0e3c7ca475581e22d74274843b01d207dc4718c4f19921d52666c2650479332634b86951246260c4ad890f06421c4c34e87df04f225b23aacc4f11c618242ff85f708d213a432b866d062a0894115892309d2105481c8755188e118464bc3cd0b151d560fb895b0eaa243c1908982989f238c2ff84690d1207dc22b84590636173c4ad8755921e25d44bd82710c4e14fc3aa4c4788721bdc66983aa97cb0c543d74b5d89d210ec30685f701d2195c18886d10cda1a54344868f06360d145898b518b5e20064bc896912ee255c40088f49627260c4fe896c94cf313c79f49fd9302256c47c880184f23d1479f40f181e21a54274879e8f1f053c29c478d84d2325a078c0f1197119e630c878c89b3099c37b4447818e20da078c44701e20524332878e81e3111c26c813909d2105432b814902b2332c078846114ce17c47ba866d062a311c4fe86d3199219e45f2863d16ba16bc5ab8b4310022a9233cc63b0c7e2d742d78b5716a22a945288b550cf22c4a664c4a10c722d742d78b51154a29445aa8b130b2a33325aecaa716a62d7458a8a530b2e3332623ccd10c6218bc5f2c6d315322a9c5af8b1516b22d1419083b71ded299e32b8be50f1f099c81446d395ce16bc57440f18292332c2128159088e04e427484150cae107c23080f10be23dd43368315199e33743698cd90f1e336c4858957100225e23c7c61709421e3c485897712ae25d44b982710c9211ac2a18c468f1f16bc4c089350b2e299a369c63b0c7e18dc3c78cc91262242c4bb897911ea25cc19085950da533262d78981126a260c48788f90b2e33223c7c78f15b62c0c5828a8d160e2c0451d86798b2a19e23c7c5af161a2c2c56e8a3f1522165c3c74cdd99a218c43178cd919b6242c4ab897912e60c8477b83b71261336e2d789351306243c1c783211de533562d788e2999f238c4f3c5af11bd03c66698ccf02b2055c26c865719aa053c4f380f117cb19a464a40f1a072195c3368be5079a34a460e8c011a6a32ec6aa8c3b18fa031c02b836d089203c25f2c6570cda17d481c8be52052175c2c34cd9923e16bc49149e788ae279c64a88e711a2237c46a8321071e342266ac26919a9335e035812e99ab0c548764cd38032084a668c62d08ad20061908800999f02d40734ccd863a1b4a665c2670bc5)) (q (ReplayFast.packedGroup 6 0x183a52fc61914bd40665e08f7ca02b16c444650118c76161a806c4bf02be12e2440ca3f110203b4577500b839e0b0a804c37307a1401e0f98a7b03d930ae3118c2aa00b0b643d8500381da38a2800cfad05393ffe19283529ffb027402f4aeb88da11ac5754ff78a1a2fd27fac7db18b1297e311862514bd3fc66078674860f0c941838c5893c7165c4f14fe78c1211fc64b4fe58c76183c64cc54b1931050e1cf81428aa7187c2a94f638a9a3d8a615cfa31e8611c427f84ad0cee03ac6154fd9873a0ef27eac62301da331c7e9c80d09591eee23684cd8f861f043c48f430f7613322c7c6190b1d3f262308fe49f771a5c8754ce784f2339c3ed46fd834609bc37e4fad836206dc0114fa78c7a074c2a583c70b153e9613786250d613e7616f87b08eaf18fc3ab4f9b8b662c0a4dcc9b90b662d4a7ccc19103dd3e3e4e585b317393e2e03583fc9f0b05845fa4f818b6e16bc4e8455384de170c2e685530f820a442ae86449aa7187c6a945fb8c4a18ac5b7450582da17ec28246fd8c561bf468c4a1984de031c1494989931216cc50c4d4b9a962e7a4cec99d0ced3dde6638fb51a313d1e1c78c7e8dcb0b743724b839e8e192205ec0bd021119ce3c987d90ce51e2e242860e8ec713e430c87630f161f6c5c18fdd02720c6c65946738c4613ec3394f7388e213d47cd4f6f84ae09540b6438b87163e527b6c483192d3d9e1e483fe9ec707442c5475785a63f8a1cbc4e30eae0e5a7afc4f308ad11e631e83c90b15005623b847900293d760b483569eab187c7f48c7e9ea73e643244f4f820231ba5c1c46d17053ce639781bd141f09bc30f82ac9403280450784f5140d280627d84f9140132fe14483048a3f396477e851f1dfd0a26144828b0045274e30f861d146d103e20789d2967b107421b49d38d1a0cf422b49b793a616c42d989b693a7274c2dc8b3c967732fc59d4c11982219d279ac4ff186d3c9e62c832518210d1e141834706093c9610f8d18993718d464d4db18c32187c54040f181e236c420d4ceb8f9a3cfa078c0f11b6233aa790c5bb0bb926ae2db89aa8f2f13e43cb4ceb89de10741c08cea9e2f0c9413c4f138c7a15343074b6d89fe13e45b64f05841a3dea753c26f17913a4630984ef17ed3a3e22a85209d0713fc5b44e7d8f2a192272fc3751c8f012c1d44e1988fa139c1df4de98a86321a6d8c0f109ce11f40a4843a9af3139c23e8d67809a01241de47bb9fba04e43dd46af8d5e191a2f0c5bb04a617826b2cf991ef9349e06384908ce719cc69385209ac70e3c2474a7184ce29c26afc04d0755355e2de86210ce5354e13787b71fa927260e989c89aa3031c2f24d4f804208326a6c4630835352e2d989cc8efb1df424a4d4789f619ca643c3b70b2a19243e4867f0ae11f566438b5e8d0b1a4c34286830c461f526a2cd19043e0d4a3eac46b09f61f526a1c5b311c5350631e82c29a7b18c47e54d379a5a23362d788cc9a5b34b44ba40f181e234dc69dc8cd12e933e667c8f3e919b16dc4664d3781e234ce2d78d2d8b66232229cc4630a71262e696898b0b6e2862698c60d061534be23085da9a5b16bc2d989889a4f11442dd85da936726cc4a64d2588a2348e2dd85e0811301140444d2184a6177a68ec1a31a3309bc1484bff87022ffa65fc5b10b6626d2599c6a5034d26ce2d785b3137126c64d889b2939318f465f49b3939216dc2da89b2939327242dc8b32967727442dc8b3a936316c42d785b31361345602280829a27099c11a49e984a608d22f2c5e513d134465a88b9c96972d2c4ba4b358b6216bc59a4d0f846a342e11c81b501050e0e1c1854e93eb16c44fa4d0983ea341e29d823c9a030dd420c440f8c02103a660c3470c72115a5f2c9f70b622862593c5b112e92c4e59385b116a5100e5d9840281e303c45898bb38b5e2d2a5a8c5b516752d2e2da893e962703c4201c40312e91d5631d858489a70dec20c442d8b5e100e2d8893a86f316c42d789f6860f0de43ef40f181e20c44183842d17650c1e07883110806118c1838c68880731e40788cc1083a0e047c384030eaa134a183c14f02a60c1a3aac6590622216c3aa8b1316960c6c0ac815d1ef618042618b5096970c4418183070c0204e40ab84c30b5e2f944bc862312ad134e0788311162633042694b1385060d1418144d3883a0e0418887550cb2216c7c384d3063605640ae8f7b0c02130c58944d38cb20c4442d8755130610741c08f8708060c0c18386010272055c2618b4b09a533ee2d78b9086130c240ac830299830c4407884e90292330267cc26f1fb103c60788cf78ff616bc3fa4cf38d2e09a42f14cf189de10941df847f08fa10723d3c6590f4d33be174829304de28a2666c26503da07bc16f806c972f0c546664801900219225bfc37508391e5e27d8b6089a72e545b58b7f172e18743cb84d299d70dd41df4ce78c321d8a672c2cf0579338e05a80de99c3053c29b4cdf8b5e25da66ec31d1471336e1928a3899a70c6c156429584de0a5250ec6111439334624280228447088c3244ca1818e3eea643c5af16ad317e133823c98b318941928674988f150c30d8c868f3f13b434a879e86030c847be8fab0e2503c618080f117b7084c010841c96bb3ed433a49e98c921f0c7eb877713d12cfe7ec864a963f16bc50d4ab5868a0b02531c4f909f6) (q (ReplayFast.packedGroup 6 0x2a32515c325064228a243aca8f064a0c84515486990ba21d4441485d90ba21a2587ca2f161d44f679f8a7886130c44184513b8032020c11b5139820e2eda89bc689220d44d634485d090bf01341d6405d812a0172377c04b01cd08163098019040903e607c80c08777011c377401180220eea42ec85d10bd2ac64fe88e6905f20e42da882e94430c94510499b9562298418e8af08f7f1efc071452593361492899c1d303e544c61f885849f573cfc7d58ef897ab2f546634df7843608646fb512f84ce1772896c6010c161612878c0270b3a43c432886c098ef0f8c63b4cb58c0232d2387c6510e1d44ae1338236a2530c543cc512783a6162c30582bea24b1994665428d8042007c146433383a6099c0f681ef05a61b2411b83330425444624491108297008c0a58cbea1eb020c11d4ff1862e06cc11a4c3186423fc482242bba1ea0aea3cec6610bc515863ce8c310bd615820c3c17f030e0a42891c17f0391424e30f90931a3144861fe84db07fd337e66f8980a23f16bc49a4d0385a6340a88ec1750a1e14da88dc53302aa14f2377c6130ddd44662f885f702aa054425e5117929e031c472505985a6416288ac325175d444e31e82c693d30b647dd440f82aa053c20744d5863a3be41a981f713d10e061c084d5083944463c2910f82b61032885cab704191c2e00c870aa213030c3e3503fa07e008a883c6370a32115a882c1ed03de01ac1724e7982b639e20b6c23f02d92e0623d8b80a0fb184c32b907c9fa713e461b407b8c463f4c33b407988d6188c13c84fb1fa500be017809700f216e403d510380760212880c47b0f7143fe3e784eb21fb012c1df47759f2a11ac3ba50fb865609dc17750f98092127406f814b060943de38e825ca1e710a402180848e930b2c3a4475b88c61d6a0e5c24d03952c2631d8f63216a008a547cb09151e0cac51e50f1812a017a877c2cf03a607b2875c34308ad43a62778406a1cb1a9c35482af181f17b42574bd5981e2f52871cda5022238a286ec01d01bd436e2128d0084b3086411f825884172adc10550d987e240da3a3c0b30e8d435600b90d485e309dc17850d78d561b3a100c181042e080286ac01f075143464b5883b02d22482117c22f044e066a7c1c03d1f05433e1bd83d4a19b13ec864c91b02d220ca290c92712e205a44204441889a110429050c780a6015415845ab862a099411a4473a09616ac2399050a18b0c5416f8fbaa187047c860c0b3021130360638c0ca17f040409a50bd813e1bb402f50b185a609ac85846b38d663d0285cc30f05453d9e0358f66a16b152c1e5858a95e72bcc33b50b38c1a180425e50b182e60cfc04d50a9862642a23c6c5bb0f193e3618a826b0d2e0b647c69004a15f121c25f42c985923f3a854c2c90e91429618a82690d2e0d92371c6250dc534462b785671dc12ebe3128baf1f7d2f6e59a8d10934b01444d24225811a42945ed82250bee199c21d42258baa2f6c109820f004208947d78418a14b32cc07850a38852020c850c01b0831327e2738c9e9ebf3d7c291509f9d3e0aac76b509d86363d7a84dc4f30a45425e3118baf04f1423e84782c6a12b1f3434f87cb0d2605ac29380a706ad15ce0e18572a11f0c6c2c74491816202ac248508b84e20bc2844c46b0955421e27783be8f7713e43dd50858c1617f4161508184e2170a83ec4e70cd941ee13b831d055941e634b82690bb941d6041823ca0df2db430582c6a0db0434828443d89e610f2802c3132009050e2778142984713946114d73861e35ca823c053208d4076038901ca0d7118c20c506984ce06cc0fa506789d614f2832c03d00d9263e18b898ea0c7058429b4f859f0a1282830c3170cd9417e0618ca48f4b1e94323505b8d16195433645db8ba2176a82cc06b020204ca820ce091b4a043c7144c5198a236cc8208dbaa0af04141e784bea07f2d9481f505581f60b0a824c1010f72183440550318c7a074c64b400581320012759d0310d7539fe2bf860e9b0313cc29b485d864221725c0c63f020212fa5b6c63d0b15039602580e496832db45a08b80961f41245874d71890a0e123c5c63f0f15309e109823a96bb0c845ae90e0984714240744329984636046138d7084c70cdc13183288ef718ec3bd4e7982c20c126e9c6650bb937366e68eb31bae086c73f4dcd9b9a085c10e8dd29b9b373410c8e78a01f0c841784f6d8bfe3db2131d00f04c6086419a4d7384fa0a7a61ccd7b1be230e46b95051815603ca6bdd0511af6044c70d5051821a043c6c5443d888a10f2827c063010d413688482c293ab03c41c244c78e761edc26382f0900f39cc6dd8ed11c62201c75641fd83fa27523e8c6250fa14126568831d150541161908354a0871054219504187b636da371cd190dc61f425d3c4670bc52e8e30c8ba71f8d290631e8b650c1d28be5178a4094430c845104a2d864228b20fecba303fa2b426d0c3df07d6368281fc63f0ef52e0e13f828100452d96142828700452a4e30c8b828d6f186435b4a4195260cac520445588aa14a25a0c4fb16c9298e5318b40a06b18fc24382870c1d31be0b0851b02be31ba819c63f1fc540a608082bca04736944f08dd8944b0c841928a2496933b5c76183511ca521d618e887496832d0427f8b48a03f13d44514a2f864a0c84517501b8d4e1f6a05bc0b70172) (ReplayFast.packedGroup 6 0x24468228c4b1221261647e869d1bd638346f68325141914364c2850d170e244a4c2cb8712cd143613891a90a1a36044a890ff0f9e030c06f829301661a6c3e691bf185208444c2864b1792186c4bf83c9238324e42cb8978a37f185c3188649130946a6299853702a2054c8838d8112a23d6e23d8f5b118136065588fde92cb20a44b28841170f18dc286845702a62e1a4b2cc4b105620fc4a7d045238a05946c0491192ca445c4a78fdf12211eae1aa874d0e9e3f5c3e287aa9fbf3f7c5de4ce18cd619946705117a22e20fa8cbc0c320b144fe0608c989be3064c7a7407d812e01f2697c09d0809336618e82f091f70c8418e88fa9963168c10140e98a2a03a25b8c17b197232c42d78b71107132c607188e323523fac6f84b7181c62fe46f88169123d2d8e44b85af113112ee16a8b6281d3120c33584bb01d2055c5db46798cf246fa48bcb7115f91d960b489088d3b240c0638828897712ec289c8f50b5e23e2284c5090f3d12ee34e8513122e0c5c10a84a5196216bc25d84f3198e1f643ed87df1fae1a9c34f876511bd12ee335831101d212ec4854cb18906129418b83110cd6085447191d1121e12ec8e9843a8d3b0c5466c44bb8c4a04e433582590cca0cac869869d0fbe3efc33a84f30b7634bc25d4b27960e16bc58645138cd6144c59385af12f12c9e33589830a27120c28991c11961245e332866b164e245c89f8940922f0c545938917164e24ec47785af062e238c252821523a2465c8e9c4f3198e1f6c3ef86a70d3e1d928e8c3250c4a19943918fd71e861d3433a8353239f16ec12985dc8ecb09bc19287d118260d547cb829320da028c1208764846f084c11b51cda3661f1a8e5d1a912d94726416891502d224ba25dc48301d2055c25d51c784821b128e2c3210b1d44fe2898cb10c6e056422b4a2b945644fa593c5b5164d470e3328210a32f120c33580e9232e10328e0c63702ae12f28dfc3212115443e30085f9221d46f6300910f8c0e183464a414da21e104a05fc0bf029946ee23884ff095546e61958278a36f0cac7df51b58c3e18645304b218b5e2c825c5cb41171546ce06980d9004544460b49044878311241e04d478c46351a12cc4152221026604c8258a2e3027c37c4f6d8c123db28afc69722e140b631d915e83730c5c0dc4fd989de3f62131d02d04c53e0e08e8f82a16b18ec85a47a989ce1ea287fc47b21fd321e30e8c869913186c6444f6d89123db2270c01709c1410e27490429e270a1478951b18d1e34ba8d7c37306fa0ef28d6c30d197d46ae1f884669f8b01247e2506587ea1db2783c17301351db60949064801f412c856800f0ed936de02480de87b30f646db8f06a35320f40b48922a34f16dc42751a581b61f1a822d0451fde3f1a60cc4fb1831466e18e919aa34717fc7e551a18d4e0ab28b0c0ed22c11e563ca8f40987b195461e519f88021c141ff519d82b6104a8cdc277177146661cd83be99cb074c672453989da1e9a171c2e3093d05d60ba8538a32f055c26984c0a2d7184c8b545398d2a13b429c51958a7e164c2b84db79b6e3c623ccc3150d2e1e624d5c5af1355464e11e82370622084a218c43120c1464618a8fbb0f63054c3d850ab80e642aa158c0ed056126be2d789aea31f11ec3e383bf00960ea41b9900c9f733ee4156518d84ee1eda03ac51300e9462e029805102312f065e08fc6a3130b5c5b1518790d6161a8c2c32104f1460e0638918a303456c2a78f9f0032037a8bfc68f225d359622984fd1ac945f61a1913694af2edc5f0810514ad443e887814ca2f71d741e65179803200740704a31853628c28bbc10904220b928bad0c302ba441a8b9c31d06562b7a100c0a306a20bac1004ffb80a209047fd5033839e40ca668c0b919a13f8e1698fe2973f16d42d88b9ea2e30c5483e516f8086020a814c52102f6394a7f1c63b03a63f8c81481010c1a058425e4a37944a28da8b6cb4117313d2e34a8f4aa2d71a544805169836a317a8b3c47b08fe40c27dacd191f6a316255ac0fd05062ad2166c3a519050a8613d82cd01ae0a8264dc65508f61f1c5c083bf01b2034c1e58b65193545961e4916383a616228b0c64b022a1bac3e5511d8cca19ac88e515f8a960f2c2c2515d862e06cc3a44b7f88722dfc21a515b803e006c06f48dd818e23728acc5ff0c1a0b026dbc3d907ce36da871d0e31ca5455e32b84e920c31854830515585b641a2594cb290b6a2da255fc5af157d454e7e383251a431f34549869f0b7634841a94a4b8b6a292a891c26f181a1f0c7a041b983720374151486b8c1617f415f48698146454a42ec85d10d20c94195886aa14310a4850808485930c4c16450b984fa42e2050c02d07ce02824e2d123005627128a9c24520e5454620e841909d210ea8a7c2130da208322c1c57b0b06183a73fc5791cfd4536368819106152ace0ab8ab28d97028c36543c189520f028a5c58107a927164e2805ea293090c35149c786ee271a007c00f03890286050805ea28f15a40a05145842e0972886c4d708391cf639e908a941b300c8868a0c87b30f646d983e11e110f661ec83dd1b71450e1d0806908013f3e14e8fcf009203828a0d141109616e444851418b6e211e2da88469597099c7f84aa595ce0c845524a8f951e2b2c18e8a7ca27f29e4583831d158d28ae5158a3b0656)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa404e811300b51406300860b0b0d13de21a8c8b0865138e7c08f8e899716dc2da88c288a71994897412381a60a1c0914447a386005466f440b8c4213e433b431f9f720d52074cb050b5e2c2a066c66b16fd01ce23d83bf1eae2e0200ac073002a03a4174869b0f9a03347e3864b1fc2165c177c97302df3e144bc40cd80e603a400a850d062e0c5433586690cbe19940b7831f05d21cac349840b088e0bbc3a987c70e420e8c23d844f019a037c417801d02d2426c52b444f91de16d447a42ef88f60ba47eb874d11da113c7de82ef1059113e31f82e90e561a4c18d83211272115c2798c530a46186c8e48c9b1265111e00a80730bca31e2205c2e90d3633aa204c5af12990c7e0398015062a17945b386d3062a1c8448f82f18b6a16bc57142ef970205b41df83731e260f3a0dfc06b217d060608082d3101505be28689690b5e14344b640e9862214340748abf157903a6039801501d20c442f2890281d30c4418a80e911f905b623d87c7170246cc1b983be81d303a4188850d00e6005418b866b0cd2197c332890708f605b43b288290f8e0efc0b787c31fae0a4c13788e9019b44040b080cc82df19247e38f3f0c36244c4748c9b121905b63d5831b02da2f2414986170c321cac0df891282db179c137864911d21f2c31f86930a46205c27984571225033e5108a9c819b036423d863f170226141b9860b1be246ca055c155220101ce18b8cce802b03a400a831700e602ac46b88d511b611b420488de80e70054074831711b60c5c00a816d104a005418b850d015605b40b780730c7e033c18a88d302d20334473831f1f0a23842c888de82df27e446e885682db465c039c317002a01cc467413f8b6227da00ac01500e6030c0748315027e031c48f891d11d620ac236840920b2245209fc0ab062a005436940ad8642338200ac66b018600543e38073015a04fc82c88f0815b02b431b850d0cd6030c3e380cf027e19944a3883102d205b418f8fd721c2156c4a4416d8f261d340b482f11f7904fe0638015019e09c403980c302da11b409f816f20b220ec30d86490f861edc29f883882df11b447b861b0c921f0c3db853f11e905b60748073018623cc82c8834827f3e14056c0cf04e214340748215015a04fc3f889710642186482291c51f8e2a4c2808bc10f861f3439d84c70d3e0bbc0c1859f21be08fc05190aa827f03a428680cf015a005433280cd12f213642da8940815b09c43f687ef12be259c1909045238a3f1c27e867902d61f0c3e680ad02da04fa00ac0cf04e203a40b78015018a06042058321208a47147e384fd0cf203340b587c30f9a01c409f87ed02db1cec34f86f305de05b486f440b9272259c23689790813165c6308d62830303a40c0838992c20bd62d789628303005406480c5019e09c423681810c962cfc3e1873b0eee1e2417a8c7f0abe24c41c4840912e625d42508bf5063613cc17785a70995102632587c3042a186c3db81830fe6138c37f81aa830306047c283b39266164449841818b2e16547c28972802b05bc33580c30f8e033c0748945125203344a880150b2a3e144a540cd89f2471200ac16f0c961f3434f87c30e76033c1388b3f006a1f04074866b018600543e3807311e218fc3f589290fd225140858215063e05ac205831b21160bbc1a980ad030208fc06686d90e22138c3518cb1081213dc22983b3089d102e3329106863f192c3e586930cca2fec178d09d0a4506fe3498f5e82df19ac06187c70a1a251c286892f01d2033c138895f02de192c3e1877718fe2cfc2af896882df165c4b44015819e08540b78015222205a40df8355152a2fec3a787510ab61f14349893112f2148c7f084f317ea25ca0dfd111063606fc32586490c360bc42cb8939094224ca178c979094225ca0dfc31f02d21f0c3e587cd0e761bac349869f05ea462c294852306ae029c3404015819e09c403980e9106a209c41c882d0fc21f8c18885970c962cfc3e1819d006a157c0d0877718fe0ccc41d8015191105be28680c3088e251c33587c6819f030c33587c706220c5c46880cf062203a4483846d0d3a01cc47480c320b223fc0b786830f963f1c7f089131f0a24320b7c3111ac6242a067c311120501ce067807301d20c4418b890711a23d5467c855f1215033e335831100e6030c3e3890280e703a418a8073062e033c48e88d308da33e46a98557123d033e18a8073123202ae335910880e709dc30f84a5042a0c740b78f3f14722eac3e187c10f9a0434055906d0e761e24397869f0dc21b9c77c82f1055a0d4c83f89bd0d5601cc36e8247030a028c0df82030816132c236914519f2033a0b7c4a5063a09dc79f8a3917561f0c3e6810d015641b439d869f20963be417883530df601cc11f86dd014606fc27b816e99c30d547f78f7c98832ac44a84c29803e006c0734ac5958a16bc5664b87820a03024c2d03517da037c4c28b6496cf2b6c56ec5af15b92b5e56b859715e928361e78c40930b0dcc5c0450da23a14324b2c8fb16cd253e0d781b5004523ee47d8927065623aa488c47b118123961eb805e8a1b0c5c18883150cd6199428688e5170e239a472c8d111a6244462588e4922319ac332894e8a1b143c332866b062a0c4418b80e90a1a259467085330a6e05940a881531eb6129407189851222247448c91831fbd) (ReplayFast.packedGroup 6 0x3f418d82d303a601ac89981f104a606741a9874d1fae0a5c06187a080df074c31e848d00f201bc167826b232243bc899803f056606ec13d8313058613847e742b3850a061e19f82be80df3e14225806f0e3e061c16589e305651c7e037844b00f21dcc7e387c30eee1c7c2cb8877144e2b5238fc71f10fd1dce3b98b0680df112c03781870596238c2d782b3943628444f78a051f8e1a143e541878896074c31e8a1516da165c630406f889601e40e9863d15163f1c3e6869f00de061c18d82b315260d4c2dd90b710df161c2c485f522f5061e5458a3312d2123455e8fc70f963544342888480df01e45458fc70f9a1a7c3e18fd703a6158c1538e9f00aa061c0e490ad10de0c6c5428a930b1e0d4c364844d00de3762437c07915163f1c3e08fa303a618f489382bd13923b5c1d880eb10de0c8462e8aac95172a2c6a888b488973e142254773910603ec578444b889601e43b982cb19aa074c31e886f068a28ca545cd51101a228a519c86f17a62a2a3b9c63d03a6072c3b9827b21951dce03c848d16e101e607e833f1f0a28cc15080fd05a6074c3b9859716da137c56c8ad500f22b7a5b6c9ed13e601e44f5477394660a8416981d318a61dcc63042a185a6074c31e82a08ee70b4c31e81d319fa137c3b982bd13923b5c8de815712163ad41758e3e89bf0b4c67e81d31d3e33fc31e8b2502160a9c18d8a8500ca32648188b6d0eba0574141910f02b238a475a84df1c7d21be6a8880d11462f244374a8b9aa220342db8848950b074c89981f104a6067454541cb83a63a7c7d383d70c7a158c1538ed7057e0af40e58b65205e009403481510d7236947fe8e52946712347d381d30c7a0b4c0358b2503e23eb407e8cab0f43054c09b40fd85a6074c07e82bc8897074c31e844b0f421f9e13d82cb20991e8659f88de88973e9c0e9863d02160b4c0358b251466112a38fc6b315d9112e2b183d70e3e22ac44f87e710fe3d0430e846b0f861f043bb8fa31f2a3e1445a8a8509f6288419384ab212a112a38fc56307ae166432886c10f4240bc0e982d300d644cc0f88253033a3e14629871f18c3286c508807914091c7e03582d31f4e0f5c0e9863d0ac60a9c545831b03961dcc6ca871f16c9314e57d8aed00f22c1a5fdc2d300d644040aa90be9793156c5e042a184f603f4161407b88e218f403d84ff0c160a82522c0c710d719244008bc90f8615742f68c6681f711ac063861d1e821f0c3bb80fb100120367a087c30eee203203cc46b09f618f403c480d8ab23e5203cc2a10c1621ac161831b01d601e2150c6190c7a2db42c383b10b7612ac4068c3681f7157424940d185a601ac52282a101f603440114bd9873210ca068c0d117b12fd606a802297e3286c5ab88b511ba2b1a5e9c283058e055c368407b89fe11c415f82c3063603ac03d4bab8c12161a5bfc39b23652d9e31e84690c1218345b682c7076203ac2574b3f891a0a3c5fc85e4964b0a1c82a4b118c7a339c51085bb0636461a381c6130cae35e43814abd913e35445a14a8b95160d4a54ecf9b13512a5602c8118950b22d46738a93113e16ec8b240fb80d60a8407d4a5783a618f450ac27b20990b2613d82c9142a02cc16140fb948a03ec011447983a611e2522c1cf036207c2150c1b7054128ce7d681f0944313ec35b4a159f5a42a2504cc590bc23ffa501c4851fc928060db89f99f2635cc4f4c0b501c105e616f817893af09f416c898e9347268c0a9900491e711b447949a3862627a229ec69508c613b429e498584ee3cfc4d1869d208a2eac3e187cd089a1cec34f90fb201e437c11f8984937b16bc52249af81da425a4c2c0a3203905e634c8178819f033c51980cf22e62a12067c0cf063a288452349659c5636b40888e58928b0a0c0af815b229a0b1a49cc2df232124be234905e82eb14440ba492988f63f9248ecf3d08851d4631687509233074438b491582ba130a146c28d22f5244e3049166920f45e415146b38d66289a41ac6151069240e03f823a91fb09f416d898e91e313d43ca455591e22c422a8c61d08d609dc2aa85510ab217322aac61d08d619143e18777231a15547ca48fba23e24c247bc5b7135d23be16c831304ca06cc47748f3a31a155463f48f18b622c9209ec639027a058422c48ef8e2207d4092836891db030c85c48e99f8214a2473c39d210d23760638c5291b7235c15144f189e219b246bc60d1949203e273880e91ab31242ff8ca491a709bc312832518b21f643ed83071fae1a9c3a582ae91a305a429348cfa13e38a2461c60d053d14ce27585328f571eac71548579f620b9241ac30f1e951f4e27587d284e309dc13889d6905705845f8834c9053257c4aa882789fe25c2373ca010dce28223f8c6610cd20da23f7c4430cba160a3f6c04100d91fae18883028fd318748da47e389d6101a3f0cf3d0779112e1b6844a8f171e2c81f47ab9dfe12a477b444b80ae112c83847a9a3660f0a245c48b0912008a3b2c609227d1d463458cad02a614da123c1cf03d5080e0c2824704051cb622d8eb30a191c4618b8bd28dff05fc8a346fb8482027c7bf90bc8ddb027c37687708de7259447d89128dcf285427f8a028dbb3a0c5c946d98c261cb234ecf3f1e8a3162340c0f10f5119e624184bc8c2f3bbc6888ea08bcf36fc6ff82191c05169e6fb8dbe8a1b)) (q (ReplayFast.packedGroup 6 0x1c0c30c8fc70f823d0c08385bb0cea0c6c19081c901f904d642a859710b102fe3cf81550a7901e67c2806f01f6074c31e80bf089605c405f807900de3f8c07d813508963f1c3e08f430c32074c85a863d0b7619d435b831b09e6413c25b8ad7194212e4309847b21fe24445b28fe5196e12f225ccad30b2e2b9a25bc69509ca308c3b4906b0f1d01e607d844b0c7a074c037807902e314042c4836d02e111e630c84f91ea5115633185dc826b21fc2cb887680f303ec03c806f1f8e1f047a185bb0d6e3f4c2798ad7090644e205fc135017e041e037850f054102fe09a869500de3f8c07d81d3216a18f42dd84551f8e2a4c35b87cd06360c84279869f017e10440e481071aa211e45528597152d072614181c8820f21b42cb8870817f094c2eb8357020e05941638c6902c60a0c27280be88ab072c287845488f343fc23c445588aa43fc3cf84798752244222acd5105710db627984b7211d0a86150806e826b01bc0e981350b12140431e82a1096e0c4e0b082c68543074c0b8d0110c1244e209ac06f03a616ec09a8a93063605c40e4c107222505c603785bb0d6e13cc549831b0c1a0a8415a8bb6826b03ec0378fe303a6137c0e58d5102d20ae40e481350c26074c1538283237a05840aa815b1c6a392c72c81711c9907262b181d300de42d407d84df1fc6072c0b481c91aa20ae4189836c83931294153904f020e054c0ac8c2518ca31144338c03202e07221b6c47b0c2618f43b084b8862701bc7f190b3056a40a2150c1d3020e0af207dc06f03a60f248b28cb50b9e03ec28781358a2a31ba07dc4790c120f245f0406f854203ec0378587026a0ace4f189e4826b01ec03780fb0b0e1dcc7a087c11f461c0c0e981350c321dcc31e85bb15260c6c1908b6701fa19641418bd32226055c7d0830b0cd2442a07ec9dd0b2e277a037c2a101f603f403d844b00de074c18982b31f8e1f047d18f4308aa186431e8a931e6a0c6c56b8b6709ca103421d836702ae41ba189c4f305661ada13ac159087503f607d807b01fa470413a82b38b7604d213ac2751256165c4ab42758d6e13cc54983211f8e1f047a1828f1e6a09d4159859711fe1a0449642b392c21a04485427584ea31e214bd015113109d66a88312826b074c31e8ff30a0221ba07ec29701f703ec03d82a100de29c42c3898a81f703ec03d82a100de29c407e82c9124e186409a8ae7134e21ec0d19183100104d626885e481f701ec150806f01fa119407d831b026a34847e340fb8566186403d82a100de03f416480fb128620cc522895681f701ec150806f01fa0acc16483d718f23f1c3e08fa30f861ddc30c81d30ac611ac18980fb181a031c3fa85990fe609b413a82731002124c3d19113006e1684075836d095d0c4e4068838856701ec150806f01fa04d616482b302690b2623286950a6605543e942b38c3a25e44a889fd10d504d64518d51168d03f616980fd00d6054c0ae813485430b3c135919121de44cc15090b114f50a8601f82cf03a618f47d382c9056606ea03dc34b094101be0e9863d00de01ec150871f0fce1dcc18987a08e3f1c7c38142a180f601bc0e982d305421c0c3b98b110f4327b42cb8a108ee727ac2cb8a048e0727cc2cb8a1a80f701bc03d8587142501ee037807b0b0e12b647185af140901ee03d806f095a1c0c66a871f859640a2381ca1b0b0f0b2c52b44ad9f4e18f40e982d3164a01ac0f88fad163e238a22acaed0b2e2b5203ccafb0b2e2b62037c06f00f22bb42d78aee80f301e4037891700f7074c1894079964e01be03c806f00f612b42c3845516d2165c58c445588aa165c49544559f8e1f3434f87cb0d260a3c0e98b1b1686227c0b491111f7a205c22a8aad06362d8459582831392444c4098e19074a1d1a2c3c1d3062625a42cb8b2086273f1c3e08fa31e8618646738d4709f60c6c18944df9726165c59144ad80f6470215ccb170b2e2d5a0e5c8b50b2e222a03dc07b00f201bc31e81d3039618647e387cd0d3e12b418d82b915260d541a985bb02ca094c8b185870bbe182423091ab07ea07bc0ce8801018635ec1e18b62895b01bc25689551f8e1f3434f87cb0d261bac147863d03a643248228357102e094c4ab894309be24144a9828317a611f4889870301d62a540f744df8b5e2282256cfc70f823e8c7a186191f4e01bc31e81d316ce12b44b489470c261c7c2dd84df209e0a0c889860f02ae32a238fc6191e863e8c25681d30c7a458c28083b1222630ac0758157096213cc64f895e89bf2a4c1908abe895b074c6a384fb062716ec8b185010762444c07584b0839701e40e5831b0a420d543a787c51e8225720e5cfa700f2074c0e5805900d22d9488980eb0a4225e41898f410f961bac08c85af1175072e0e5807902f6148419689790626184c0e9863d0c3a3d0411187c30f82094c7eb8fa303de2d9c0ce829121c217b413691130c1e03ac0ab84ad09e6327c6548abb11e22b02189c5af16f1072e03787d480f701ec7e387cd0d3e072c18d8a8515260d4c2dd825322c60fd42ef407ba05201e603c8313089601ec13cc59715b901ee07e831b05a6074c31e8b2500de2b6c57d8aed15ce01ec27d827915ea1f7427386931d1e2b8454e826703da09644a7444b95be165c583431385a601ac8998267057f26ac54e407980f20a5e26f80fc80f3) (ReplayFast.packedGroup 6 0x296c4ec88630d6629420e5c06f16ea0ae438181cb224629e23cfc7c50f3e0c6c4c487d3238105ce7c281728fbb1a7466386798b8a19e20b9c80302e618543ee80150c7606cc1338acb047a1b240f781d12072231c13e90b9008633442c1900c90071f7400a85cb02e519e679f87cd0d3e1a742268cdb21223ffa2e5c615036623f416d8acb237a0a720b9c1730b960ae438181cb100601bc33c8a78900701bc2cb8a470cf3187c1378bcc8b9705cc3ee82791292172c7e382670f961a4c33c880310b2279434e85bb0bba177c34a84510f5a1e82401cfc70f9a1a7c3e0872f1e861f0c7eb8215094a247c6638a19100519e67e387c30f961a4c3bb863b20f233cc8c885bb08a20c9c5fc86b7214a2ef4279816502a205dc294867916f9172e03782670c32005431d864313b2218c52880c719422004532819d090608f436481f503de0b941939079214a16040a88155098509e62cb88fa82e7470413c87dd0b963f1c3e6869f0f821cbc7a187c31fae042c10a84a502e6331c401c69d089a336c7ff80a3048a097438e904b0d422014401905c8d433ecc82887d082e71f7413c8173123d172e03788f482e700540b942798fba005410a856300de165c0b98fc70f821f347a1869f137a09e434e8cc7089a336c7ff80a3048a097438c86a10b5e172a0b9d19104d21a5c193817306c91f763e28d2c8fab01bc3d947d385be01bc13587b319f23f1c0ce87c11e7207b23e2c59711ed1ece4c985b314e91e7e16f826b1e0d1cfe167834186821cfc135815501351e56023823a8f1f341c0f740a18d1602823bfc0b701c104f6344813c8ed3057c1634763890e11021fccf8707f1161e05c80e4896b2bc457c88f115fd123e25a848e8aab01ac16981f48a47136c11c41378c921f0c3bb8495100227d4471413387ee04dc0a88132899711d425ac46d08d6254a23acfe9091d110631f905686b318fc23d8500864f1a5c18d83591e422a4a12ac5d10bbd052e40086e6814318e41a5851108ad01be0a580a100de29c405f893b0b722322111c6591069052e050806f14e202fc265406f8f1e01bc2ca80a1017e1552037c06f0f1e25ca050c14b01421a24111859511f625d469984d90859088e3ca814b8142165c47d85910d1201bc3e984d90fed03de7cf903481431104050896881a32cbc2d88b8e8153204c5bf8e18814311044bc879f01521f1422080a1054e186c32487cb0d2603440b487d712ad034607b889e81430284054858702f61e7c3e2861b0b2a110403789310e4219243e587cd0d261a7c06881691f7a148c33885d11ce9034644885b1116102a603780d10cb2028414184b501521f1422082a70216255c07bc4fb0c363d046738a210f82425419385c70aca3e8c3bf84b108ea1fd482340d1815202843e28595088203dc46f80d1126103de406890a815302843e284410b0e165456d87b315c216c458140a1888225a4050844112f1028622080a112921f14220895709f611ac3b48a2081431104111828301422e4c5a687dd115602a450882cb06d635cc18781b70362030c7e788a902962df2054cd511699028622089790f3e095411187c50c3611043ea894905061294153876302d219243e187cb0eee1bac349852911be0b2c6b9830f01863f3c08a811b092a02a407b901301411d8e141885905960dac1878763036e06c47e7814b11491f5659f89488f3f11042c3891e8297007c1a2814a84ab1f74111c44112d21f1430d85950882161c3cf87d5116a2c1c411882117e205a473e915d0c92088c4e687cb0b72095c12a86930a5210fc4cc47d58faa20e4888890a901b3f1c3e6869f0f861cec1908bc1208a437c3898a9302d6168c36f47d58c36161c43f8a8d15ce23744f2915d15391e7e3e2859508821e7c49844b58c262fec8808b81096a0f3a3e2c4410f2b01bc4b9444180de16444bf859100de25ac220878f0b2201bc3e287d5107620340b4895909f61e52406c7210fef16d449e47d590761f546a8894a8c9b04e455544418f1e1644037864d0fba11045bb880d16b61ecc2da8b388fcf122c1b8444180de1644220896a8f6711841cf87b288831e3c32687c500de1f7403582d30b2e16444ac84fb02161fdc7a08a211b4a163c3e5909504a2014437c86930d72110435147dd85a618fc55a464d8b2201bc4bf878f0f3e01bc2c887c51f8e1f047a1896b12b2461448640d181b603441cd864c8fab23848ae87d38b6e232a3e2c5870b2201bc490479f80d60b4c85f815302aa41223c7c5970b2201bc49947698aca1dfa272c4e50cd91c7e8b7823c8dbb1a5c2eb90ec8b0f0cfc404806f059e09ac04d81550e7e17422bdc47b0985143e36e8b7c829b11f4273814d016a104a280c6130c1e197422144df8d2a14ca033c06707460ff2268c39b070912de5cf8940889720443ec436d973e2cda159ca63186d0a8657d8fd315e9072606e8bf4830f13bc0b88443077e0e748d9417189de11fc79e91b3074a101a09ac54d0c12152c8d98442820f18242bd84c281f711ec61f83c280f343f4221406f8c7a074c03790b500f20b3c13581ed226600fc5b2818680f301bc7f181d301f601e42c382b3026a041c3d081710b76173c3819111152603f418d81c882e3074c2c4850100de03ec2c380790c7a0a841b68f850e05041e07d807900de161c15981d31fee))) (q (q (ReplayFast.packedGroup 6 0x29c40a386490f861f043bb8f43083a10cc1c38279091e0aca0e5c4610731051e69b803b09b2199413384610bbe1f5403f806b0fba06bc0ce85bb0cc6198432d806f0fd2455412c848b129e072c0a3842b22a20fec27983b10ec209b432486b70f861f047eb8fa305720a4484484ac8fbb40ec0f747d584ce40aa3e9c239035e084a368cd3704ce005436887c58f66084c68746ef8b221fda368cd3700760054278826704ab118412a44f180d645541338f67079211847c59121040e1bbc8b4823d0266076458442d994e2099c18a907919e6464434b8fc905b21e843d982130cb20cec85286dd02aa1b44078860d0bf20dc427847b3803206bc83a47a1862a342c2d5478786920516188801f002e051465f427984f20ae23b9c5d120f11c0e43a8a8e8dab44dc31b815d0a3212f2365c349226d061630d81848d67134c86d83fc8d0b01bc53c859114f91a0613581f5192607ca33cc3a307362e0a2e5c63b079211ec806459795ca0c7455145958c1a4032260c16102ba13021ccc399078e0fea25cc27d061e0dac25c81591f2512e613e830f06d63e44181447588aa177c2218407026a17fc89843f984fe241a0e6d0bb03990ece2798bd4871723d42db88be866f11841cf8143114e0fe2198c317159606cc1338f3b047a07bc0f682db0d91061630e861f14b900ee0c2803b0765061601d85950b2e25ca0b9c209061100ee01d88fa81fb2ea4507403b82e6184c23a803b09d61a543d38f850b2e01bc07e8a2b04ce17742dd8a93071629e2046d0611596023404340fd8d2a05cc275861322be33cc5f58d4d010e05dc831403b88ea00ec0d9847500760c5c0b9861301fa196413e90b90372036c1338acb047a08243648f3d03de39fc2c185df09b63142081c613125103f623a803b062e099c56585cb047a40e407dc6c903dd00ee0c2859708ea3e140b9806f01fa03ec3f486490f861f047eb8f4300760674081880101860cc42dd8337186e0a842798680866f346453c42a1952630dc15083250cf10cc60d781b51e7a099c22a8442820701bc4ec89e50e061e8478b8772807711d47c2806f030a03ec07e83110cb2099c0b98643046a08f41048331020600ec00d83370bc6198c25c80828cf31e5c53644b9873a10cc821851b01e10cde2e986d9174d00ee1e691b300763cf407cc28901f2008a01dc07f008e00ec2338c77188636bc1f28db48207099c1888235041208f422a85df0206006c23f84db210e020a081d1b30206136c3f0410380fe119a07dc0fd08ea06140b9863b066e06bc0da810301f611d40da817308f618ec133806f0c860b9433c84b88a4736846d183e31db912e623d86590c260a2473f900681f703ec1e590b503b2076c76f83e31b49040e31d8337036a06bc188865904ce184c0378643205a11544a782890f0e4734172863b200e040c73c8106866f0c44133806f0c8608d411e820906620cdc8c783358cc62e9a198c2e50d9207d207ec475030a165c07e8173066206d40d78f3d033a01bc7c287e91456099c4bc83351526163c2dd845308aa177c25c8523204e342a291cfd904b2030c0a544b9879a46cc2c487e12072148a198cf8500de28ac0b983310b762a4c4bc433184ce184c22985dd0bbe08d432d91bd207216240f681ef22f60f3423390650bfe3f6207ec59708ea3e140c282670c8601bc0b98015066206d40d7847b0c760d3451586130d0a0b9425c8cf50c3e325432482390f821b2439781f3037a283c156827701f91a1676b81d9216a03ee8d980fa866f11ec27788e723990cd625c8cf911bd0cc611a903903da42d40f782e500ca04a407d418588ea09a434b8173030a3a445d3418588ea05cc342847519e605cc8af818519e2106a0c2c475232241e40ec8269062a1a5c0b9834f035e079c0da82130472020c36c8335010e054c1988337030a426436a468599e616ac5cb84671d2201fc81c8ccc81f3051407c46798796403225cca3b14da29e44319111145111d62cb8d2c882302fc4d8438b92f2242c1958a92857327fc67c8a5484f31fa432487c30eee3e54530847519f211ac50341cb8916051c3c241739f0a05ca0cfc3250d3a19e42c7417384f224c413c819f02e601bc0e5838b14a20ae45a184b904ce0c9434e8ce70b7629ac5a6438b84f225e40b9819f04f2072c208821500de1fa413386490f861f043e587771e861acc342838b0d961a7466385bb0bba1a545c7881f103a19e2365cafb064e2b82359caed1032206c3ee8b72882301bc52d826708223d02248c3170b9510463e187cb0eee1a141c58a6d149a0c9e34a84108397072c7e387cb0d260c9a0e5c697127223bc0e5432799e611448c88327214a0594294817712d1067e3e281730d96067c3ea8d4b153a0c9434e8f3f1472163c2dd87cd02ca13cc866869f1ffe094c22a89690d2a14da0cfc7c50d96067c0b987d50d66352c08582db137209f4187836b1f26055c6b980c3153a0c9434e8f3f1472163c22687c30f9a1ddc34f8353048a028c714899f0922206c35646b38f8a067c36582db00de1aca365c9a3033d1ace1a68a2b1dad067e3e286b302e6158c03787e90f66352c4c586490f9a1a7c3e0872f1e8633e413788c90fea247c0cf869d19b6331c7ff8f97089a1b2a3cfc90b130a247a359c7c500de05cc3f4879f0d662fe4753898a8d67) (ReplayFast.packedGroup 6 0x3401d8d37129e0e6c1a482e70cde004c0378f3b035e06d40ce8267042a0f5c32182e503ce042c03380c322ea13740688145029a00cc0078027012a04dc2028e16801f09346c38d831aea35fc3b782ab001d00ce0a68097029600cc02e84051c46108c7124033849a36746cd8d770066108c155807d001f003c363414d829a37046e48d69154210120a6c14b1b8634bc6b54145829a05141218aa104ba06b438e8d7d214e1cca0a2ce9b1b26051474c41ad86a21d0a0a6cdc71b9e052e1a88aa10e8504de12090bc81a3004c0378f3b1a6e085401d83d701a204da0a2c42300b903460378013030a00ec69b8267042a0f5c0a2859101a105160a289e11b52366401991c6828b375437d8d6c826f37443668d9681f334dc01d84610026099c006861300de190c2ee84551ba6196c34481370f66343c0da8f3d01a63cec22180a91f3e0b9405b81f30c820fdc3a940679e7a0f0c1cd80f88027003401d83371a6e099c009912500ce1f540a281b30a761f720a2cd370076004c892826700ce1f54679806f0c8634540d64067807634dc009912504ce003403381b3159609f40dc8bdf047a0824011853b078e0e6c1fd40679a6e099c00985df0b76178c331803b224a33cc5388f85001a01bc3218067036a06bc79e80a90b961fa4069828b028a39e418d82750c922a4c3e685210d3e09e2069cf3d0152037c011839b0fc102a6069844280cf4414684858110ad004e69b803b0152004c033831504ce1e843d9821280270c5c009406780de02a469b8f85069a00ec538800d0c86019c0da8d15035e3cf43ea866b002a110c069817b01be456c86080b50832058c0a6851a81a746648d9406784ce06b4882845303a216048c980830a76019c17281f4815300ec69b8267001a0c4406990790f42275c19d87b30dba02a48a7823d0c1a020c023916f0785034e69b831104ce003406981b304fa06e483a40d380de00ec0068d3704ce0c443d9826d036a343c054815302ba058407880d305fe327c18d8f3d1f0a190c1728a7104ce0a8422a8fc302950a862dd8a932051052e0ce85cb0fd219243e6869f0296148413cc3550969052e3f4814b0b1d034e79e8cd701a646cc64c83c709a102a60da8f3d062205144a78c99078e0e6c1c2841b015243e4407426d84ce01bc3218d09047a4414172808322de019c2c0847483970f2458441838f2e143a009c267036608f456586150fba40e48de83f50b120a8c00985d30861051e30f861b14e504de8828f3b0469009671e8ed51b3e3b647288e0509921cb2006cd370076099c006868909b2009418a813386861e843d990a5081e084a012c06f1a6e00ec0068f850d12136401280a784ce0c5c0a38aca804b34dc133803b001a1a2426c8f8500de190c012819d00c3441479d913b03a9009603786ef00c2237a006cd3704ce00ec16c8025026611842ef85bb09b21994330865b14e205ec1eb8137159606cc2e883f9047a158c109807f04fa42e40708e79016a007c05980b9028a45443b08e7f06362a4c2908e711c36393c7368e4b1cca10f41e080a7001904de69b826700760b64012813308c2177c26c8665026e060c2e8413781c601bc32182e51a6e099c2ef85bb007629c40bd81ad033a04dc03786f3152506b681d910483070094071806f007634dc16c864305ca099c09984610bbe16ec26c866314e205ec0d6819d035e06d40c18136835b0094037803b1a6e0b6432182e504ce04cc23085df0b761364332866314e2441411e81d100fe40a40c1c46115261adc18d84f3028a03c45ec8022828f3cec0d9878e826734dc13381830266185418b8acb036646f40a341339a6e09b409941839a6e099c188813304fa06cc0a3c71f054504ce01d8d3714e205ec321826700de0b940718d09033a04cc09bc2b90a422ac46f741338c3204cc2ac85af1fda04da099cbf901a3200446f4025807634dc538864305b2099c037806b22aa051c18881cb0f6600942e881d50bbe11548828451033a1acc13981330dde034423c896082671a1467c86ef1435009669b814704ce0c440e587b3007629c4035915505b213c4012819d036a04cc2dd806f035a1adc27980f1030605243f3418380de1fa432487c11e860a841598559099504ce012803b1a6e051c18884f104ce072c538806b22aa177c22a8133033a01bc0c181ad84f215641b641338a960f1c61485850b1244b42ff81d91cf204cc4ea4183833a0c4420c894f04e6051418d858f0dce018667c844e804b00ec69b82d9028e0c442788267039601ac08581ef047a020c023801b004a10640308581224101862b1806f0fd219243e187c10e5e12dc69b826708aa07bc0de803b042a0f5c0c18061035909ce0a482290842183473c41ad9d0e39ec6c78245217901861eb85590b32194436080611b21060e037855b0b321e8c2f981ad035609cc0c187b708d208a41d88aeb15cd0ec67cb844e8453052420941cb9a6e099c01d84610bbe174469b803b09b2198c2308147062201ac8aa81cb076206d414483091cf208a40788434876300ec230806b1a6e099c2ef81ef0b023ec21ccc5d11ba5051e01d8d37028e0b6413387c51a6e09b622985bb04da2a4c25b426d80de1bca0a3c6d1007601ac230919f0da200ec03581cb1a6e099c26c86650fba067423085df0b76198c03787e922aa)) (q (ReplayFast.packedGroup 6 0x25600681850c8a1f0439781b311322d148cd8aa72172030c5388094812f11ac30f8096806f00dc69b40cb8212055c0ae80bb003a453a01bc27900ba0cc4006803704f201741c5828f042a06cc1338acb1e763a547568ed102fe09040e287070be616bc0d4403788a600dc030827900ba032c006811908d63cfc3e1861f029a059c13b918d188e150445741678b5e21c20a6cf3f0f861ddc2d7899f018616cc85c81b31095046614b846122a6226c34484d91365032e0768279051e00dc1eb800d1dd638c40ab815d218605440a680cb03d23b4204bc543188e0edc2ba82a918b902367098dbb022639ca01bc8eb04fe003403089d30c8a1f0c3bb83c1006e0e1c2d78aed1f2a2b9a01bc643001a3c3477582e513a619143e4867f089e0afc14782150366099c5658e951da23cec01b825b1d5a1c740e08b3280c3018447c840500c301840468d3280c325d404682bf04fe0614111808d12b60f5c00686450f9a1a7c3e586eb00c2472c1ab83550646469c00680ed22c2046401485b721790186046895b234e018400680ed1c6102360b38643001a09fc111843d081e02341728957012e05ec1508e54812f025c41c41678b5e103a046c31703662f7c0848167086216bc43f80ed011a05ec1508e1a82cf06cc18b81850c8a1f2433f844f08a611742d7883917be042432287cb0dd603b40b3817b054238720b3c0ed07ae236c70f80c322c2045c0b3802b0fea269222ec5430b7e0ee42b844538b5e255a227c5430b8215ca207c44f0c860b941118a71081d113e18b81b317be04242278881011a05ec8e58e1a889f06cc4ad808d239633741d6c00d107a0eb4487443d84fe10d64bd85af12e510ce79e82090e2d10c62d78aec84470034111864305ca3baa207c17b2396394a1e8cfa30e5e248c41e897b12b603b41db84b1095e04dc27985e906360c9464389830b760f42111c223049b09340bd800d0b5e0a84739424d82f600348e58e72844709341c5824d1a66088a1e8c68b08b9088e13f8185001a19143e0872f124620f44ad8975233616d44878223127d093632183d105ca09340bd82b31ca509361268512880b16bc47a424d8c2613ac34a87a711f6099c13f8185001a19143e0872f049a16bc41c8957123e466c485424d8d2a003432287c10e5e1f2433f897512b625ec12683b70b6a224c8ca84631a450f4613f8330878316bc580408d862e184c34a84eb0f4e416c1a6808c876316bc8e5437d87a20df41df43ad91da45820a2c60d02890d161a28944820f17f408343978cae3eba1c6c62323750ae632f82b8870b125c2c3425989d2096217ec2fd221d08ee23f8fd883f7197c0fd823a8013015c004436d816211ca1a4c09f1ff50b9e31590e485b3028c8a442b98cca1efa159d1cb0b5e0a8648f883902d225a213fc05d04f3190c172826d801a3baa126c95b1246466c48742498d2a1e9a0dcc04b0e4906b6061811a82f301fc8b44095801a2d3c529889902d24582038c8f912b6260c78b896c80bb34dc2488d3702f206cc04a90b913ae09f432c8317042a1854006805d04ce3e147a5823d02f601fc07080b5016632cc7228e731c623b4418d8e7900e2148405180531e623d242269082834f006c03f804b1679017669b81790366025485c827d062e2f7c06e800f1932017447381c882f334dc13380951a6e06cc85c83170e3d025669b8f8d02f234dc0d3809503660c5c12640959a6e069c0d6817903660c5c1248095054645e40dc4095812a09b20d3cd37034e09d64c7827f0371069e69b81ad034e18ec1e48f630373084c56541a79f0a06e469b915d036608541478563001a0d345659039034d06e60d681791a6e06cc18b86150372195431a827505460ddc02583ac84eb06cc18b8615237a09d465a83c70f2a0eb213ac1dd1fe106e669b915d02f2081c0848acb207206e2126c711131e09b400d8724834f3ab47808e951e1a05fc1268037034e323c0a0426d862e18548de8903170509561c7838d111906b669b8317036606b20bccd37062e06cc0bc81ac849306cc81c81dd049106e61a6800d1c623ab478082ab145616bc51f8a2d150106b613387dd0d9208f20bcc3371a6e06cc18b8acb04ce40e43c7416382a63eea054c0a91181053673983511e01052e0e48fad0549051613f81c9059a2e0a065ce451c2639cc0658dba826f03b46078bb8826728041b540f9968a03b444c40d388fe4002068c1f7033502a61d1839b03923cf4652409780c2400a02ec1d100b902561e38cb480fb199411a40678b7a1a72030c10921821204652405d8412066a007c00f1e7900ee2358552802b187c32487c30eee1fd43f9894912ae00542358f95019203146a985490a8e0e5a019c31504ca05e200ac949133e255a009c8b510c60c9443f400f84122462006cd37001e0c5c009800d00de005432a86890db2029a00ac06f007634dc009800f04ce0954053400f9a6e004c133800f0bc644d42ef400f807634dc0098461001e0c5413381330ee5003e01d84611a6e29c41338013001a184c037864301f201840da81af1e7a003c32f866b002a034c22180a91f3e02cc05a817b016e190433d867d02c5003e0068d370c8601bc01d801304ce118407c8061036a06bc79e8d150ba6343c83e8f3b0ba2084c20d86d50f0e253c1cd800f03e601ac06f83c2801f) (q (ReplayFast.packedGroup 6 0x18040128691072900964d18087053e181c12d86151e96009482080da804b0a7c14086010c1a0d340ab815102be0424806801509a62c3c0124087810e03e407e86db13460d3447d8015161e3bcc6d683e91e01034632b84e4810f096c04388d7053d021e12d84eb13460d3406a80dd01a60efc06883a906ea021c50e8277802a0d34131cb0f1dad034e30680d281a30e74068425b84c6096c13b827d026509de4d180150db60d3476b8a2f2051096e4d1817b0db609dc152829f029a06dc306860105022e0c1b9900d01b6042412d427781ba035413c81b11f5a3cf413b427981ba0a743068b8304ef239c4d840db802a036a131c1ad20d109761e784c084b706b4194422382ae057418240db81b622e2101d0e7170905c628d817083af0e6c1e283fc839b060c4ce41c58b6a2cc20b8c1b91dd1041e083817081270f1c867837f0c82024c30741b9968245b45c584f516f506b653d806d007a0a920d4c75d097d067e67d8b94830b3d5c2f74093810e0d8c13181d7012505d634b81cc82df05bc6f141718ef6280c0114119823205c41f283e71b7505c66dc83e91e5905be1f08dde82cf3cf4843414d91860f0a0a2c1df196904fe09f85670ad23b8a09fce9d0aca3a8a09bce731b76044471841199e1a3c241f58db281fb012c1d540fb884e106207cc01f00360382079c7250549036e2d98850815f148c05740d1828a4002057cda71dce0f8477040978b5e29da033c0671db501c614e829f00923d92033cda507ba3b7a030c1b9054901764d68c99148100ee30e8de8806f099c0e980fb0479005600a88f9080a005600a8d3b006e00ec04b803b042a005401b810b00c20174033861f001a191c3e0872f0f861cec4ba894d121e09dc18e8cd91df241ec2a882af015e080c53480f280c3005401d80f90c3e00dc0068b0300ba2a440308ae90aa2191457787c30f821cec7a1807115ee13a42418119161a0cac86981390f7a19da038c77711e5018657e84ef01fa2bbc7a087c11e8604648dc8b0c80bb036c01dc01501f200dc491805d00c201744ba894d0c3e003432387c311c6424c13785570f6e00ec236895b0a12258a030c61f001a248c32387cd0d3e1f0c39d88e3212625b409b861f001a248c32387c31fae238c4ba894d04de3f6c062909303421fec3e0872f218e00d408585570aa600ec237895b0b421b2c37086a113050176471826f001a187c7ed80c309de1f1c32387c10e5e1f0c39d9093033a25d40308ca521d211a4304860d02e20e94644805d12f6243c0e880d11df1018630f800d0c8e1f043e186130f9a1a7c7a1873b212625b40388061026f243c18e8ef919ba0d4c0b586de81f32d2c00acd33026e003401b8015085a2364085813f01fa03e42d78a2b0f3e25e207cc61f0c8e1f0c3449157153216bc4b0890b08da03e209fc4470c3e191c3e6869f0f861cec2d7890b09aa067484988de826f00dc47e800d002a236410a861f0c8e1f0439785af0d96237c30f826f218e1fd40cf897881fb13bc8d240d788f6421a04bc2db01ae181c4c74015812e005446c80371a6623f430f800d0c8e1f0c2d7894912ae11ac48580f98c3e3eac2d2918c81b723f401b4097802a00dc0338d3280d7117c27686952235005646c8037002a187c00686470f9a1a7c3e08f430b5e10b434a8463141205d44bc401593ce01ac30f88d9001a191c3e08fa31e861f2433f85af0b6225244b48957002a3c5c04b82ee80d701ac208806b006e236430984eb0492187c00686470f863f5c2d780db01f204fc4ef853d02ca337207ccfb3125e354a06dc5b10b5e187c00686470f823d0c2cf85a518b23eac5638175153d01ae699806b11b216bc4ab842d0b5e003447d88df09de099c30f86470f821cbc7a187c31fae09bc8498fb3033a030c06d8311047a110c03f805c81b716bc4b485af1e2e05bc2d789731216150c64385a31f5501ae46c800d006e042c1eb806b066e26c410a82670c3e36ec768809f0df21afc355825d0646090407e837881af185418b87110366099c7a580d720e9019e06d82db0e21017679e860d086608240de8cd30fd500de01b88f9080a00de01b805d1a7500de006861f00ba19143e6869f0f823d0c3e1873b006e111c03382790c2a06cc26a80f90d2a2d2c7a58463141214c207cc00d0c3e19143e6869f2396336c1aa831b226e260a033c92300bb34dc07c805d0b5e236409b897300ce25e209bc0f900ba04dc19840f98b5e3cfc3e18fd701f212345fc8fb311bd04de13386890dee029a07cc0f91531046632a868920c103e613c8d3700ba0cc402e80370e42029a065c6010b2a0f145c1409597f23eca030c6890f4d00de01b88f91a6e09e40d9831700ba061401b8061001a19143e187cd0e761ddc34f8923012a032c07c8b1d16e60e3c26a849511da2aba07cc061006e09e402e8095019600340c286450f861ddc07c8887189e22c207cc03704f2017404a81b3001a061432289230f821cbc8cd893507a2472c1d640cb801a061432287c11f461cbc3e4867f16a622645a28b1516b203e41db9195026e12c42dd8671063613cc2d68b5e812b018401b827900ba248c04a800d030a19143e586eb0f8606cc18b8267159629c479d81ef1d5a01640658e3105520aac780811905fa22845b582a302d206b208cc46b01da1edc45b853f1161) (ReplayFast.packedGroup 6 0xb3c1a082988673445c70441758cd605d2198c66315850c5e0378f4886072d94011878b1986019217ec31506b6343a13bc4f904ed0bbe5c083c5236508e617e823880cb0a1c0324299867e0a62176c5bd11c5033623180cc85bb18f482642db9b7e169c10e8dfa8597456c8d742bfa2b608ea14cc26b05320e647dd4143847208f40c58142853b0e3c14e42bb8b7615c2151c28701660a8a15cc44b1a8d0a761db86271f2a1dd43bc84f30cfe0a7422c42af88d6189c2e642ab8d06124a154c367206e10da152cab721e90a8e0e98d40853f0a14819429d8b764652032c487170d013e032804e8533026c0a88ce4809f01fc06c83a5009d0a5e0998dd88503369c0998dda84f309e400a427f8a7e321a13cc00d001e16bc13c8403119a09fc27788e31d22184c7bc8a811b622b3c323909318aa1f0c06185570f8e46345bc915f08e22e2213fc8cd11c609fc13c8983067a25342f290c51fd509fe32587c311c609e44c187771fae243c4a690e10abe3e548be895a84f316bc00788f9080623344718f7d0f861cec7eb90931f6606742d581f721f6243c7488feb0676431213bc4fb12a509d68b78c2684c71cc47eb855b1a310976228878c84b7110c03c83bf21aa037a111c9fb1f6629420dfc2d3037d07f600f876283e319ac15c41d788fe239a0e6c05306d9072630987ee8373188c60c41b79fa6349423c41b38b762f120d8c47b0f5105be275807302dd06b62389080833f0b4c775414d88f61f1c03c814c82df1f3c87f847b029b456c22080de82870ce4109413385761cda067c0a9019e0edc38140d18d320342083c3d907f623ea044c377010f063c3af40258c161d92007c025061e09f4007915d01121d22007c107001d00960438025020e295c00741079f0a0092023c047184d021e01282cb001e268c25086890b9e20aa012c0251f9a0094372800e804b0094043915d061e1d240d8827d02dd00960128107001d021e099800f22ba021a099c13304ea021a099c0250596041e043868909b20cc2043c08709c5034e3c084ae814f076c15e4025814e041c0128fcd01a5041e37280d3814e021c59d81b3062e034a053c1070596029a083c2dd010e2cea07cc70b06ee153a074c02319a202cc25e40978b4e37d2044c1b102dd021e044808700de3baa043c9a305960052007c9a3010e003c01282dd0125021e04b89a3001e0d3401282db05ba1854044808703660c5c133823d14e21b241768f4b17b5025e4d1802505ba003c00a8b0f05b603a404b8b9901f207dc56581fc812f268c01282dd002a067c07489a3004a0b740078015161e0b6c0838087159607dc00a883f02d20d543a6873b21f6025a083c9a3004a0b740078015158903a64d1802505ba03a207ccad1117a2a0c0b487391df10386492816912dd003e4d18015004a0b7400780e1166a2d42070c015166a2e72007c087029a06cc85c80e10392003c13e8659004a0b7430a80f90e42041c0a140f9810e003c19840e1810e06cc85c830f04ce08f4021814d001e09f432c802505b60b7430a80f913d203842a78305016e19042e881ad04b9041e3208bfe81e713ac88d400f9346009416e827d061e196416d8615020e021c0d9826714e2053485c823d008606b40db80f3001e39fc0f783370a7503ce0bd8015044603e44f480e101e602e473c915106e206e409983b11ce106de187827d044618ec1e48cd11cf2130a0d6c5df08c245ba083c27d0cb2009416d8615020e021c0d98267029a464c85c86c9008607bc2bf8e7f0af2003c3bf41079346005401282db061e09f4111865905ba185404381b304ce053485c8455047a177c12486c90086136c85181ef1cf209cc08381b901e63cc47498f0b0aba04ca0b7c20d0295021e01282dd010d0536104827d061103a600a80e88267297c5c8813311662c140b481cc81e705ec29080f31c35052e18181591ef504ce5828a77064a2e8204bc09714fd03ce5bd88bd01da2a0a06ec4430f8e17fc7f340db82de35ba034c0691b520f8c778406987d20f6c6d5402593460094187834d00d219947b040d581aa0cac1928a8681ab288c1908a34815302a44cd40cb8c4a19d48d087da815328dc1958a251511009601280a911fa12e2054c2751a6d024e00a8b0e810f02242714071802a138a012c087004a09f44c78132804b009424f80708113268c00a4071934609da034c01504c501868a88370804b01840db81b3010e009413e89f8804b268c012834d10ba3b5a012c0610366268c1a681b702f6021c012806921c607940ed88cf169223aa034c07109c2032c0844061810e0094152829d07f2018407980690c16268c1b5834d02f607d40f881d501124304871885d1d0a3bcc72c8f010aba0a82044c3c90eaa175c1fd4087804a021c0d881b701123cf40544089810e06cc25c8025010e268c0d881b3036e1b6c04481e501260a7c06a8f3d01b9035604381b3004a06c40db86db01120794049829f01aa052c23d872107360f1470c900d0bfa106c6b840938c1a0a640a6844307ee3322044c0db053e18540e48f3d11ce0e6c0eb808901260ff206ec34d03920e6c70c83bf0a36198c7b08015161e06e477f40db853219e40a64087804a0a7430686b5010e034e1338d08810f009414e860d0d6a26c2012c1ad004a09f44c784b8804b41a412d8087053e))))) (q (q (q (ReplayFast.packedGroup 6 0x7f42bb845481ef11ec1df865d020a184c19780f6829b1d4c05cc6630975019600b80650c7e121c082815b0979005e00780170172038c1cf840281c3038441f401781720414143801f002e007431f800f01c61264074814d03a60c4a05cc2d3050e0414405801f002e007431f816101d100c614c8030812f0e5460a8c170cd900c601881e11f7600c40f087b0806305c40ea8315061a3d3405c81df03c2003c0ed8991069e00640be806d20ee19940c68dbf012e37e47008dfd1c1600c404c871d0d4a06ac2ae85e307ee381a0c6c66b072a0954203417183a202e4335818d03c2003c0b8418d880e010448e417193220e5470440b983be0784007803d031a02e419887f10d2e0da432f81f101420de41c2825f03aa39fc3da416384da05c205cc03d001e058c05c80de82c7077c0b1866b03e20efc12ac25f0e11058e0f08162831b00f40078f88831706340c58308846f129441484fb04a908b6203803d014101c605e80710c1d04662f79009023103ce42f8be6819b0b2c1e640bf817e0c540bd80cd194a11fc240894e819b03cc05f86f1062a05ec11684650cca197c33590610092037c05080cd21a908b6332866b0cbe418405f804901420c5407986f102f629c4332866b0cbe41848ad841d1ed6391a079c0bf062a05ec5f18665045a178a05fc31502f6053c05f850b193d02fe05f829b0cca197c3359061014200641888213225502fe14d8311062a05ec0798465017e099c385823681e70c540bd866501e50a6e18a817b0536199432f831502aa05ec3359061057e107414f84db0a650a7e18a875b02f50a6e8b787830fc50a36188834702b63302145c2e912110a260078a1284ab13d44b342498d1e332a106c1870a7504b600782e481cf04b443840a18782101a034c82d00d202843488c4b10920dbc42683d30b260edc69c8ee110b63f3417080e70d0e214a073c845108621243138325041a118c42340a189da211a034c06909d60a24147825b0bfe3122034c691051e20b41ab8289074e3f34133917f1896178c034866b06de0f4c62886c922d201b2034cc4b074e20b412a86110492028442e834d1dea039c1af806907a615f4146428984ce0c9a09fc29b1b6d042619e813e8177042420c4071817601c2139c2d3053d06a624281a8845326bc2f68fd4841b1ed41fc85e283330b3c89441978a860aba0a2cd43130d04fe7338e6107ba3632096c5af10e50426002841c81e31a3460240e78bae119429d806d14f600648c940a18d2a038c28880a10ea214dc0bb801505ca0ce2038c2b5021101863108c10800b0014274866504e6003c14580050cca1a3c34b841500e203c400c910d00c23c12040c13f0c2d01c6002866501e210548868161197d01861418070800b01842748005010205246988228810313a40b0814908410016030865709d2065c20a80f109ae0204002801902c20a22040c0f10c020584185400589d2018432b819701e2135c0738bf70cda1054145808102aa058428a834506160a2400a860b000a066409683a10082325c1e681dd0c9e0ae2096c515033200540af84e9087241dc7fc91430c16325c1e681dd028a193c09683291111066623083cd0bae44b2002c0150e1210a40028fb709c500167d482e50009039e33485f91ef502061c1865709d2065c078838105162fdc30782831f5201c2030c4e90102039c03041978c2a301a073c65705f6135c336861501e10186040841509d2018428b828b010213a420a8061070208340cb80190322195c07385db02c239e40af91ad0cd2444c55b80150c5e138a073c28b010213a420a8061070208340cb80190cae118421281611cf214548d68669079a2adc073862f0c7a01c2073c20d0332065c00e80190322174407385dc80c3195c03080f10bee301a073c6571cf20e040aa816102be1454334830f0c1e0af41df80e6857b0af47b08c2d03d20bda15ec641057a07a416982f798a230e4416408189d2195c202866d05f20bdc17d878508fa12240408c73086e118420783aa810313a414584050cae19b417d82f705f20204207c019229d101627485f704510a2e274831104e6101418884e90cae103c145866c881f0c442fc8e788517099c1458415129e01f6188823d00fa01fc4f8428b880a0c441458e78880b1014274831104e5101600780f087f7008400d81ba87f3094c2dd8c1087cb0c8418b43db864a30421e8c4ed08050f2608f8a308183056c060802285b31b3c16c8718878f467428d43c5898a3d421e0c0e301be02e41df43b1801e037a1bbc59906ee166a017c6bb211a00ba1b0cc21183e19b20a1c14306c10eb60378c56828b16140a285d707b1043e0878132863b00545858a7f063a2b320c0c28303010e661678994872b2fe413c9116830b061408c437f89f61b5c6a340c18c12182c06042db801e335204bc2db012d0de600c90dc86ef01bc13c4375943e00848a5437186e2362c1f08e6c86e3398c63a8d8486db131428d436b80462d9480543638c4a0ab480d8fbe86b73f5c3bb82930bda349a1abc2e1232100167618ed71d6a37640028e3e857302bc49b428985120c2a101c8371066210415c8830808f013402341838406060c5ba433d867a0f6c1f48d84851b0a341e64011a07a40942548449002231ea101c18304050cfe8bd8c50867b39741f18d828533) (ReplayFast.packedGroup 6 0x3a5c10d910b1d810106224844d1e3a3bb42228f2b069e023c048821507ae0fc4787802d00be1ae481780410166047c8798de7027e3a5c10e8ed3001e077475785d918c60a9c8bb4041889a111479582151c2a010401fc03f1bce00bc02dc1511ce90106226808f07ae112478e83f11e1e00b402f86bf0c0a3ccc02c8e970aba010476982170b321674760856300de290a020c253089a3a5c70a808f07ae112478e83f11e1e00b402f86b9205e11147958eed069e024400781dd1d5e05fc6318141054e18a42b183db1536433c1e180ff00823102025c047089a38ca023c059088a0854023804b00e6389c716804580b6388410c82171b8a387c01fc045007d01ce0258047088a01cc766815d1df60d44040c1511cd101ce10a90a100e6375c76890db001a3b241f485b721e101ce2248445009a085411090a121b6134c6f28ddd001a0fa43b886bf0c0a166c2b1806588c20eba02ec0771b9a086475c8e190ee21ae407a805d0bce02cc1e4405d898a116c0ab8e3a80b73e447cc404d842a3c54765804d1bbe087410c8e891f223aea026c2152141012e023843f1c5e3b3c0a88e6d06a2057477e40498ac60dda023c5d7087e38bc796834f0bae10fc77284f302a214d4736804700de085400781e305a60b54746883f02d205140d18b90808f10fc2eb84491e3211147918ee5011e13cc0f18e8d00560dec2ea86bd02ba055c0968efd1c860894085811f1d7e016c70882eb0d7203d4127402f805e1432021d11700de0e52020c687025900fe2148084800f0ed4003403180620c3419d8fba806301047c2826b02ea010c8c8849b0d2e042c2f1803103da401c01f83fb1f9211941fa81bb083200747b181cb0bfe0f1c20681628063010c085803080870104135810b03ea07cc09888090afe15e40218fbb013619a40a89041016e36da021c15d02a6438a020c26b0d2e1774020868106821742020c26b0216010c1a7826b0936464410780471f92440c02081db1d3e01241a18fbb0e120fd477585691dbd01260ed826b0d2e178c1fa85d10101011e0858a7b021609ac021c03103d901064be800d1d8a376c75b8bcf047e02644d089cf0e3a1c6c0ff90ad211a050474f81db038e3a0201bc82505d2039a012c28b1425007e0c58022803711ec31f8083003600dc00b801f009a009430180ab0a01009600d8613010600dc00b801f0c7e11ec0c78089065e04144e3401f8ea61ff432e804917da010c23d814d065d005e00b8037003602e4041863f08f6184c00f802517da021c0448911001e460415f83bd04ce0cd2012c00f02de05ec02081e7065a009403780e0808329ec098401f802e268c00f865b0732054c0cc401f806e006c041863f08f6184c5f680892302007a012cd0503ce0ada00fc01b088e11ec1de8c6b0cc6010200bc01b036a020c00f8047004a005c06b40258106007c5f6863f0096074c08282c702b20092025c01f0106040a023c47b0106184c00f89ad075200dc00d804707620a8c0f180f6808f11ec0418613003e26b41d487fc80830b3c1328d150285007e00d847b0cba359c0208047003e012c09881d9008242d4023404b83b62c22023c6030c7e413c0b080ef0af501061e5904f02c211ec00d865d1ace180c041863f0a0206bc074403781062e04880803700820f2c02e8b8108f6184c2c1875680832e043098073079e19743b5401b8036011c0208037806e09cc1774047808e006c08080830c7e111c23d86130ffa0efc06c865d21ea06a455b91b28083011c00d8b810202020c23d870b21aa0dcc8d98023079e07240208f4f02a604ba023c01b020211ec39080d70e1a0e940b6401b803600dc23d8047077e01e40554047803600dc041865d17da172c021c00f230100de39080830c7e111c23d86130f8e05c43fe83590cba0e8c0328103014d006e00d8447006d006e00d844708f6184c31f8047008608ec0418bed0a9e2adc6894047808611ec00d82cd088e05f200dc0430f9e11ec02383bd0cba23ec233801a808f020c223870b0096196402381b0809718fc30980f917d9006e041863f088e11ec3098bed01f2006c3ae80a68037020c5f6863f088e11ec30983d900da006c05340438086064c041818d17da111c0d3804b010606345f681930a9a28320d3c0370a9d064e041818d009618fc30981a8831b012c0b6847b0cba0efa0b6c0830c7e11ec25f8bb706e60f3c00b805d82c2413a00bc47b0c26005c02e404b82da012c055417d8cb206c20b6ce19029a100c27781a6829b04141d840b9810618fc23d861301720534080918905ae0b0c32d819302d9053605c87c708f601e40a680ab801e005c06f40a78a9e021c00c82a48107020c05582850506111c0be818d0202035c16990bf041a09d405381e5047106c6133806d0fb906360be827b050e0a1414180df031a100a0bec7fd010705f414282870362008c1ce808283630a141418447184e099c3e9417d850a0a0c223804681570a0c14280ab02fa0636223847b00fe0b340248c2682fb006c223804703621ff424e82748157181c223861302fa24040c680ab02f50636303844702fa1b6414182cf221e0bf4894417d850e09ec0be87cf0a5a440406f417d8d2e198c142816d02f5029e0f380a68087010c223916882e30e6c3fe40f7820a0a1c23d863f215e0efc32e8bed01ee)) (q (ReplayFast.packedGroup 6 0x15a468f40418bf200fc00480210be2057c1638048807f0584004402f82b60022010c00902b600bc5d6802100862efc00485f10bf219a43308e7902c2057c0aa8bc717620d9401f82c1039e0764109804117690086021802f177e00247c2802106962f0c0e781d902aa056c5e38bb517622eb437a804184022eea010c6130076010c0178bbf002203dc23086690c22075479d8019004206241028bbb083208d45da8bcb17a2021410b8ba5084626d2017c613002203dc23080430cd2184430a802f00a200ec02d8f8503aa3cec4be8019031208d40428041132e26ec4da89cb131a09bc1c880b280b7014401485f10cc217dc05b4051805e012600480430bf219a43308e7902aa05841b28d17007f1844049402f808619840e985dd0ba2184c01d800902c217c42fc861102be055416082d3107e30ec0888c7c80532f5c00880f707e2010c0048d2919d235643b886bf02c21aac68b86cf02aa31f2008cbd70012010c3098011005233a469483a707760dcc3b3841f180203f46af8c3b183a03e4651402980f623ea008cd35005223ea004cbd7001223ec0088d3500530f8c6ac4011801223ec5eb809700122f5c07b8613074e10bc1b990d901fa300460e802f223231f2004c011007e03dc23083d717ae014402186130c2a35546748d171a6a027c121844900b61ae41fe820722e2017c004809b021600a42548c7d01ca05446044011807e0f5c5eb815d02a630ec6aa8c7d1a6a044465380110d7100fe5eb80f707e200fc0248d291ab2010c0a9815919d2118433385f70876105c01685f1097a010c33085dd0ee21ae481e8c3b1aaa31f469f8c5b022211141628099054e0dd465d40499a2e03dc1f88d291ab2010c6748bd7005a03dc01f8d550cc217c422b85f7097a118423283d70cce184c30a809f04861dc437680830d7e08542228605009203c48678c9d081a15740c1403f808603dc1f88bd702ba00fc6768d2b1ac2346c3b886bf0d561b3c0a88c80807f03dc5eb80fb007e0544636403f81ee2f5c02180fb01d60f5c07f802d19d2027c12190bd007e020a07fc3f102a231c207dc3f11a52010c6748d590ee2057435f90d71a2d03e610e810e81ef010c3ce4041808601045f98be9042e2fba04bcd2900f70fa46ac40438c22184c30a80f7012e33f40f480f900f6038c0218c1c80f7199c33486610c2618546428bdd022601ea07ccd590c2220fc037826b0e01025e07b80f90be217e40a981510582025a07cc0f703ba18441ae812d0be217e40a88153058d03de13580f7002a003468140f78c22099c27140f38ab625da04bc6670cd2198430886130c2a038c04b407b81c60d8203ac03b0d0e2d5201dc0f9007603dc05587c30eee01ec079800f0d1216bc2da8d3711c625ec49f8d51107a136447d8f47053a0bd403a895a81f3102401dc949001e03dc05589750f8201ec4b988df1a6610b430d85431aa21a2426c8839027a23ec07c85bb007601d44ab40f9801e237c4b0846d21020a34485407b80f603da079c63901e603de070801481e718b466f40f187f603ca077cf291e62132472240e181c21444070817701de0384346853681df0f44070c26b01c203a600682df1dd5038634685e3001e1cfc13c8f85028e003432287c31fae25a43e586930f823e8c070864308a203bc29485ff0c6e059407880e901860e5407ac70d080503be228873f04f23e140a3868d12d23d4c27990ea81d300dc677802513b2282c7b98a0481c3145c69b84030d1a13a47bc85f121d50366292840a81af08dc414827712b902e631c834b0ed2115a039cc59198e1134192826f0d3e1a6c0ca835306aa34647cb80a300e502de28c8915220d02ce4e1819713a102ae037864a814f33dc3a2409b99ee0b6204cccf70691024667b8868801333dc004408f99ee1412044ccf70399021e67b9020810733dc4d2408199ee3dba039ccf7186901c667b81f880cb33dc554405d99ee1ab202dccf70d45013667b9072809733dc82e403185c200c2023c0c706b5011667884188083010410d821d198901066468219192100fe01f8041008a011c2eb844500963b340268e0f04c20202026c215009a3fe46f0404d842a087410c8e8b1f223af2025c449088a01340258d5919d233f410a8f872142436c600821d00ba3e44651404b8892111402684f300b61604025405b80ca134a025c37b009618340ab91508097134c2bb857d1f0e000c30784611ed9011e2268041008a13cc2228715042a42840238ec11bce086c10c8e971da6078c776404789e6113422484450e2a357478e82150322000c7c384d3009600140238bab0415012e1bd8f87153603ec0ab843a808f17fc0ab8d4f22a101162268e33088a38b40208059042a175c0228e26808300fc21f8e2f088a112421f821509e63c8c78c837b1566112421f8f19088a3c8c1bd844d1e5e3b9402c808f06ce433c0ae914b07ae158c2be85771dfa3aac20080410242047c7368e11005e378c2158ab880833524001815700e2390c153813b138a3afc7c88e8c807f10fc22680471e5e011c001844508921134048821500963cac7768f1d06f601041b38f75096601cc70a803f00060dec1d78f7506ce12cc0398e1500b605440ee815d1cea3b4c1a88f0280b73a5c2b18eaf02fe050481786b90a1a016a039cd5d042a02cc8798fc51bce) (ReplayFast.packedGroup 6 0xe94037841f042a23ec006800f02323bac6dd84db00123794099808d0e8e04da00ec005008601bc19b88fb083e042c16980af09b60a0200dc0050086006c19b8913210d006e00284ef066e010c00b83d300de23ec203803d18a1005623e8388801b0a640214005800a001c41c80411aa2001c4a4400581d200740038975000a00ec0038978800b00540068023000e00140188695085a247c231802f003e242a002c0ab0046001c00d842d12160014188828300d50076011803b000e2d5c40a804300662b9c01a8695009601bc30c8023042a0c5c1d687a50d5e113400e404b954a00bc5894035804600d400380430066099c57382d300de00ec5ab881511f6251c6b2807d00960c6c0c08aa4809701bc30c8023042a0c5c3d286af02d6012a019c03500860b4c0118265062a00cc4a3807d01663e7203ec007008601bc47d803b16ae359405587cb0d2620545a18ce70fae026c7614035804624e40118a71000e2b9c01d8b570c3220541eb810b128e00d405b8b4316a616c451084fb0b8a02947a940358076001c5ab8041006a2942035c7bb0711013603584028083003c00388de8063001c4b44023800e34b200dc42d1efa1f047a187c30e76001c00d891f230a0f941908c3312ae168c26782f309e619341c4401b9efa1f2c34987c30e763f5c003800f11be4064174819d0b5607dc389831b214a1e640b282d10fae2fe400d8956803f1a54053401d8146012a003cbb304f202ac3e18777003a23ec0118007000a0e247a38408800f008c4668279062201bc05587c305b6007c1c38561033a03c41ce86590db201f411a801d0b5e13bc00d88fb083e02b40268083000a0e240038031090202ac3e6869f06360bfc1aa8123056500c62778209074a0a0c8a780b51239001e593800715dd007e27788cd004609e401884ef119a008c13c82db01561f0c020819d0b1a030c11d880f19062cf4240807f003d01064668023062208f411a807f0412059a018c283062219640188227029500c60398438804716bc0188023003a0b6c147827901561f0c7eb88cd04b2243c4ad90e105d2111c00d819d01863fb413981790666153c04b40318b5e09e405587c305b63f5c01890e1121d00c6020801d04f2067447d88cd13060ccc09e803112f5010613c80ab0f861ddc00e88fb189e008c16d8fd700de233410a85af121e43844a687f9034201048af892280470b6c13c80ab0f863f5c3e083890046438406b85570181035e13c80ab0f861ddc00e88fb07123d1c46685af129a006c4ad40238b5e0b6c13c80ab0f8601bc06b80c30b1a067446687c90046006c1c4801d11f619fc7eb841f155e0a4c30e85eb000e0ccc5678ac901ca04f206bc8cd04f201bc05587c90046006c1c4801d11f619fc20f823b01ae16bc557861d000e0ccc5678ac9027a14fc072c3b70575035e466827900de02ac3e182db0046006c2778389003a23ec20f819d0b5e15845578387000e2cf45678233009900f601e8085833e01b2011c27901561f0c3bb801d11f60e247a385af154d007613c80ab0f860b6c00e80c30b1a06740728023119900760728279119a00740ce802384ce155200ec8cd01e601fc07282db04f202ac3e18fd70b5e438448782910cb20c4414180050bda020c06b863f0202021400e81730045035e1c48279050623341888337007602ac06b84cd1305035e19b803b01ad03ce07988cd0cc61362079c461119a449413c806f01561f0c16d846108720e1c2b0819d18be2332078c267119903964668a711f920cdc16d828f01c609e4037817b0b5e3fb48e58df2814f02ac3e6869f21be17841f240a5814e029473e40e1881a0e22068cc9f0711030630e81ac8097091402540078f823e8c7a187c30f123cd427f800704a23f72003c471071a3f440038f3681730a9c06a8596816f06fc059c04302a60404169915902aa1ee2056c69700bd027e155872a813316d444f4009801214ba04bc0090605024e004833e810b00240d4408380123d2a03dc0090f4d01ce004874080bf0024336405b8e7a2422028c62b056101360048c3c803b002400e903501823da2024c4e90711010e0218014806b01243e087cd1e861cbc5338cf9006a09bc30f90c70d3e336c34e83250b1e2e8c0398fff1f2e1134122856b0382028c02680891aa501267e3913c808734dc20180e104f2010c4d1893912f225a40288389062a457c070827917f225e47e387c31fae1ddc1118bbd00920e22028cfc70f823d0c23c825d1fa50126004865709d21eba021c27901c225e4021800d04f223d44ba826f1efa1f0c3e08f430806002439d86190d320c5401780d112160e245e291b7065643ec2d484c68087268c13c89891346038413c8a1b001a238c7be87c11e86010c509800904d60c5434b80e1143606dc2d88389072e27da021c9a3001a1a5c0708279143627641348be5005e276c0d989de80833df43e6869f0f823d0c18080ad1866437c1f2824b01461134855403f871e23ea018c5bb04fd00be00485388053003c01840218146012a008c11b008e1ba2004ccfd001200443088ca301e63562004c1e7001100460068d58801300bc00880210012010c2fc86690cc2184430980f708c200fc18280410076055405c836500522cd418e4029807e17c40208611005217d4010858b0c2600ec4be8d0d195e))) (q (q (ReplayFast.packedGroup 6 0x3ecc3e8810d0112414a090c53f064a09bc3128f77198e0d8c5d78af317aa06840d181a50fb2070c0518fd71f661d2c04490f6823f000c1fe41018202255205fc53f0156037c05f80dd08d61edc33940d58156212426c888e80b73bf46d6805b1ded025e04b80d5149d047627a8826817301fc01383d50e0a11fc1df4097812e02e2067c097019d01a604b90d0800b01a40024013812e004a054c0970151035604b80d48237025c150411991aa0012089c0970de504461088004821f45fc0024109812e28aa082c09710b9040e04b85208203025c86440ff9896001207eccbd000903ee8d8800481f3128c00240f79f960012079cfa9000903c6319800481d318c400240e58c5e0012070c0971605037e04b891a81bb025c36940db812e2b8a06cc097123d035e04b834c819b025c43c40c1812e21fa05fc09710f902f604b8882816f025c4d440b5812e2112059c097160d02be1b7800480db09042b4806d0dfd02b604b817a81571a3c00240a78db60012052c85b000902866168004813701fc013900906f9019e033800480b33f34002401180b2004204cc03f0ef901b6387806c812f26440024011818e0042041c083203e22b2041c4ff0105024e0248040811b3bcc77b80631b59021603f90c1017a110a041c4f9113901fe03f84ef136101fe00286631f521a1c31785d122fd01f6124800480cf468c12d4009802a0022027c46b0c46170a025c30f04fa052a014c26f0c4a0c7a013cd3d000900360068e631cde012c6c4400d801a016c0338d8c801b36140278e66800700141b78002801300d40704003801a000c19b80088007000c006c00d005201f4230807f010a009c65c808d010630b4417408d93221184178402780fe01f42308017001a07144c88017124e30b403e899108c20fdc00b8029001a114426d89b7002e14840bd821504ce362c4748dcb1c9e009c19186c4810b01fc03e83a308c21a3c65e8211002e00a40068959010a16d459640858d1e08444aa868f0422264448d832508a2003c61690c901b200d422180df016a0ecc068407f93221a3c1088029001a01fa041c4fb064a08a203fc01708a2003c616883900fe279450d8a13140a0c940dc407f810a255a03ec68f0422005c01482a7001a11440078c2d04be01f403f8083011a227c45a8013104a21fc455826f09f60d8c7bb8c13037a302a046c017011a279450d8a13140a0c9478b804301da0b9c3ed408d8c52005c137808512362da45ba832502d20c7c2b38306810b005c4bc896901da09bc84b8325123d020e4ac8b9b171a285c4578b0109f609bc076911480ff001c4ac801712fe25ac27d90d10a4e1e447a18cc7124100a67e68991005101f61708680805300340148c2d00fa1a3c108801708a201fc51d8a7914b6218c27d88d10f223d0c6ab8a7480ff00340148c2d00fa1a3c10880171eb21144003846102f616d45248a4f146a21840b4837f0aca399203eca6d000e11845254029801a3f34537801714fa1a3c108895909f611446168865005228f446887910f363d0c34f8d47239e3d7203bc0c300eb005401a8442801b119400182e300061a4465e800f09d6118c12d4003801a001c001406f87ae0e4a036c3d706ed01ae1f688fa80cf0f7c47d406387ba23ea02dc3e111f501661f388fa809f0fac47d404b87c623ea021c3b711f501062098388807b05241c4403b882a0e2201ac4e7071100ce32b8388806301d45ab402f821223ea011c11911f5007e0c288fa803b3ac475484c91c71006e04c888e8033016c50940178d0e001600285af0007000c4bb400d800625f2004c00317b5001e2c988fa800b2604001c003008601bc0cf4003801a0934201800509de000c23184f7000a100c00782bf001a000c031916b01760c62001c403008601bc7758003000a010c0da81af00de0a9c277800f03b2078c0f38007100e1d1c48e4007800a010c0378003066e23ec00b800703ce36ec6ad84ef001a003c0668c4d017e0022003c005000606bc0c34003800a13bc00e804300de0cdc00b800300ee0aa400c819f000d006600283370bde23ea003c00500320cdc0364003808601bc0018de5000a0cdc36480068007000c00280430032075c5b2801b001e0b4c0c38cff1bb236940e786d904561c5c0cd870d1f064212001c00509de007400d8043066e005c02c80030db2007c118800705a6091c0c3401f91f60aa406d4007800a13bc00e81d70036010c19b801711f60034003911b054205ec1e68370803b118c02184510156001c00e87cb0d26003415085290061007600c800503ae010c19b8017079a007426d838708a202ac3e4865300de23ec20f821502160b4c14b83ee803b00140eb833711f6010c277800f210e101c05085ff09020b4c1b5811d00cd00660028043066e005c47d84ef001e006402783a500fe01e411681fb0bfe1834049401b800a010c00e81d300360e941ce8b6500de003c00f802305ba00bc3a391130636054c019800d000e094c361813710fd00ce0e981ee805f00140218337003a074c27780dc8047007c0028043003a074c00d83a5073a2d94277821502160b4c0c3813503d608bc811401f800a010c00e801b074a0e7419b801709de01b409a9030803b001400d83a50cca196c021806f066e021400283370086005c1e98215003a001419b8043002e) (ReplayFast.packedGroup 6 0x1e0408b811517720144257809d0772019485388e5005600b404f829480270004314826f112e22d406087e50026227c0058f2718b2032c086846b0fb21f6c3ef81c11f4a3f5c354869f0a8a15b47d983550956032406280a30a06021a003c0070002333c0088017014222d4060800b18b21f647eb8094800f00040088ccf000e005606e800d0061001e667801104de005c063801500322dd405980ff12e21df40238793000d00666678011001a036200ac62904de11ac0768043181a034a008c0590a25003600588d2801300044a8400782d200443d640039062000605580f900020284001800f09d6006c29e806680070b24000c0f70002000c09480f48007000c000801901ee029c12f8c8308cd000e000812f015600942f140018142000404d801d004e002400b836d0036055c00a8007001a000c73b813701050076013800107a602840138009002e0db4000801b002a001c00683c5000639dc73584c91c6d001e0138009002e0db4000810100d2046c08e8043000e3c7a00ac0170002002400d8027002a00bc034800702350006013919f003e002400d807f01ee110c01380ab01e603c409983bf000604dc000807b078a005c86c86010cb2174400e814b1f2601cc092401d804e0db400d8dd3025a028400e8083183601a473b401f80fe03dc03c84430002007c02580a119c5007e055800100fe01ec32c82fb03223e4403981ee8013009c0108009219e007c1fe839b008a0ffa00fc021001200d407b801f02460efc2128e5e804303dc01a801b0002009c0118311005201040af80370072467c01081370142450201cc027219e119c6808106806f000401d80ba805300f40004023806a02ac000865900bd006e07b807f077e110c0908092803302ac0294001802e000200ac36d005e040408e8f1f1e22018c6de400180b2028400080150a3a02b200ac0230052009c01180010a3a00641b6807502660cdc06b80a10036005406085b50199005603f801500720efa00dc00101ae006c0b48e588037000400c80270a3a0db403a801b0142030c073800f006e1c8c7eb8f430e9a461408183548037008c01380010a3a00641b68075026602ac07c80b9066e035c06f80a912b20154050801a80ab25940b481311cb6395c2b48e488033008c00080d7004e0064085808500aa147c012896480ab008c014c3370051006600080d70032015c28f402580fe02ac1fb805c804702ac01380f301ca00940118053825e178a012c0ab01e6039404d807f0bfe0efc06b802700063c040678f1a8003044c000401981420412000c0d7004e006402d8053015e256400084eb01de14ac0128075080e0f140a78efb1dfe13247204025815e026c049802480a702bc029802700b6006406b895907a6000408c80550049000600780df121229645b78a1304e22da42fd800100c230c45ae810d0111014e013801900a62da42db807d137d016e0138019066e016c0358053165101ae03f80ab0242017607e83be8033006402dc0d700af02ac03f80f30bfe0efc02ac0031e010096053808c80330064077801901ae02bc0a880250242026c02d812b0fd9009603f80af004e0efc00a836d01721eaa00cc0530512014c06b828f004a00644b884ff1dfd006602980d100ea04e4061801880a702ac8334025804e0db4279828f12e2188c33b87d91fae01dc012403992ca049c097813107e601b2014c0970b6a042200cc51f0031008605c811e801716ec087805907160006000800f05d9000601c802900aa002c000853f04de171c2e48621064a04d43e880eb0042015c279874d0f6e11a4253813b01d212f2014c00b000209bc2e385c900723e5c13180288073000401c80070ac6009c06f804307a63c6a01cc0010b7a16ec07d85b501b5002e2db80018b7a0384000826f0c42014c2b5800b0fa200e4358805d1826129c013895680bb000402980390e4e3c9201cc6210b92171c00080550ad6070400587d10ade159c192826f0e9e1f6c1aa8353198e095c04080911ee21d642dc821f04420a4439487230ca6170c25380b100ba41b42838fbd00e2023c035846d08ee01bc01c808680170c940054053864a09bc7cb800b8e621a9c7eb874f1a8900062dd8001021e02da000c26f0b921884192813d00a60004005808b218e1b8c35381ab0e9e1a9487b8352827b16ec09f813d01d20c9413785c70b92188409a8f970fa215ac075802109e6015c3a687b708d212f209fc26f0b8e17242dd813e80432f540108c12827f0c94050810f10961ffc09a8bb8827b043c4e0413b8b6e16ec08788c4826b1a9c3a7805786aa00841a940298a7e09bc192862100520ab439a86a70cfe1d3c2ba835300ae0082036cea51e023a14763806d1ded049602c8a428243048403f8123888603de2ff80f682430e6c01380af07aa049409183f70241029e3b680a68267430c053413183c2029a094c129014d04ae09580a6825f07a4053412d83ba029a093c1e7014d049609380a68247029c04983370736049c5fe84650159024e01380af024a024c0114121815a03be0aa84de8127048424b8425000605540a780ef01250486053800f092e049c03f825a821b070c12280ca811314fc09081a1034a028c04481a304de1894010805500ae431c39a867f0ab615d2044c26f0c4a113427e8c590fb21f6c7eb87b70d4e)) (q (ReplayFast.packedGroup 3 0x5c0508841000e00340088ccf0027031c1378098801b001c00880a1199e00340018001002602ac088853f0c5209bc00b80a1002a02f405f804f14e21c8c68e80b4802b004c235853f0c520054235826f002e02ac05086fd0b9a214c1c884d9112900560058fa51fe9004e0558111002e028445180df00163ed40d185b501a9003600080ab0222001c00880170142333c00980c70032037c0068a190e561a0c0268c2f01c6040c05685591be5004e0008ccf0022002600b80dd001a0022003c0010022005c05580590142333c00381110026006c00c801480372dd400680de8033031c314826f08d603b460686e90e62) (q (ReplayFast.packedGroup 1 0x446678013002a002c003800d199e004401f85b70a7e18a40508005002e16bc42740178002333c13780170b9a11b40198203088e20bc02480a4802b) (ReplayFast.packedGroup 0 0x15e10d400780110142333c002800300020022002c007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31685 : (runProg 6 (evenMask 217) (s31685,get4 s31685 0) p31685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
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
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h78 h79 h84 h108 h114 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s31685 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4261,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1044,Z5382,Z1044,Z1044⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z6086 u44 44) u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2957 121),(R Z7118 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R Z4834 u117 117),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R u121 Z1271 121),(R Z5505 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),Z6338,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3259,(R (R Z7529 u28 28) u116 116),Z3259,Z3259⟩⟩,⟨⟨Z529,(R (R Z4968 u14 14) u78 78),Z529,Z529⟩,⟨Z1490,(R Z5638 u114 114),Z1490,Z1490⟩,⟨Z2415,(R Z6560 u28 28),Z2415,Z2415⟩,⟨Z3489,(R (R (R Z7792 u44 44) u108 108) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5052 u14 14) u78 78) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z5821,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,(R Z6783 u28 28),Z2658,Z2658⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4689 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u54 Z1092 54),Z5419,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1928,(R Z6164 u116 116),Z1928,Z1928⟩,⟨(R u57 Z3029 57),(R (R Z7234 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4872 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1338,(R Z5538 u117 117),Z1338,Z1338⟩,⟨Z2187,Z6384,Z2187,Z2187⟩,⟨Z3320,(R (R Z7595 u28 28) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z578,(R (R Z4986 u14 14) u78 78),Z578,Z578⟩,⟨Z1557,(R Z5689 u117 117),Z1557,Z1557⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6596 u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3550,Z7831,Z3550,Z3550⟩⟩,⟨⟨Z873,Z5230,Z873,Z873⟩,⟨Z1751,(R Z5862 u114 114),Z1751,Z1751⟩,⟨(R u54 Z2722 54),(R Z6841 u28 28),(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4750 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),Z5441,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R Z6228 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3069,(R (R Z7366 u44 44) u108 108),Z3069,Z3069⟩⟩,⟨⟨Z436,(R (R Z4925 u14 14) u78 78),Z436,Z436⟩,⟨Z1390,Z5571,Z1390,Z1390⟩,⟨(R Z2240 u108 108),(R Z6444 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3359,(R (R Z7684 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z5011 u14 14) u78 78),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1586,Z5754,Z1586,Z1586⟩,⟨(R u57 Z2512 57),(R (R Z6660 u44 44) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3596⟩,⟨⟨Z932,(R Z5279 u114 114),Z932,Z932⟩,⟨Z1790,Z5988,Z1790,Z1790⟩,⟨Z2838,Z6902,Z2838,Z2838⟩,Z3858⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4802,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5480,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u120 Z2068 120),Z6292,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 Z3200 126),(R Z7466 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4947 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u84 Z1438 84),(R Z5602 u114 114),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2346,Z6504,Z2346,Z2346⟩,⟨Z3424,(R (R Z7752 u28 28) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R (R Z5030 u14 14) u78 78) u114 114),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1654,(R Z5790 u114 114),Z1654,Z1654⟩,⟨(R Z2584 u58 58),(R Z6702 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3647⟩,⟨⟨(R u84 Z1004 84),(R Z5336 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1825,Z6028,Z1825,Z1825⟩,⟨(R u120 (R Z2928 u118 118) 120),(R (R Z7023 u44 44) u108 108),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,(R (R Z3973 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4371,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1054,Z5390,Z1054,Z1054⟩,⟨Z1882,Z6102,Z1882,Z1882⟩,⟨(R u121 Z2961 121),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4847,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u121 Z1279 121),Z5512,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z6348,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R Z7548 u44 44) u108 108),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z4972 u14 14) u78 78),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1498,Z5646,Z1498,Z1498⟩,⟨Z2428,Z6570,Z2428,Z2428⟩,⟨Z3501,(R (R Z7808 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z840 65),(R Z5202 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1714,(R Z5834 u117 117),Z1714,Z1714⟩,⟨(R Z2662 u116 116),Z6788,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4737 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,(R Z5425 u114 114),Z1108,Z1108⟩,⟨Z1954,Z6184,Z1954,Z1954⟩,⟨(R u57 Z3033 57),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z387,Z4882,Z387,Z387⟩,⟨Z1355,Z5551,Z1355,Z1355⟩,⟨Z2207,Z6404,Z2207,Z2207⟩,⟨Z3325,(R Z7621 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z586,(R (R Z4992 u14 14) u78 78),Z586,Z586⟩,⟨Z1564,Z5718,Z1564,Z1564⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6614 u44 44) u108 108),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3568,(R (R (R Z7838 u44 44) u108 108) u116 116),Z3568,Z3568⟩⟩,⟨⟨(R Z886 u20 20),(R Z5241 u114 114),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1761 u114 114),Z5960,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2732,Z6848,Z2732,Z2732⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4775,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),Z5455,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z6244,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7414,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z460,(R (R (R Z4931 u14 14) u78 78) u114 114),Z460,Z460⟩,⟨Z1421,(R Z5577 u117 117),Z1421,Z1421⟩,⟨Z2310,(R Z6456 u28 28),Z2310,Z2310⟩,⟨Z3376,(R (R Z7708 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z641 79),(R (R (R Z5015 u14 14) u78 78) u114 114),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u79 Z1595 79),Z5761,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u57 Z2525 57),(R (R Z6674 u44 44) u108 108),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3613⟩,⟨⟨(R Z941 u20 20),(R (R Z5299 u114 114) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1799,Z5996,Z1799,Z1799⟩,⟨Z2843,Z6935,Z2843,Z2843⟩,Z3862⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4812,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u120 Z1223 120),(R Z5484 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2083,Z6308,Z2083,Z2083⟩,⟨(R u126 Z3206 126),(R (R Z7475 u44 44) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4952 u14 14) u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1458,(R Z5613 u117 117),Z1458,Z1458⟩,⟨(R u126 Z2382 126),(R (R Z6518 u44 44) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3433,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨Z777,(R (R (R Z5036 u14 14) u78 78) u114 114),Z777,Z777⟩,⟨Z1658,(R Z5796 u114 114),Z1658,Z1658⟩,⟨Z2623,Z6716,Z2623,Z2623⟩,Z3663⟩,⟨⟨(R u84 Z1013 84),Z5351,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1834,Z6046,Z1834,Z1834⟩,⟨(R u57 Z2945 57),(R Z7043 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4081 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4455 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5397 u114 114),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1895,Z6124,Z1895,Z1895⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7163 u44 44) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4853 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5517 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6358,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3302 126),Z7560,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z551,(R (R Z4977 u14 14) u78 78),Z551,Z551⟩,⟨(R u126 Z1535 126),(R Z5657 u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u79 Z2437 79),Z6580,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3517,(R Z7815 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z849 65),Z5214,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,(R Z5841 u114 114),Z1729,Z1729⟩,⟨Z2668,(R (R Z6802 u44 44) u108 108),Z2668,Z2668⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4741 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1116,Z5430,Z1116,Z1116⟩,⟨Z1965,Z6200,Z1965,Z1965⟩,⟨(R u121 Z3047 121),(R (R (R Z7288 u44 44) u108 108) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4890 u114 114) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1365 u28 28),Z5558,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2214 u44 44),Z6416,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3334,(R Z7630 u116 116),Z3334,Z3334⟩⟩,⟨⟨(R Z595 u108 108),(R (R (R Z4996 u14 14) u78 78) u114 114),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1574 u15 15),Z5737,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2500,Z6632,Z2500,Z2500⟩,⟨Z3574,(R (R (R Z7849 u44 44) u108 108) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u84 Z892 84),(R Z5262 u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1765,Z5970,Z1765,Z1765⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6858,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4782,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5467 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z6260,Z2030,Z2030⟩,⟨(R Z3120 u108 108),(R Z7444 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z469,(R (R Z4938 u14 14) u78 78),Z469,Z469⟩,⟨Z1426,Z5586,Z1426,Z1426⟩,⟨(R (R Z2320 u46 46) u61 61),Z6472,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3385,(R (R (R Z7728 u44 44) u108 108) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5020 u14 14) u78 78),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1614,(R Z5774 u114 114),Z1614,Z1614⟩,⟨(R u54 Z2561 54),Z6686,(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3618⟩,⟨⟨(R u84 Z947 84),(R Z5308 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1815 u67 67),Z6006,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6962,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4820 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5490 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),Z6318,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3231,(R (R Z7483 u44 44) u108 108),Z3231,Z3231⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4956 u14 14) u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5624,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2396 u78 78),(R Z6528 u116 116),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3445,Z7769,Z3445,Z3445⟩⟩,⟨⟨(R Z783 u15 15),(R (R Z5041 u14 14) u78 78),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u1 Z1672 1),(R Z5802 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2634,(R Z6738 u28 28),Z2634,Z2634⟩,Z3691⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5359 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1845,Z6056,Z1845,Z1845⟩,⟨(R u121 Z2949 121),(R (R Z7078 u44 44) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4093 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4597 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R (R Z5404 u114 114) u117 117),Z1079,Z1079⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6136,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3019 57),(R Z7192 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4864 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1322,Z5523,Z1322,Z1322⟩,⟨Z2180,Z6372,Z2180,Z2180⟩,⟨(R u126 Z3306 126),Z7580,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4981 u14 14) u78 78),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1547 u78 78),Z5673,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u79 Z2446 79),(R (R Z6588 u44 44) u108 108),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3545,(R (R Z7823 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z856 65),Z5221,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1739,Z5852,Z1739,Z1739⟩,⟨(R (R Z2689 u20 20) u56 56),Z6830,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3763⟩⟩,⟨⟨⟨Z61,(R (R (R Z4745 u14 14) u78 78) u114 114),Z61,Z61⟩,⟨(R Z1126 u118 118),Z5435,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1976 u118 118),Z6216,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3057 121),(R Z7330 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4899 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,(R Z5562 u117 117),Z1373,Z1373⟩,⟨(R Z2236 u108 108),Z6432,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3351,(R (R Z7663 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z599,(R (R Z5001 u14 14) u78 78),Z599,Z599⟩,⟨Z1580,Z5746,Z1580,Z1580⟩,⟨Z2504,(R Z6648 u116 116),Z2504,Z2504⟩,Z3589⟩,⟨⟨Z907,(R Z5271 u114 114),Z907,Z907⟩,⟨Z1782,Z5980,Z1782,Z1782⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z6874 u44 44) u108 108),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z3837⟩⟩,⟨⟨⟨Z141,(R Z4793 u114 114),Z141,Z141⟩,⟨(R Z1203 u20 20),Z5474,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2053 u56 56),Z6276,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7457 u44 44) u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z481,(R (R Z4943 u14 14) u78 78),Z481,Z481⟩,⟨(R u84 Z1431 84),Z5591,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2339,(R Z6488 u116 116),Z2339,Z2339⟩,⟨Z3412,(R Z7738 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5024 u14 14) u78 78),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1637,(R Z5779 u117 117),Z1637,Z1637⟩,⟨(R u54 Z2572 54),(R (R (R Z6694 u44 44) u108 108) u116 116),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3635⟩,⟨⟨(R u84 Z998 84),(R Z5321 u114 114),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1819,(R (R Z6016 u44 44) u108 108),Z1819,Z1819⟩,⟨(R u120 Z2924 120),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z3882⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4827,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u57 Z1254 57),(R Z5498 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2102 57),Z6330,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3242,(R (R Z7508 u44 44) u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u79 Z520 79),(R (R (R Z4962 u14 14) u78 78) u117 117),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1478,Z5631,Z1478,Z1478⟩,⟨Z2404,(R Z6548 u28 28),Z2404,Z2404⟩,⟨Z3470,Z7779,Z3470,Z3470⟩⟩,⟨⟨Z803,(R (R (R Z5046 u14 14) u78 78) u114 114),Z803,Z803⟩,⟨(R u65 Z1695 65),(R Z5813 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,(R Z6754 u28 28),Z2652,Z2652⟩,Z3712⟩,⟨⟨Z1025,Z5375,Z1025,Z1025⟩,⟨(R (R Z1865 u108 108) u116 116),Z6072,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u121 Z2953 121),(R Z7085 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4105 u14 14) u78 78) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4289 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1046,Z5383,Z1046,Z1046⟩,⟨Z1871,Z6092,Z1871,Z1871⟩,⟨(R u121 Z2958 121),(R (R Z7124 u44 44) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z4837,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R u121 Z1274 121),Z5508,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2121 121),Z6340,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3260,Z7534,Z3260,Z3260⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4969 u14 14) u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1495,(R (R Z5639 u114 114) u117 117),Z1495,Z1495⟩,⟨Z2418,(R (R Z6562 u28 28) u116 116),Z2418,Z2418⟩,⟨Z3491,(R (R Z7793 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z5053 u14 14) u78 78) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1704 65),Z5822,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,Z6785,Z2659,Z2659⟩,Z3719⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4691 u114 114),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1103,Z5420,Z1103,Z1103⟩,⟨Z1931,Z6172,Z1931,Z1931⟩,⟨(R u57 Z3030 57),Z7240,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4875,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1339,Z5541,Z1339,Z1339⟩,⟨(R Z2188 u108 108),(R (R Z6386 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3321,(R Z7596 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z580,(R (R (R Z4987 u14 14) u78 78) u117 117),Z580,Z580⟩,⟨Z1558,Z5692,Z1558,Z1558⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6600,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3563,(R (R Z7833 u44 44) u108 108),Z3563,Z3563⟩⟩,⟨⟨Z882,(R Z5231 u117 117),Z882,Z882⟩,⟨Z1753,(R Z5871 u117 117),Z1753,Z1753⟩,⟨(R u54 Z2723 54),(R Z6843 u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4769,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),Z5447,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z6232,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,(R (R Z7388 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z440,(R (R Z4926 u14 14) u78 78),Z440,Z440⟩,⟨Z1391,(R (R Z5573 u114 114) u117 117),Z1391,Z1391⟩,⟨Z2241,Z6448,Z2241,Z2241⟩,⟨Z3372,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z5012 u14 14) u78 78),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u79 Z1589 79),(R Z5755 u114 114),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u57 Z2518 57),Z6664,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3606⟩,⟨⟨Z935,Z5283,Z935,Z935⟩,⟨Z1791,(R Z5990 u28 28),Z1791,Z1791⟩,⟨Z2839,Z6906,Z2839,Z2839⟩,Z3859⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4807 u114 114),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5481,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u120 Z2070 120),Z6296,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 Z3202 126),Z7469,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z489 u78 78),(R (R (R Z4948 u14 14) u78 78) u117 117),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u84 Z1440 84),(R Z5604 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2347,Z6508,Z2347,Z2347⟩,⟨Z3425,(R Z7753 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5032 u14 14) u78 78) u117 117),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1655,(R Z5792 u117 117),Z1655,Z1655⟩,⟨Z2613,(R Z6704 u116 116),Z2613,Z2613⟩,Z3649⟩,⟨⟨(R u84 Z1007 84),Z5340,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1828,Z6036,Z1828,Z1828⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R (R Z7027 u44 44) u108 108),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,(R (R Z3975 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4405 u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5391 u114 114),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1885,Z6104,Z1885,Z1885⟩,⟨(R u121 Z2962 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4848,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u121 Z1280 121),Z5513,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z6352,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3293 126),(R (R Z7553 u44 44) u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z546,(R (R (R Z4973 u14 14) u78 78) u114 114),Z546,Z546⟩,⟨Z1499,(R Z5648 u117 117),Z1499,Z1499⟩,⟨(R u79 Z2431 79),Z6572,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3503,(R (R Z7812 u44 44) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z843 65),(R Z5204 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,Z5837,Z1723,Z1723⟩,⟨(R Z2663 u116 116),(R (R Z6789 u44 44) u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4738 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1110,Z5426,Z1110,Z1110⟩,⟨Z1957,Z6188,Z1957,Z1957⟩,⟨(R u57 Z3034 57),(R (R Z7261 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4883 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z5552,Z1358,Z1358⟩,⟨(R Z2210 u44 44),Z6408,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3326,(R (R Z7623 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z589,(R (R Z4993 u14 14) u78 78),Z589,Z589⟩,⟨Z1566,(R Z5719 u114 114),Z1566,Z1566⟩,⟨Z2489,Z6618,Z2489,Z2489⟩,⟨Z3569,(R (R Z7839 u44 44) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R Z887 u20 20),(R Z5243 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1762 u114 114),Z5964,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2735,Z6849,Z2735,Z2735⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4778 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),Z5457,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z6248,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7419 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4932 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u84 Z1422 84),Z5580,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6460,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3378,(R (R Z7714 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z644,(R (R Z5016 u14 14) u78 78),Z644,Z644⟩,⟨(R u79 Z1598 79),(R Z5762 u114 114),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u121 Z2547 121),Z6678,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3614⟩,⟨⟨(R Z942 u20 20),(R Z5301 u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1805,Z5998,Z1805,Z1805⟩,⟨(R Z2848 u56 56),(R (R Z6942 u44 44) u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3863⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4813,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5487,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u57 Z2086 57),(R Z6312 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3209 126),(R Z7477 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z493,(R (R Z4953 u14 14) u78 78),Z493,Z493⟩,⟨Z1461,Z5617,Z1461,Z1461⟩,⟨(R u126 Z2386 126),(R (R Z6520 u44 44) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3437,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z778,(R (R Z5037 u14 14) u78 78),Z778,Z778⟩,⟨Z1659,(R Z5798 u117 117),Z1659,Z1659⟩,⟨Z2626,Z6720,Z2626,Z2626⟩,Z3668⟩,⟨⟨(R u84 Z1017 84),Z5354,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1837,Z6048,Z1837,Z1837⟩,⟨(R u57 Z2946 57),(R (R Z7049 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4083 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4467,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5399 u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z1897,Z6128,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z7168 u44 44) u108 108) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4855 u117 117),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5519,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6360,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3303 126),(R (R Z7561 u44 44) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z557,(R (R Z4978 u14 14) u78 78),Z557,Z557⟩,⟨(R u126 Z1539 126),(R Z5666 u114 114),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2439,Z6582,Z2439,Z2439⟩,⟨Z3519,Z7818,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z851 65),(R Z5216 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1733,(R Z5842 u114 114),Z1733,Z1733⟩,⟨Z2669,Z6807,Z2669,Z2669⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4742 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1119,Z5431,Z1119,Z1119⟩,⟨(R Z1971 u118 118),Z6204,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3048 121),(R (R Z7289 u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4892 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1368,Z5559,Z1368,Z1368⟩,⟨Z2230,Z6420,Z2230,Z2230⟩,⟨Z3337,(R (R Z7639 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4997 u14 14) u78 78),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1577 u15 15),(R (R Z5739 u114 114) u117 117),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R Z2501 u108 108),Z6636,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3575,(R (R (R Z7851 u44 44) u108 108) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u84 Z901 84),(R Z5264 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1766,Z5972,Z1766,Z1766⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z6859 u44 44) u108 108),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4783,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1182,(R Z5469 u117 117),Z1182,Z1182⟩,⟨Z2035,Z6264,Z2035,Z2035⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R (R Z7449 u28 28) u44 44) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z470,(R (R Z4939 u14 14) u78 78),Z470,Z470⟩,⟨(R u84 Z1428 84),Z5588,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2321 u61 61),Z6476,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3386,(R (R Z7729 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5021 u14 14) u78 78),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5775 u114 114) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2563,Z6688,Z2563,Z2563⟩,Z3619⟩,⟨⟨(R u84 Z952 84),(R Z5309 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6008,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u120 Z2912 120),(R (R Z6978 u44 44) u108 108),(R u120 Z2912 120),(R u120 Z2912 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4822 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1244 57),(R Z5494 u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2097 57),Z6320,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7484 u44 44) u108 108) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4958 u14 14) u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5625,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2401,Z6532,Z2401,Z2401⟩,⟨Z3446,(R (R Z7772 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u79 Z790 79),(R (R (R Z5042 u14 14) u78 78) u114 114),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u65 Z1689 65),(R (R Z5803 u114 114) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,(R (R Z6744 u44 44) u108 108),Z2635,Z2635⟩,Z3696⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5362,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1848,Z6058,Z1848,Z1848⟩,⟨(R u121 Z2950 121),(R Z7080 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4097 u14 14) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4599 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R Z5407 u114 114),Z1082,Z1082⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6152,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3020 57),(R (R Z7198 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4867,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1328,(R Z5526 u114 114),Z1328,Z1328⟩,⟨(R Z2183 u108 108),Z6376,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3317,Z7582,Z3317,Z3317⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4982 u14 14) u78 78),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1553,(R Z5674 u114 114),Z1553,Z1553⟩,⟨(R Z2448 u103 103),Z6590,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3546,(R (R (R Z7828 u44 44) u108 108) u116 116),Z3546,Z3546⟩⟩,⟨⟨Z859,Z5222,Z859,Z859⟩,⟨Z1740,(R Z5856 u114 114),Z1740,Z1740⟩,⟨(R (R Z2691 u20 20) u56 56),Z6831,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4746 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1127 u118 118),(R Z5437 u114 114),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1981 7),(R (R Z6218 u44 44) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3058 121),(R (R Z7339 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4900 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,Z5565,Z1384,Z1384⟩,⟨(R Z2237 u108 108),(R (R Z6434 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3352,(R (R Z7669 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z618,(R (R (R Z5006 u14 14) u78 78) u114 114),Z618,Z618⟩,⟨(R u79 Z1582 79),(R Z5748 u117 117),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R Z2505 u108 108),Z6652,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3591⟩,⟨⟨(R Z915 u114 114),Z5275,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1787,Z5982,Z1787,Z1787⟩,⟨Z2825,(R (R (R Z6879 u44 44) u108 108) u116 116),Z2825,Z2825⟩,Z3840⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4795 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5475 u114 114),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R Z2054 u56 56),(R (R Z6278 u44 44) u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3195 126),(R Z7459 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z482,(R (R Z4944 u14 14) u78 78),Z482,Z482⟩,⟨(R u84 Z1434 84),(R Z5592 u114 114),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2342,Z6492,Z2342,Z2342⟩,⟨Z3413,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R (R Z5025 u14 14) u78 78) u117 117),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1640,Z5782,Z1640,Z1640⟩,⟨(R u54 Z2573 54),(R (R (R Z6696 u44 44) u108 108) u116 116),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3642⟩,⟨⟨(R u84 Z999 84),(R Z5323 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1821,Z6020,Z1821,Z1821⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R (R Z6999 u28 28) u116 116),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,Z3883⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4828,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u121 Z1265 121),(R Z5499 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2112 121),Z6332,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3254,Z7514,Z3254,Z3254⟩⟩,⟨⟨Z522,(R (R Z4965 u14 14) u78 78),Z522,Z522⟩,⟨Z1481,(R Z5632 u114 114),Z1481,Z1481⟩,⟨Z2407,(R Z6552 u28 28),Z2407,Z2407⟩,⟨Z3471,(R (R Z7783 u44 44) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R (R (R Z5047 u14 14) u78 78) u117 117),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨(R u65 Z1698 65),Z5816,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,(R (R Z6760 u44 44) u108 108),Z2655,Z2655⟩,Z3713⟩,⟨⟨Z1027,(R Z5376 u114 114),Z1027,Z1027⟩,⟨(R Z1867 u116 116),Z6076,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2954 121),Z7107,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4107 u14 14) u78 78) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4291 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1047,(R Z5384 u114 114),Z1047,Z1047⟩,⟨Z1876,(R Z6096 u116 116),Z1876,Z1876⟩,⟨(R u121 Z2959 121),(R Z7128 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4843 u114 114),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1276 121),Z5509,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),(R Z6342 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3261,(R (R Z7535 u44 44) u108 108),Z3261,Z3261⟩⟩,⟨⟨Z535,(R (R Z4970 u14 14) u78 78),Z535,Z535⟩,⟨Z1496,(R Z5641 u114 114),Z1496,Z1496⟩,⟨(R Z2423 u15 15),(R (R Z6564 u28 28) u116 116),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3498,Z7795,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5056 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,(R Z5827 u114 114),Z1706,Z1706⟩,⟨(R Z2660 u116 116),Z6786,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3722⟩⟩,⟨⟨⟨Z35,(R (R Z4735 u14 14) u78 78),Z35,Z35⟩,⟨Z1104,Z5422,Z1104,Z1104⟩,⟨Z1951,Z6176,Z1951,Z1951⟩,⟨(R u57 Z3031 57),Z7242,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4877 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1340,(R Z5545 u114 114),Z1340,Z1340⟩,⟨Z2189,Z6392,Z2189,Z2189⟩,⟨Z3322,(R (R Z7601 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z583,(R (R Z4989 u14 14) u78 78),Z583,Z583⟩,⟨Z1560,(R (R Z5694 u114 114) u117 117),Z1560,Z1560⟩,⟨(R (R Z2478 u46 46) u64 64),Z6604,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3564,Z7834,Z3564,Z3564⟩⟩,⟨⟨Z884,Z5235,Z884,Z884⟩,⟨Z1756,Z5954,Z1756,Z1756⟩,⟨(R u54 Z2726 54),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4771,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R Z5450 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z6236,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z7393 u44 44) u108 108) u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z450,(R (R Z4928 u14 14) u78 78),Z450,Z450⟩,⟨Z1392,(R Z5575 u114 114),Z1392,Z1392⟩,⟨Z2295,Z6450,Z2295,Z2295⟩,⟨Z3373,(R (R Z7695 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z5013 u14 14) u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u79 Z1591 79),(R Z5757 u117 117),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u57 Z2521 57),(R Z6668 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3609⟩,⟨⟨(R Z938 u20 20),Z5284,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1793,(R Z5992 u28 28),Z1793,Z1793⟩,⟨Z2840,(R (R Z6913 u44 44) u108 108),Z2840,Z2840⟩,Z3860⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4808,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1219 84),(R Z5482 u114 114),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u120 Z2073 120),Z6300,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3203 126),(R (R Z7470 u44 44) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z490,(R (R Z4950 u14 14) u78 78),Z490,Z490⟩,⟨Z1443,Z5607,Z1443,Z1443⟩,⟨(R u126 Z2377 126),Z6512,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z758,(R (R Z5034 u14 14) u78 78),Z758,Z758⟩,⟨Z1656,Z5794,Z1656,Z1656⟩,⟨Z2619,Z6708,Z2619,Z2619⟩,Z3651⟩,⟨⟨(R u84 Z1008 84),(R Z5346 u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1830,Z6040,Z1830,Z1830⟩,⟨(R u57 Z2940 57),(R (R (R Z7032 u44 44) u108 108) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4025 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4407 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5393 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z1888,Z6112,Z1888,Z1888⟩,⟨(R u121 Z2963 121),(R (R Z7141 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4849,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1282,(R Z5515 u114 114),Z1282,Z1282⟩,⟨Z2136,Z6354,Z2136,Z2136⟩,⟨(R u126 Z3294 126),(R (R Z7557 u44 44) u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z547,(R (R Z4974 u14 14) u78 78),Z547,Z547⟩,⟨(R u126 Z1530 126),(R Z5649 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2433,Z6574,Z2433,Z2433⟩,⟨Z3505,(R (R (R Z7813 u44 44) u108 108) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z845 65),Z5206,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,(R Z5838 u114 114),Z1724,Z1724⟩,⟨(R Z2664 u116 116),(R Z6791 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4739 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1113,(R Z5427 u117 117),Z1113,Z1113⟩,⟨Z1959,Z6192,Z1959,Z1959⟩,⟨(R u121 Z3045 121),(R (R Z7279 u44 44) u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4888,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R Z5553 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2212 u44 44),(R Z6412 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3328,(R (R (R Z7628 u44 44) u108 108) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z593,(R (R Z4994 u14 14) u78 78),Z593,Z593⟩,⟨Z1568,Z5724,Z1568,Z1568⟩,⟨Z2490,Z6620,Z2490,Z2490⟩,⟨Z3570,(R (R (R Z7844 u44 44) u108 108) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R Z890 u20 20),Z5246,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R Z1763 u114 114),Z5966,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2745 u61 61),(R (R Z6852 u44 44) u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4779,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),(R Z5458 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z6252,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7430 u44 44) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4933 u14 14) u78 78) u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1423,(R Z5582 u117 117),Z1423,Z1423⟩,⟨(R (R Z2318 u46 46) u61 61),Z6464,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3382,(R (R Z7719 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R (R Z5017 u14 14) u78 78) u117 117),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R Z1601 u87 87),(R Z5768 u114 114),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u121 Z2548 121),Z6680,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3615⟩,⟨⟨Z943,(R Z5302 u114 114),Z943,Z943⟩,⟨(R (R Z1813 u67 67) u103 103),Z6000,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R Z2850 u56 56),(R (R Z6955 u44 44) u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4814,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1235,(R Z5488 u114 114),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z6314,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z7479 u44 44) u108 108),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z503,(R (R Z4954 u14 14) u78 78),Z503,Z503⟩,⟨Z1464,(R Z5619 u114 114),Z1464,Z1464⟩,⟨(R u126 Z2388 126),Z6522,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),(R (R (R Z5038 u14 14) u78 78) u117 117),(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨(R u1 Z1663 1),Z5800,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2629,Z6722,Z2629,Z2629⟩,Z3680⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5356,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1843 u44 44),Z6052,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u57 Z2947 57),(R (R Z7064 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4089 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4565 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,Z5402,Z1076,Z1076⟩,⟨Z1902,(R Z6130 u28 28),Z1902,Z1902⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7169 u44 44) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4858,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5520,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6364 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R (R Z7562 u44 44) u108 108) u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4979 u14 14) u78 78),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u126 Z1541 126),(R Z5668 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u79 Z2440 79),Z6584,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3521,(R (R Z7819 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z853 65),(R Z5218 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1734,(R Z5848 u117 117),Z1734,Z1734⟩,⟨Z2674,(R Z6808 u28 28),Z2674,Z2674⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4743 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1124 u118 118),Z5432,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1974 u118 118),Z6208,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3055 121),(R (R Z7303 u44 44) u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4893 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1370,(R Z5560 u114 114),Z1370,Z1370⟩,⟨Z2232,Z6424,Z2232,Z2232⟩,⟨Z3339,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z597 u108 108),(R (R (R Z4998 u14 14) u78 78) u117 117),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1578 u15 15),(R Z5741 u114 114),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R Z2502 u108 108),(R (R Z6638 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3577,(R Z7852 u116 116),Z3577,Z3577⟩⟩,⟨⟨(R u84 Z902 84),Z5266,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1767,Z5974,Z1767,Z1767⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6864,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1184,Z5472,Z1184,Z1184⟩,⟨Z2041,Z6268,Z2041,Z2041⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z7451 u28 28) u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z476,(R (R Z4940 u14 14) u78 78),Z476,Z476⟩,⟨(R u84 Z1429 84),Z5589,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2332,(R (R Z6480 u44 44) u108 108),Z2332,Z2332⟩,⟨Z3388,(R Z7735 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5022 u14 14) u78 78),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5777 u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2566 54),(R (R Z6690 u44 44) u108 108),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3620⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5312,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6012,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u120 Z2913 120),Z6983,(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4825,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1245 57),(R (R Z5495 u114 114) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2099 57),Z6324,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7485 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z516 u15 15),(R (R (R Z4960 u14 14) u78 78) u114 114),(R Z516 u15 15),(R Z516 u15 15)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5626 u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2402,(R Z6536 u28 28),Z2402,Z2402⟩,⟨Z3447,(R Z7774 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u79 Z791 79),(R (R (R (R Z5043 u14 14) u78 78) u114 114) u117 117),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u65 Z1692 65),(R Z5806 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2637,Z6749,Z2637,Z2637⟩,Z3707⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5363,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1851,Z6060,Z1851,Z1851⟩,⟨(R u121 Z2951 121),Z7083,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4099 u14 14) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4649 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R Z5414 u117 117),Z1088,Z1088⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z6154 u44 44) u108 108),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3021 57),(R Z7200 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4869,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1336,Z5531,Z1336,Z1336⟩,⟨(R Z2185 u108 108),Z6378,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3318,(R Z7590 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z574,(R (R Z4983 u14 14) u78 78),Z574,Z574⟩,⟨Z1554,(R Z5676 u117 117),Z1554,Z1554⟩,⟨Z2454,Z6592,Z2454,Z2454⟩,⟨Z3547,(R (R Z7829 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z864,Z5223,Z864,Z864⟩,⟨Z1743,(R (R Z5858 u114 114) u117 117),Z1743,Z1743⟩,⟨(R (R Z2692 u20 20) u56 56),Z6833,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4747 u14 14) u78 78) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1128 u118 118),Z5438,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1984 7),(R (R Z6220 u44 44) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),(R Z7353 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4903,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,(R Z5566 u114 114),Z1388,Z1388⟩,⟨(R Z2238 u108 108),(R (R Z6436 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3353,(R (R Z7674 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5007 u14 14) u78 78),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1583,(R Z5749 u117 117),Z1583,Z1583⟩,⟨(R Z2506 u108 108),Z6656,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3593⟩,⟨⟨Z917,Z5277,Z917,Z917⟩,⟨Z1788,Z5984,Z1788,Z1788⟩,⟨Z2836,(R Z6881 u116 116),Z2836,Z2836⟩,Z3841⟩⟩,⟨⟨⟨Z163,Z4799,Z163,Z163⟩,⟨(R (R Z1205 u20 20) u56 56),Z5476,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2055 u56 56),Z6284,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3198 126),Z7461,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z486,(R (R Z4945 u14 14) u78 78),Z486,Z486⟩,⟨(R u84 Z1435 84),(R Z5594 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2344,(R Z6496 u28 28),Z2344,Z2344⟩,⟨Z3417,(R Z7749 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5028 u14 14) u78 78),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1649,(R Z5784 u117 117),Z1649,Z1649⟩,⟨Z2576,(R (R Z6698 u44 44) u108 108),Z2576,Z2576⟩,Z3644⟩,⟨⟨(R u84 Z1001 84),Z5328,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1822,(R Z6022 u116 116),Z1822,Z1822⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z7012 u44 44) u108 108),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z3885⟩⟩,⟨⟨⟨Z270,Z4831,Z270,Z270⟩,⟨(R u121 Z1268 121),Z5502,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2115 121),(R (R Z6334 u44 44) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3255,Z7517,Z3255,Z3255⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4966 u14 14) u78 78),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1484,(R Z5634 u117 117),Z1484,Z1484⟩,⟨Z2409,(R (R (R Z6554 u28 28) u44 44) u108 108),Z2409,Z2409⟩,⟨Z3472,(R (R Z7787 u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z811,(R (R Z5049 u14 14) u78 78),Z811,Z811⟩,⟨(R u65 Z1700 65),(R Z5817 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,Z6780,Z2656,Z2656⟩,Z3715⟩,⟨⟨Z1032,(R Z5378 u117 117),Z1032,Z1032⟩,⟨(R (R Z1868 u108 108) u116 116),Z6080,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2955 121),(R Z7108 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4197⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4319,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1049,Z5389,Z1049,Z1049⟩,⟨Z1879,Z6100,Z1879,Z1879⟩,⟨(R u121 Z2960 121),(R Z7129 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R Z4845 u117 117),(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨(R u121 Z1277 121),Z5510,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),(R Z6344 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3291 126),Z7545,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4971 u14 14) u78 78),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1497,(R Z5642 u114 114),Z1497,Z1497⟩,⟨(R Z2427 u15 15),(R Z6568 u28 28),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3500,(R (R Z7799 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z825 1),Z5201,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1712,Z5831,Z1712,Z1712⟩,⟨(R Z2661 u116 116),Z6787,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4736 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,Z5423,Z1105,Z1105⟩,⟨Z1952,Z6180,Z1952,Z1952⟩,⟨(R u57 Z3032 57),(R (R Z7244 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4879 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R Z5547 u117 117),Z1341,Z1341⟩,⟨Z2202,Z6400,Z2202,Z2202⟩,⟨Z3323,Z7602,Z3323,Z3323⟩⟩,⟨⟨Z584,(R (R Z4990 u14 14) u78 78),Z584,Z584⟩,⟨Z1562,(R Z5711 u114 114),Z1562,Z1562⟩,⟨(R (R Z2479 u44 44) u64 64),Z6612,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3566,(R (R Z7837 u44 44) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R Z885 u20 20),Z5237,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1759 u114 114),Z5956,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u54 Z2729 54),(R (R Z6846 u28 28) u116 116),(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4773,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),Z5453,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z6240,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7406,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z456,(R (R Z4929 u14 14) u78 78),Z456,Z456⟩,⟨Z1393,(R Z5576 u114 114),Z1393,Z1393⟩,⟨Z2308,Z6452,Z2308,Z2308⟩,⟨Z3375,(R (R Z7701 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z5014 u14 14) u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1592,Z5760,Z1592,Z1592⟩,⟨(R u57 Z2524 57),Z6672,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3610⟩,⟨⟨(R Z940 u20 20),(R Z5286 u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1794,Z5994,Z1794,Z1794⟩,⟨Z2842,Z6933,Z2842,Z2842⟩,Z3861⟩⟩,⟨⟨⟨Z182,(R Z4809 u117 117),Z182,Z182⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5483,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6304,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u126 Z3205 126),(R Z7472 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4951 u14 14) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1447,(R Z5611 u114 114),Z1447,Z1447⟩,⟨(R u126 Z2380 126),Z6514,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,(R (R Z7761 u28 28) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z775,(R (R Z5035 u14 14) u78 78),Z775,Z775⟩,⟨Z1657,Z5795,Z1657,Z1657⟩,⟨Z2620,(R Z6712 u116 116),Z2620,Z2620⟩,Z3656⟩,⟨⟨(R u84 Z1010 84),(R Z5348 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1831,Z6044,Z1831,Z1831⟩,⟨(R u57 Z2941 57),(R (R Z7033 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4027 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4453 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5396,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z1894,Z6120,Z1894,Z1894⟩,⟨(R u121 Z2964 121),(R (R Z7159 u44 44) u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4850,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1288,Z5516,Z1288,Z1288⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6356,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7558,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z548,(R (R (R Z4975 u14 14) u78 78) u117 117),Z548,Z548⟩,⟨(R u126 Z1533 126),Z5652,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u79 Z2434 79),Z6576,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3506,(R (R Z7814 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z847 65),Z5209,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,(R (R Z5839 u114 114) u117 117),Z1726,Z1726⟩,⟨Z2665,Z6798,Z2665,Z2665⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4740 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z5429,Z1114,Z1114⟩,⟨Z1963,(R Z6196 u28 28),Z1963,Z1963⟩,⟨(R u121 Z3046 121),(R (R Z7283 u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4889 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R Z5555 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2213 u44 44),Z6414,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3333,(R (R Z7629 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4995 u14 14) u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1571,(R Z5732 u114 114),Z1571,Z1571⟩,⟨Z2495,Z6628,Z2495,Z2495⟩,⟨Z3572,(R (R Z7845 u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u84 Z891 84),(R Z5254 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1764 u114 114),Z5968,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6856,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z3823⟩⟩,⟨⟨⟨Z87,(R Z4780 u117 117),Z87,Z87⟩,⟨(R u7 Z1148 7),Z5463,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1998,(R Z6256 u28 28),Z1998,Z1998⟩,⟨(R Z3119 u116 116),(R (R Z7440 u44 44) u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z463 u14 14),(R (R Z4937 u14 14) u78 78),(R Z463 u14 14),(R Z463 u14 14)⟩,⟨(R u84 Z1425 84),(R Z5583 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6468,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3384,(R (R Z7723 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5019 u14 14) u78 78),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1606,(R Z5770 u117 117),Z1606,Z1606⟩,⟨(R (R Z2556 u114 114) u117 117),(R Z6684 u116 116),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3616⟩,⟨⟨(R u84 Z945 84),(R Z5303 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6004,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u120 Z2856 120),Z6960,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4817,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1239 57),Z5489,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2091 57),Z6316,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3211,(R Z7481 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z509,(R (R Z4955 u14 14) u78 78),Z509,Z509⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5621 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z6524,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3443,(R (R Z7768 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5040 u14 14) u78 78),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u1 Z1666 1),Z5801,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,(R (R Z6727 u44 44) u108 108),Z2632,Z2632⟩,Z3689⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5357 u114 114),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1844 u44 44),Z6054,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7072 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4091 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R Z5403 u114 114),Z1077,Z1077⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6132 u28 28),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z3018,Z7191,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z336 7),(R Z4862 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5522,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2171,Z6368,Z2171,Z2171⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7563 u44 44) u108 108),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4980 u14 14) u78 78),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u126 Z1544 126),Z5671,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u79 Z2443 79),(R (R Z6586 u44 44) u108 108),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3524,Z7820,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z854 65),Z5220,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,(R Z5849 u117 117),Z1735,Z1735⟩,⟨Z2680,Z6809,Z2680,Z2680⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4744 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1125 u118 118),Z5434,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1975 u118 118),Z6212,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3056 121),(R Z7305 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4894 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,Z5561,Z1372,Z1372⟩,⟨Z2233,Z6428,Z2233,Z2233⟩,⟨Z3341,(R (R Z7650 u28 28) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z5000 u14 14) u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1579 u15 15),(R Z5742 u114 114),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R Z2503 u108 108),Z6644,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3579⟩,⟨⟨(R u84 Z904 84),Z5267,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1773,Z5976,Z1773,Z1773⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6865 u44 44) u108 108),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4792,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1196,Z5473,Z1196,Z1196⟩,⟨Z2052,Z6272,Z2052,Z2052⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7454,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z480,(R (R Z4942 u14 14) u78 78),Z480,Z480⟩,⟨Z1430,Z5590,Z1430,Z1430⟩,⟨Z2336,Z6484,Z2336,Z2336⟩,⟨Z3390,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R (R Z5023 u14 14) u78 78) u114 114),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5778 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2567 54),(R (R Z6692 u44 44) u108 108),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3632⟩,⟨⟨(R u84 Z997 84),Z5320,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1818,(R (R Z6014 u44 44) u108 108),Z1818,Z1818⟩,⟨(R u120 Z2914 120),(R (R Z6988 u44 44) u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3881⟩⟩,⟨⟨⟨Z247,Z4826,Z247,Z247⟩,⟨(R u57 Z1248 57),(R Z5497 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2100 57),Z6328,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7486 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4961 u14 14) u78 78),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1475,(R Z5628 u117 117),Z1475,Z1475⟩,⟨Z2403,(R Z6544 u28 28),Z2403,Z2403⟩,⟨Z3469,(R (R Z7778 u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5045 u14 14) u78 78) u114 114),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u65 Z1694 65),Z5810,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,Z6753,Z2651,Z2651⟩,Z3708⟩,⟨⟨Z1023,(R Z5367 u114 114),Z1023,Z1023⟩,⟨Z1857,Z6068,Z1857,Z1857⟩,⟨(R u121 Z2952 121),Z7084,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4103 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4651 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u54 Z1089 54),Z5418,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1924,(R Z6162 u116 116),Z1924,Z1924⟩,⟨(R u57 Z3022 57),(R (R Z7211 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4870 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1337,(R Z5536 u114 114),Z1337,Z1337⟩,⟨(R Z2186 u108 108),Z6380,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3319,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z575,(R (R (R Z4985 u14 14) u78 78) u114 114),Z575,Z575⟩,⟨Z1555,(R Z5687 u114 114),Z1555,Z1555⟩,⟨Z2463,(R Z6594 u116 116),Z2463,Z2463⟩,⟨Z3548,(R Z7830 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z869,Z5227,Z869,Z869⟩,⟨Z1749,(R (R Z5859 u114 114) u117 117),Z1749,Z1749⟩,⟨(R u54 Z2720 54),(R Z6839 u28 28),(R u54 Z2720 54),(R u54 Z2720 54)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4749 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),(R Z5439 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z6224,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3060 121),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4922 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,(R Z5568 u117 117),Z1389,Z1389⟩,⟨(R Z2239 u108 108),Z6440,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3357,(R (R Z7678 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z5008 u14 14) u78 78) u117 117),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u79 Z1585 79),Z5753,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u57 Z2509 57),(R (R Z6658 u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3594⟩,⟨⟨Z928,Z5278,Z928,Z928⟩,⟨Z1789,Z5986,Z1789,Z1789⟩,⟨Z2837,(R (R Z6897 u44 44) u108 108),Z2837,Z2837⟩,Z3854⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4800,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1206 u56 56),Z5479,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2067,(R Z6288 u116 116),Z2067,Z2067⟩,⟨(R u126 Z3199 126),(R (R Z7464 u44 44) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4946 u14 14) u78 78) u114 114),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u84 Z1437 84),Z5597,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2345,Z6500,Z2345,Z2345⟩,⟨Z3422,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5029 u14 14) u78 78),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1653,(R Z5785 u117 117),Z1653,Z1653⟩,⟨(R u54 Z2579 54),(R (R Z6700 u44 44) u108 108),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3645⟩,⟨⟨(R u84 Z1002 84),(R Z5334 u114 114),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1824,(R Z6024 u116 116),Z1824,Z1824⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z7018 u44 44) u108 108),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,Z3886⟩⟩,⟨⟨⟨Z292,(R Z4832 u114 114),Z292,Z292⟩,⟨(R u121 Z1270 121),(R Z5504 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),(R (R Z6336 u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3258,(R (R Z7518 u44 44) u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4967 u14 14) u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1487,Z5637,Z1487,Z1487⟩,⟨Z2413,(R (R (R Z6556 u28 28) u44 44) u108 108),Z2413,Z2413⟩,⟨Z3488,(R (R Z7791 u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5050 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),(R Z5819 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2657,Z6782,Z2657,Z2657⟩,Z3716⟩,⟨⟨Z1041,Z5381,Z1041,Z1041⟩,⟨(R (R Z1869 u108 108) u116 116),Z6084,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2956 121),(R (R Z7114 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4229 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31685 ok31685)
