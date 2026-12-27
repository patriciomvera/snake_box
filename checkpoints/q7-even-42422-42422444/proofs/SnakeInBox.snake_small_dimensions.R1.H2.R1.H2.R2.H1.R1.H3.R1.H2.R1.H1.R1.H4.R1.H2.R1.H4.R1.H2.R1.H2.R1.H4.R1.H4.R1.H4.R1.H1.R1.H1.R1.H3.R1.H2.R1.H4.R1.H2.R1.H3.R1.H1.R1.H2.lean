import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s29950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 57349) (lf 57349)) (node (lf 10805813393) (lf 8486457122796149047324) (lf 10805813393) (lf 10805813393)) (node (lf 175926223028256) (lf 1026926274868248640) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108013067185963206) (lf 7231916385199915925512) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 1187977) (lf 1008900880973791243) (lf 1187977) (lf 1187977)) (node (lf 15637733541) (lf 981879282807177260) (lf 15637733541) (lf 15637733541)) (node (lf 1035945575395639430) (lf 1117010363385823308) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121147495) (lf 828753600296828940) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 117653516124171) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 1035926877187440692) (lf 11879702699) (lf 11879702699)) (node (lf 5839151171) (lf 1103464381204840456) (lf 5839151171) (lf 5839151171)) (node (lf 3449251) (lf 1044936278686892054) (lf 3449251) (lf 3449251))) (node (node (lf 85232590831888008332066826) (lf 1144039659006836836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505339063) (lf 9150566945342316298294) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510305311) (lf 5534653800828964536328) (lf 6510305311) (lf 6510305311)) (node (lf 3375413) (lf 936859785516154954) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 3422904355) (lf 9371954881531346681884) (lf 3422904355) (lf 3422904355)) (node (lf 9445602263833815416992) (lf 8412724209487914467392) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1908967) (lf 7674701293364533772296) (lf 1908967) (lf 1908967))) (node (node (lf 95118293082253) (lf 1026919677798285323) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637880969) (lf 9150566939844758159404) (lf 15637880969) (lf 15637880969)) (node (lf 12101532530700077006856) (lf 8043744303011894837332) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577781975) (lf 909804097925365772) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981046450943836164) (lf 117656804573260) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1450157) (lf 9371927873127721943092) (lf 1450157) (lf 1450157)) (node (lf 14295916741) (lf 1103469879568367636) (lf 14295916741) (lf 14295916741)) (node (lf 3244303) (lf 828759098794573850) (lf 3244303) (lf 3244303))) (node (node (lf 1279038238836817932) (lf 8264952078723155656732) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953526455) (lf 1026926274868150330) (lf 12953526455) (lf 12953526455)) (node (lf 15101305041) (lf 7674512142180183867400) (lf 15101305041) (lf 15101305041)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 9060319243) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 819749695013699628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336097181763) (lf 981901273039798344) (lf 42336097181763) (lf 42336097181763)) (node (lf 1648378493358686254) (lf 6051198665889813790732) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1187975) (lf 105557411708939) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 8412535051706494795828) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448781) (lf 9371981933915436531796) (lf 5436448781) (lf 5436448781)) (node (lf 2007261) (lf 7231916391796985692180) (lf 2007261) (lf 2007261))) (node (node (lf 1237015) (lf 1026937269984591879) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 1116992771199549494) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 1103509462792863776) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277083) (lf 1044936279357980704) (lf 3277083) (lf 3277083))) (node (node (lf 8117414155484147122316) (lf 85766739279900) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 139646433067066) (lf 12953559221) (lf 12953559221)) (node (lf 1859779) (lf 7305604282303086018568) (lf 1859779) (lf 1859779)) (lf 3162443))) (node (node (node (lf 7231862348606289805445) (lf 981870486713761799) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540203047) (lf 7896071249239915102252) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026937276495052932) (lf 1117015860944044104) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1666396739890462770) (lf 7453160222693544607756) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456909) (lf 954868679756480523) (lf 11879456909) (lf 11879456909)) (node (lf 846773498580123812) (lf 8043645206227906461748) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1712209) (lf 8486529214475047567450) (lf 1712209) (lf 1712209)) (node (lf 2105593) (lf 6125039690877872898070) (lf 2105593) (lf 2105593))) (node (node (lf 10134659209) (lf 1144034160575987723) (lf 10134659209) (lf 10134659209)) (node (lf 9002857885867424759972) (lf 1008906378532192310) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 120410684874907) (lf 134703329247300) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227943) (lf 7674737338654227218470) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 9371810766343270563868) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372719) (lf 1035953265466703930) (lf 106115691372719) (lf 106115691372719)) (node (lf 1099005867796758692) (lf 7674584199774221926408) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3539285)))) (node (node (node (node (lf 548869) (lf 3244399) (lf 548869) (lf 548869)) (node (lf 123708011454621) (lf 8265105201110486532124) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691389105) (lf 7896161332227578953792) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108013067185733798) (lf 8560081958509419560968) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 352267) (lf 1116987273641295883) (lf 352267) (lf 352267)) (node (lf 12416508041) (lf 1116987273641558060) (lf 12416508041) (lf 12416508041)) (node (lf 57729259987013) (lf 1117012562409111628) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523800663) (lf 7453250294686092181516) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013723795) (lf 125351037042695) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 8265096207105371308084) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 134702523547656) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 7674737329858134196246) (lf 3178761) (lf 3178761))) (node (node (lf 711654513434574986) (lf 774704902646890524) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015642841239) (lf 9150593966940080570422) (lf 105015642841239) (lf 105015642841239)) (node (lf 8523620383) (lf 828739306377019400) (lf 8523620383) (lf 8523620383)) (node (lf 3506485) (lf 7674728344649111994430) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 9371981903129110954012) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 8486529200181396406336) (lf 5033746499) (lf 5033746499)) (node (lf 16712016101) (lf 7674728314962298044424) (lf 16712016101) (lf 16712016101))) (node (node (lf 774698310208405636) (lf 1116991672963498036) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1044936279761125512) (lf 8486529189186280128556) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12175256455500754599946) (lf 8265123246295321624660) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2039929) (lf 7010456383720266088468) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626131) (lf 125351037075463) (lf 99516339626131) (lf 99516339626131)) (node (lf 1581233) (lf 9371954894725486215220) (lf 1581233) (lf 1581233)) (node (lf 1761367) (lf 1103490770289606676) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 936849887898239002) (lf 3178773) (lf 3178773))) (node (node (lf 103914654638235) (lf 9371756723147742019612) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622839) (lf 119852807815226) (lf 16711622839) (lf 16711622839)) (node (lf 141302345375905) (lf 6051207670890045292552) (lf 141302345375905) (lf 141302345375905)) (lf 3506497))) (node (node (node (lf 4630618117) (lf 126452897726475) (lf 4630618117) (lf 4630618117)) (node (lf 15369281699) (lf 8412535047308448284716) (lf 15369281699) (lf 15369281699)) (node (lf 46734412161093) (lf 1117009263874179144) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638077617) (lf 828743704692031500) (lf 15638077617) (lf 15638077617))) (node (node (lf 1302667) (lf 116553870163979) (lf 1302667) (lf 1302667)) (node (lf 26941055082509) (lf 864790088797077556) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 9150566962934502342742) (lf 5436465223) (lf 5436465223)) (node (lf 2089087) (lf 891813891221798932) (lf 2089087) (lf 2089087))) (node (node (lf 10256777044239291965446) (lf 1117009263874179083) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282388627) (lf 8043645207327418089526) (lf 12282388627) (lf 12282388627)) (node (lf 1761493) (lf 1103490771363348516) (lf 1761493) (lf 1761493)) (node (lf 3440925) (lf 828753601907441700) (lf 3440925) (lf 3440925))) (node (node (lf 2214846487) (lf 1026906483658801180) (lf 2214846487) (lf 2214846487)) (node (lf 12685058205) (lf 1117009263874179130) (lf 12685058205) (lf 12685058205)) (node (lf 6778806341) (lf 828750301493461000) (lf 6778806341) (lf 6778806341)) (lf 3440973))) (node (node (node (lf 319495) (lf 1026906483658555403) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 8486367059599694495788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 1144039658134208584) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023635) (lf 6272586616372495335436) (lf 2023635) (lf 2023635))) (node (node (lf 14026940553) (lf 1008911876090232843) (lf 14026940553) (lf 14026940553)) (node (lf 846773498580074636) (lf 98961147363380) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1513254010252525640) (lf 9372063002007264231514) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2105537) (lf 7231844335302459260950) (lf 2105537) (lf 2105537))) (node (node (lf 1515671) (lf 1035951066443415563) (lf 1515671) (lf 1515671)) (node (lf 9002857885867424645268) (lf 1144014369366573110) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 990912328639266970) (lf 16443179118) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162411) (lf 882809992917844030) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 1008892084880998428) (lf 1318945) (lf 1318945)) (node (lf 140200686117023) (lf 105558217130048) (lf 140200686117023) (lf 140200686117023)) (node (lf 61029942616103) (lf 7010510420318724866056) (lf 61029942616103) (lf 61029942616103)) (lf 3440987)))) (node (node (node (node (lf 286731) (lf 3482023) (lf 286731) (lf 286731)) (node (lf 8265006124671624773776) (lf 9371909845535072895004) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557105825) (lf 9150539929242110165056) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731273498697) (lf 891813890416492552) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1400971) (lf 864790088797028363) (lf 1400971) (lf 1400971)) (node (lf 11879620745) (lf 8265096202707324796972) (lf 11879620745) (lf 11879620745)) (node (lf 57729259986953) (lf 1117015860944044108) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986667575) (lf 882806691430170636) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 126450682888199) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 167129056133164) (lf 8043744285419708792884) (lf 167129056133164) (lf 167129056133164)) (node (lf 14698569923) (lf 1103509461182251016) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 828750302701420570) (lf 3293449) (lf 3293449))) (node (node (lf 981871590588432522) (lf 8486276978811053899804) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9076653869361651925158) (lf 9371972910223507357750) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523538511) (lf 5534689829625983565832) (lf 8523538511) (lf 8523538511)) (node (lf 3424567) (lf 891820485741428804) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 7896017206044386557996) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 9372062987713613070400) (lf 15235326147) (lf 15235326147)) (node (lf 1851562) (lf 8560181037701221892104) (lf 1851562) (lf 1851562))) (node (node (lf 385035) (lf 100064618414134) (lf 385035) (lf 385035)) (node (lf 32438747504683) (lf 9371981911925203976236) (lf 32438747504683) (lf 32438747504683)) (node (lf 981897982089117834) (lf 9371927890719907987540) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 25233924200) (lf 7010483405318030360596) (lf 25233924200) (lf 25233924200))) (node (node (lf 12147925125) (lf 136347495530503) (lf 12147925125) (lf 12147925125)) (node (lf 3691421747) (lf 9371981916323250487348) (lf 3691421747) (lf 3691421747)) (node (lf 5839052823) (lf 134702523662358) (lf 5839052823) (lf 5839052823)) (node (lf 3211543) (lf 7305649331493499338784) (lf 3211543) (lf 3211543))) (node (node (lf 103914654638221) (lf 819740899189112860) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622837) (lf 139646433034298) (lf 16711622837) (lf 16711622837)) (node (lf 6913024067) (lf 7231799291609604079624) (lf 6913024067) (lf 6913024067)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 85765799510027) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 94563100737580) (lf 12148056197) (lf 12148056197)) (node (lf 55531042021381) (lf 1117010363385823304) (lf 55531042021381) (lf 55531042021381)) (node (lf 15570960560) (lf 7453151215494289850380) (lf 15570960560) (lf 15570960560))) (node (node (lf 1433735) (lf 125351036928011) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 981883680853540916) (lf 97318390292645) (lf 97318390292645)) (node (lf 647243) (lf 8486529212276024311894) (lf 647243) (lf 647243)) (node (lf 140754603131070) (lf 7305793440084505690132) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 14429642899) (lf 1008923970718318603) (lf 14429642899) (lf 14429642899)) (node (lf 169328347856932) (lf 9371810780636921724982) (lf 169328347856932) (lf 169328347856932)) (node (lf 1843413) (lf 1103489671985922086) (lf 1843413) (lf 1843413)) (node (lf 3244321) (lf 855785095410728998) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 864776895194464284) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244527) (lf 1026938369496236090) (lf 35738356244527) (lf 35738356244527)) (node (lf 57731139018789) (lf 7453205256490795139080) (lf 57731139018789) (lf 57731139018789)) (lf 3260753))) (node (node (node (lf 1368199) (lf 819749693805658123) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 963864884029227052) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768226848774) (lf 1026937269984591948) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1728691) (lf 7305604284502109274124) (lf 1728691) (lf 1728691))) (node (node (lf 7674638256168252833928) (lf 1116998268757737479) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228259887) (lf 1008905279020531764) (lf 4228259887) (lf 4228259887)) (node (lf 15101206673) (lf 9371981940512506298464) (lf 15101206673) (lf 15101206673)) (node (lf 3195139) (lf 7674584207470803320854) (lf 3195139) (lf 3195139))) (node (node (lf 1319049) (lf 1035953267681312868) (lf 1319049) (lf 1319049)) (node (lf 65424633159703) (lf 9150539923744552026166) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832853149) (lf 134703328641092) (lf 14832853149) (lf 14832853149)) (node (lf 3309867) (lf 891820490707484740) (lf 3309867) (lf 3309867))) (node (node (lf 1297071879269629980) (lf 1026906483658948636) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1144019871287656622) (lf 1008911876090298432) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 108203214755541699262988326) (lf 7674593206973476683784) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3277151)))) (node (node (node (node (lf 548899) (lf 3506547) (lf 548899) (lf 548899)) (node (lf 6644080675) (lf 9371927859933582409756) (lf 6644080675) (lf 6644080675)) (node (lf 9445602264933595545776) (lf 8265123235300205346880) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638257893) (lf 101164197462024) (lf 15638257893) (lf 15638257893))) (node (node (lf 9887652997285959254020) (lf 954862082686615563) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15637717129) (lf 8412679162496524402732) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874249) (lf 1144039658134208588) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712130743) (lf 1044936278015803404) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190509573) (lf 139646433034247) (lf 46731190509573) (lf 46731190509573)) (node (lf 1450159) (lf 8265123228703135580212) (lf 1450159) (lf 1450159)) (node (lf 186922681647172) (lf 1103489670241091596) (lf 186922681647172) (lf 186922681647172)) (node (lf 3244301) (lf 828752501724708890) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 810733699665920028) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288719541) (lf 105558217064506) (lf 106115288719541) (lf 106115288719541)) (node (lf 12913288354633530064926) (lf 6493920521460625080328) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3440955))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 9150395803058917769260) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161633475) (lf 125351037075528) (lf 14161633475) (lf 14161633475)) (node (lf 827437) (lf 1044909887723470856) (lf 827437) (lf 827437))) (node (node (lf 647199) (lf 1026920777309929483) (lf 647199) (lf 647199)) (node (lf 11611234467) (lf 819754093328646196) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 9371954912317672259668) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445854497302812360888) (lf 7231871355800711905300) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 117108525670533) (lf 963886874261880843) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959873587) (lf 954863182198292534) (lf 3959873587) (lf 3959873587)) (node (lf 14430134423) (lf 1103472079396962336) (lf 14430134423) (lf 14430134423)) (node (lf 3326231) (lf 7305703374689027883040) (lf 3326231) (lf 3326231))) (node (node (lf 6936696433977169445004) (lf 8412535038512355262492) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1414164371814629418) (lf 123151745384506) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789635) (lf 675614718278418440) (lf 15369789635) (lf 15369789635)) (lf 3342663))) (node (node (node (lf 13221601413) (lf 85767007469579) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 1144008871808286764) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 1117012562409111624) (lf 125908377182341) (lf 125908377182341)) (node (lf 974899) (lf 5903633720499123699724) (lf 974899) (lf 974899))) (node (node (lf 1695919) (lf 105562176553024) (lf 1695919) (lf 1695919)) (node (lf 103915460059277) (lf 1116991671687921716) (lf 103915460059277) (lf 103915460059277)) (node (lf 909391) (lf 9372062999808240975958) (lf 909391) (lf 909391)) (node (lf 17249067257) (lf 8560181044298291658772) (lf 17249067257) (lf 17249067257))) (node (node (lf 118209782145171) (lf 1008926169741606923) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996995749) (lf 1144014369366540342) (lf 103915996995749) (lf 103915996995749)) (node (lf 1794139) (lf 134702523875376) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 936849888703545382) (lf 3195173) (lf 3195173))) (node (node (lf 516127) (lf 8265006121918684200988) (lf 516127) (lf 516127)) (node (lf 69823350956079) (lf 1026943867054456890) (lf 69823350956079) (lf 69823350956079)) (node (lf 128108474179749) (lf 6493992579054663139336) (lf 128108474179749) (lf 128108474179749)) (lf 3391829))) (node (node (node (lf 1188989884648439812) (lf 94563100622859) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8486322024707295297670) (lf 1116987273641525292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044291) (lf 981902372551442508) (lf 127008023044291) (lf 127008023044291)) (node (lf 2007253) (lf 828750301761896460) (lf 2007253) (lf 2007253))) (node (node (lf 3422724115) (lf 9060319304) (lf 3422724115) (lf 3422724115)) (node (lf 7449468971) (lf 963869282075770932) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 9372063007504822370404) (lf 6107603027) (lf 6107603027)) (node (lf 3260675) (lf 7674638250666331865110) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 1117018059967332363) (lf 1269787) (lf 1269787)) (node (lf 11437512780695877238806) (lf 8486466144289054965814) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008927827197329564) (lf 134703731294282) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3211569) (lf 107764488454212) (lf 3211569) (lf 3211569))) (node (node (lf 10805829789) (lf 7896161312436369653788) (lf 10805829789) (lf 10805829789)) (node (lf 1144019320927797406) (lf 954868679756578880) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 135805324288167) (lf 7305676339897124077576) (lf 135805324288167) (lf 135805324288167)) (lf 3440993))))) (node (node (node (node (node (lf 90117) (lf 3228009) (lf 90117) (lf 90117)) (node (lf 12953329821) (lf 9150539909450900865052) (lf 12953329821) (lf 12953329821)) (node (lf 175926222913568) (lf 1035933474257207360) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108013067185963174) (lf 7305703361494888349704) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1138699) (lf 1026915282369413164) (lf 1138699) (lf 1138699)) (node (lf 12416589991) (lf 1008900880974053420) (lf 12416589991) (lf 12416589991)) (node (lf 1035945575865442438) (lf 1144031961552699468) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8121147479) (lf 7453232280287582666764) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 119855827861576) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 1116991671688069172) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 1103469878763061256) (lf 14430150867) (lf 14430150867)) (node (lf 3514795) (lf 7305766419586253045782) (lf 3514795) (lf 3514795))) (node (node (lf 120407194837147) (lf 1117019160485757030) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107859607) (lf 9371927874227233570870) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510272591) (lf 5682227753418909384712) (lf 6510272591) (lf 6510272591)) (node (lf 3391797) (lf 111063023337546) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 8486529180390187106332) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 8486511185782886891584) (lf 1597507) (lf 1597507)) (node (lf 16712016103) (lf 8560145008904202862600) (lf 16712016103) (lf 16712016103))) (node (node (lf 95118293049477) (lf 1035926877187244043) (lf 95118293049477) (lf 95118293049477)) (node (lf 828759099600830600) (lf 9371927868729675431980) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663051) (lf 8265105231896812109908) (lf 1663051) (lf 1663051)) (node (lf 16577781943) (lf 828744804740546580) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 119852807847947) (lf 10537312403) (lf 10537312403)) (node (lf 12953460909) (lf 8412724202890844700724) (lf 12953460909) (lf 12953460909)) (node (lf 14832804037) (lf 1103478675661520916) (lf 14832804037) (lf 14832804037)) (node (lf 3260687) (lf 855785094605422618) (lf 3260687) (lf 3260687))) (node (node (lf 1279039888305586188) (lf 8412526031313100505116) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953526455) (lf 1116998268757737530) (lf 12953526455) (lf 12953526455)) (node (lf 123709890896033) (lf 8559955857719852957704) (lf 123709890896033) (lf 123709890896033)) (lf 3375425))) (node (node (node (lf 4630585349) (lf 116557292929035) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927599370608644) (lf 819749695282135084) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 46734143692867) (lf 1008922871206674504) (lf 46734143692867) (lf 46734143692867)) (node (lf 1648386740299874350) (lf 6124985642184786214924) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1302673) (lf 9060286522) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 8486322028001467220020) (lf 26941055131661) (lf 26941055131661)) (node (lf 12248998395249496195084) (lf 9372062998708729348180) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2007229) (lf 7305703368091958116372) (lf 2007229) (lf 2007229))) (node (node (lf 10256632915856606773254) (lf 1026937272333533268) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170915) (lf 864791188845625398) (lf 12148170915) (lf 12148170915)) (node (lf 1108003719927611542) (lf 134700912721952) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293467) (lf 7305793446681575456800) (lf 3293467) (lf 3293467))) (node (node (lf 8117414157133615890572) (lf 85767007715356) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953559213) (lf 981901273039798330) (lf 12953559213) (lf 12953559213)) (node (lf 1859747) (lf 6051252706886319079432) (lf 1859747) (lf 1859747)) (lf 3195211))) (node (node (node (lf 1105927) (lf 981870486713761803) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 8043645201829859950636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026937276495052932) (lf 1144037459110920264) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023669) (lf 7674521151578461880332) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 954868683447631936) (lf 14026940557) (lf 14026940557)) (node (lf 792728653582860428) (lf 8412580087702768582708) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750412361) (lf 9150612001129799385178) (lf 53331750412361) (lf 53331750412361)) (node (lf 17249018081) (lf 6493974572352735019030) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237141) (lf 1026943869403299936) (lf 1237141) (lf 1237141)) (node (lf 9002857885867424759956) (lf 1026920777310109750) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 120960977617098) (lf 134703463465030) (lf 120960977617098) (lf 120960977617098)) (node (lf 3260711) (lf 891813892698193962) (lf 3260711) (lf 3260711))) (node (node (lf 12819095707) (lf 85767007830044) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372703) (lf 1117018059967332410) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892455) (lf 8560027915313891016712) (lf 1892455) (lf 1892455)) (lf 3359063)))) (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (node (lf 12953329809) (lf 8412679153700431380508) (lf 12953329809) (lf 12953329809)) (node (lf 106115691323553) (lf 8043735284817523802176) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108012517094375590) (lf 792708308590264328) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 614411) (lf 1144008871808172039) (lf 614411) (lf 614411)) (node (lf 15637880999) (lf 1144008871808434220) (lf 15637880999) (lf 15637880999)) (node (lf 40136939708425) (lf 1144034160575987788) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523800631) (lf 765688909849247756) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161207443) (lf 125353386082376) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 8412670159695316156468) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 1103489669972656136) (lf 14698602707) (lf 14698602707)) (node (lf 3211529) (lf 8560181045397803286550) (lf 3211529) (lf 3211529))) (node (node (lf 8043492070650799079562) (lf 774704902915325980) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015642742935) (lf 9371954895824997842998) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107619407) (lf 7231754255613330292744) (lf 6107619407) (lf 6107619407)) (node (lf 3522869) (lf 8560172060188781084734) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 9372062967922403770396) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 9150611986836148224064) (lf 13356277955) (lf 13356277955)) (node (lf 2040041) (lf 8560172030501967134728) (lf 2040041) (lf 2040041))) (node (node (lf 774704907479523466) (lf 1144013269854748683) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1044936280432230536) (lf 9150611975841031946284) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13893198019) (lf 8412697198885266473044) (lf 13893198019) (lf 13893198019)) (node (lf 206716307161192) (lf 7231817312605183361044) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117110136283283) (lf 125353386082380) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450129) (lf 8486529193584326639668) (lf 1450129) (lf 1450129)) (node (lf 5839151175) (lf 134700107415572) (lf 5839151175) (lf 5839151175)) (node (lf 3195157) (lf 1044936278955327514) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186389) (lf 819740897981153308) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526453) (lf 123151745351738) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214430625952) (lf 6124994647185017716744) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3522881))) (node (node (node (lf 2483200005) (lf 774704900767711243) (lf 2483200005) (lf 2483200005)) (node (lf 12148121765) (lf 9371765739143089799212) (lf 12148121765) (lf 12148121765)) (node (lf 55530505183301) (lf 1144030862041055304) (lf 55530505183301) (lf 55530505183301)) (node (lf 17248690353) (lf 7010429357724455305228) (lf 17248690353) (lf 17248690353))) (node (node (lf 1433739) (lf 117653516009483) (lf 1433739) (lf 1433739)) (node (lf 3288703013) (lf 98960878813236) (lf 3288703013) (lf 3288703013)) (node (lf 663631) (lf 9371927891819419615318) (lf 663631) (lf 663631)) (node (lf 8523735103) (lf 936849887495585812) (lf 8523735103) (lf 8523735103))) (node (node (lf 84023517546408279781031942) (lf 1144030862041055243) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 819754100241744018) (lf 8265006136212335362102) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1843415) (lf 1103509463061299236) (lf 1843415) (lf 1843415)) (node (lf 3490077) (lf 828759099465662500) (lf 3490077) (lf 3490077))) (node (node (lf 4228128799) (lf 1035913683047759900) (lf 4228128799) (lf 4228128799)) (node (lf 12684992669) (lf 1144030862041055290) (lf 12684992669) (lf 12684992669)) (node (lf 6778806309) (lf 7010483398720960593928) (lf 6778806309) (lf 6778806309)) (lf 3178833))) (node (node (node (lf 581639) (lf 1035913683047514123) (lf 581639) (lf 581639)) (node (lf 12282290339) (lf 9371810775139363586092) (lf 12282290339) (lf 12282290339)) (node (lf 56630687899719) (lf 1144040757645852744) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023603) (lf 828747003226963980) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 1026926274868150279) (lf 11879587985) (lf 11879587985)) (node (lf 1433647) (lf 954862082686779444) (lf 1433647) (lf 1433647)) (node (lf 1513262256791076940) (lf 8486529217773582450784) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 17248821441) (lf 7305631311597431685142) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319061) (lf 1117015861950873696) (lf 1319061) (lf 1319061)) (node (lf 1499191) (lf 8043735279319965663286) (lf 1499191) (lf 1499191)) (node (lf 120410617757850) (lf 1103490773510832196) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195179) (lf 891817192172601406) (lf 3195179) (lf 3195179))) (node (node (lf 35736342749213) (lf 1026906483658915868) (lf 35736342749213) (lf 35736342749213)) (node (lf 140200551833775) (lf 954868679756546112) (lf 140200551833775) (lf 140200551833775)) (node (lf 57731273252903) (lf 7231871349203642138632) (lf 57731273252903) (lf 57731273252903)) (lf 3490139)))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 8265123215508996046876) (lf 1335331) (lf 1335331)) (node (lf 141300197695665) (lf 9371900858127027437632) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500755017) (lf 909828288926007304) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1663115) (lf 98965106786356) (lf 1663115) (lf 1663115)) (node (lf 15637815461) (lf 8412670155297269645356) (lf 15637815461) (lf 15637815461)) (node (lf 57729796874309) (lf 1144037459110920268) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114800375) (lf 891813890684928012) (lf 17114800375) (lf 17114800375))) (node (node (lf 1220629) (lf 126452897726536) (lf 1220629) (lf 1220629)) (node (lf 1369129474381430828) (lf 8412679166894570913844) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14698569875) (lf 134699302109192) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 7010483408616565243930) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 6715425576528734748700) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925142) (lf 9371981917422762115126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523538463) (lf 5682263782215928414216) (lf 8523538463) (lf 8523538463)) (lf 3522871))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 8043591158634331406380) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 116553870311496) (lf 13624729795) (lf 13624729795)) (node (lf 1654954) (lf 891787500392595464) (lf 1654954) (lf 1654954))) (node (node (lf 647179) (lf 100060658843659) (lf 647179) (lf 647179)) (node (lf 10994466657705893576714) (lf 819754092120686644) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921925) (lf 8412724220483030745172) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130793) (lf 7231844334202947633172) (lf 16712130793) (lf 16712130793))) (node (node (lf 14295408773) (lf 136347495530507) (lf 14295408773) (lf 14295408773)) (node (lf 3959857203) (lf 9372062981116543303732) (lf 3959857203) (lf 3959857203)) (node (lf 7986667543) (lf 1103489670912180246) (lf 7986667543) (lf 7986667543)) (node (lf 3227927) (lf 828753601639006240) (lf 3227927) (lf 3227927))) (node (node (lf 121506840682637) (lf 7822239228152575868956) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581241) (lf 116553870311482) (lf 1581241) (lf 1581241)) (node (lf 6913024035) (lf 7305586267904576503816) (lf 6913024035) (lf 6913024035)) (lf 3227975))) (node (node (node (lf 13221568645) (lf 864776894657298443) (lf 13221568645) (lf 13221568645)) (node (lf 15369412773) (lf 981879282807029804) (lf 15369412773) (lf 15369412773)) (node (lf 97926090784102505085681668) (lf 1144031961552699464) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17181573296) (lf 7674512144379207122956) (lf 17181573296) (lf 17181573296))) (node (node (lf 1695879) (lf 126450682773515) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 1008905279020417076) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 9150611998930776129622) (lf 7449731147) (lf 7449731147)) (node (lf 140754603131070) (lf 7674728321559367811092) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 12282224791) (lf 1035945568885194763) (lf 12282224791) (lf 12282224791)) (node (lf 169328347856916) (lf 100060658991158) (lf 169328347856916) (lf 169328347856916)) (node (lf 2040021) (lf 1103490771497566246) (lf 2040021) (lf 2040021)) (node (lf 3277089) (lf 882806693175001126) (lf 3277089) (lf 3277089))) (node (node (lf 253979) (lf 864776895462899740) (lf 253979) (lf 253979)) (node (lf 35738356244511) (lf 1035945568885194810) (lf 35738356244511) (lf 35738356244511)) (node (lf 6778560549) (lf 7674566185375712411656) (lf 6778560549) (lf 6778560549)) (lf 3293521))) (node (node (node (lf 1630343) (lf 94561892663307) (lf 1630343) (lf 1630343)) (node (lf 15503646887) (lf 981879282807144492) (lf 15503646887) (lf 15503646887)) (node (lf 98531217821735768159698950) (lf 1035944469373550668) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108019663920054450) (lf 7453178237092054122508) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1204243) (lf 1116998268757737483) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 1026919677798449204) (lf 7449485359) (lf 7449485359)) (node (lf 123159329751184) (lf 9372063005305799114848) (lf 123159329751184) (lf 123159329751184)) (node (lf 3219847) (lf 828753600967917590) (lf 3219847) (lf 3219847))) (node (node (lf 1515681) (lf 1035953265466703883) (lf 1515681) (lf 1515681)) (node (lf 11437260579116744491030) (lf 9371900852629469298742) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101305045) (lf 1103496271203270726) (lf 15101305045) (lf 15101305045)) (node (lf 3326251) (lf 909834889216999492) (lf 3326251) (lf 3326251))) (node (node (lf 1297089471455674396) (lf 1035913683047907356) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 1144019871287656606) (lf 1026926274868215872) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 128108608643271) (lf 8560036922513145774088) (lf 128108608643271) (lf 128108608643271)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 8412724189696705167388) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595545760) (lf 8412697187890150195264) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136904835916005) (lf 7231979435594699227144) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9887797112474035109892) (lf 963869282075574283) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12416589961) (lf 8486466138791496826924) (lf 12416589961) (lf 12416589961)) (node (lf 12101532530700077023300) (lf 1117019159478976588) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 17114783975) (lf 7305766414088694906892) (lf 17114783975) (lf 17114783975))) (node (node (lf 46732801187861) (lf 139647037456456) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460911) (lf 8412697181293080428596) (lf 12953460911) (lf 12953460911)) (node (lf 186922681647124) (lf 1103490769752735756) (lf 186922681647124) (lf 186922681647124)) (node (lf 3326221) (lf 828753601236353050) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 810733699934355484) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416639157) (lf 954868679756480570) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 828743704423596040) (lf 1843297) (lf 1843297)) (lf 3506491))) (node (node (node (lf 1089541) (lf 100064618266635) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 9371756731943835041836) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 126450682921032) (lf 15235375299) (lf 15235375299)) (node (lf 630829) (lf 5534689831825006821388) (lf 630829) (lf 630829))) (node (node (lf 647215) (lf 1035927976698888203) (lf 647215) (lf 647215)) (node (lf 11745452195) (lf 7822239241346715402292) (lf 11745452195) (lf 11745452195)) (node (lf 5167996941) (lf 8486529211176512684116) (lf 5167996941) (lf 5167996941)) (node (lf 2105589) (lf 7305658332095684329492) (lf 2105589) (lf 2105589))) (node (node (lf 117110136348821) (lf 981901273039798283) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405347) (lf 981884780365168694) (lf 3691405347) (lf 3691405347)) (node (lf 16577650887) (lf 1103478676466827296) (lf 16577650887) (lf 16577650887)) (node (lf 3162395) (lf 855785095008075808) (lf 3162395) (lf 3162395))) (node (node (lf 8117288054694580748428) (lf 9150404801462079504412) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1414164371814629402) (lf 125351037075514) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789603) (lf 5903651732698609958920) (lf 15369789603) (lf 15369789603)) (lf 3408201))) (node (node (node (lf 11074183301) (lf 954848891969896476) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 864785691287486508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125358554259650) (lf 1144034160575987784) (lf 125358554259650) (lf 125358554259650)) (node (lf 811091) (lf 828744804203675660) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581133446) (lf 105557948629003) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 1144013269854797876) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 8412724223781565628506) (lf 14027448523) (lf 14027448523)) (node (lf 2105599) (lf 8560226080294565445652) (lf 2105599) (lf 2105599))) (node (node (lf 118209782210711) (lf 1026940568519524363) (lf 118209782210711) (lf 118209782210711)) (node (lf 103915996995733) (lf 954863182198439990) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107521051) (lf 1103489672657010736) (lf 6107521051) (lf 6107521051)) (node (lf 3227941) (lf 1044936279760633894) (lf 3227941) (lf 3227941))) (node (node (lf 10805829787) (lf 8412580074508629049372) (lf 10805829787) (lf 10805829787)) (node (lf 34638576148527) (lf 1035951066443415610) (lf 34638576148527) (lf 34638576148527)) (node (lf 1099005867797004484) (lf 828752500516749320) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3424597))) (node (node (node (lf 1188989884648439812) (lf 94567328743468) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11879637157) (lf 1144008871808401452) (lf 11879637157) (lf 11879637157)) (node (lf 127008023109831) (lf 1008923970718318668) (lf 127008023109831) (lf 127008023109831)) (node (lf 2007221) (lf 7010483400919983849484) (lf 2007221) (lf 2007221))) (node (node (lf 5570207763) (lf 116557292929096) (lf 5570207763) (lf 5570207763)) (node (lf 4228243495) (lf 981883680853688372) (lf 4228243495) (lf 4228243495)) (node (lf 5704933443) (lf 9372063008604333998182) (lf 5704933443) (lf 5704933443)) (node (lf 3293443) (lf 882806692101259286) (lf 3293443) (lf 3293443))) (node (node (lf 32437539397651) (lf 1117018061242564708) (lf 32437539397651) (lf 32437539397651)) (node (lf 11437512784544503480342) (lf 9371909859828724056118) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510305367) (lf 1103509466014089296) (lf 6510305367) (lf 6510305367)) (node (lf 3244337) (lf 936857586492899398) (lf 3244337) (lf 3244337))) (node (node (lf 106113677910173) (lf 8043735265026314502172) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 963875879145537600) (lf 1581121) (lf 1581121)) (node (lf 128108608413863) (lf 7674611221371986198536) (lf 128108608413863) (lf 128108608413863)) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 155653) (lf 155653)) (node (lf 15100813469) (lf 9371900838335818137628) (lf 15100813469) (lf 15100813469)) (node (lf 106115691421881) (lf 1116998268757835840) (lf 106115691421881) (lf 106115691421881)) (node (lf 1044962122311188646) (lf 7453277314084833198088) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 106507) (lf 1035922479140667403) (lf 106507) (lf 106507)) (node (lf 11879637129) (lf 1026915279751970860) (lf 11879637129) (lf 11879637129)) (node (lf 8486466157489704943750) (lf 1008926169741606988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121147447) (lf 828755799320117260) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 119852807815179) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 1144013269854945332) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 1103473177297993736) (lf 14698586323) (lf 14698586323)) (node (lf 3547567) (lf 7305793441184017317910) (lf 3547567) (lf 3547567))) (node (node (lf 120407060603027) (lf 1117019159478976523) (lf 120407060603027) (lf 120407060603027)) (node (lf 135802102669479) (lf 8412724203990356328502) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523620439) (lf 5903588682303826657288) (lf 8523620439) (lf 8523620439)) (node (lf 3424565) (lf 1044949475108126800) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 9150611967044938924060) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 9150593972437638709312) (lf 4765294659) (lf 4765294659)) (node (lf 16712016101) (lf 855758703373565960) (lf 16712016101) (lf 16712016101))) (node (node (lf 6346382602072256233604) (lf 1116991672695062580) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1044936280432230564) (lf 8412724198492798189612) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 99739700883462732043010058) (lf 8412679184486756958292) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577650871) (lf 7231799298206673846292) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147925139) (lf 123151745384455) (lf 12147925139) (lf 12147925139)) (node (lf 11879686289) (lf 8486511179185817124916) (lf 11879686289) (lf 11879686289)) (node (lf 14295802005) (lf 134702523645972) (lf 14295802005) (lf 14295802005)) (node (lf 3293455) (lf 891813891624452122) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397525) (lf 8486313007608072929308) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515703) (lf 5100863546) (lf 1515703) (lf 1515703)) (node (lf 17248821457) (lf 666607519023661064) (lf 17248821457) (lf 17248821457)) (lf 3408193))) (node (node (node (lf 1409392645) (lf 117656804573195) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 8043600165833586163756) (lf 11611185315) (lf 11611185315)) (node (lf 55530236715075) (lf 1026937269984591944) (lf 55530236715075) (lf 55530236715075)) (node (lf 13503584176538181550126) (lf 6272559594774731063308) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433745) (lf 5100748807) (lf 1433745) (lf 1433745)) (node (lf 3288703019) (lf 9150404814656219037748) (lf 3288703019) (lf 3288703019)) (node (lf 1695823) (lf 8265123247394833252438) (lf 1695823) (lf 1695823)) (node (lf 1810621) (lf 855785094202769428) (lf 1810621) (lf 1810621))) (node (node (lf 10256777031044682629126) (lf 1026937269984591883) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12148170899) (lf 864791189114060854) (lf 12148170899) (lf 12148170899)) (node (lf 15101255893) (lf 134702523777060) (lf 15101255893) (lf 15101255893)) (node (lf 3375389) (lf 7674737335355692335136) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 954848888547131420) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 1008922871206674490) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 6125039683181291503624) (lf 1876069) (lf 1876069)) (lf 3244363))) (node (node (node (lf 73735) (lf 1008892084880637963) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 8265006130714777223212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125358554259588) (lf 1035953265466703944) (lf 125358554259588) (lf 125358554259588)) (node (lf 2007267) (lf 675616917301673996) (lf 2007267) (lf 2007267))) (node (node (lf 10805715081) (lf 963875879145439243) (lf 10805715081) (lf 10805715081)) (node (lf 846773498580123788) (lf 9150449850652492824628) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750395977) (lf 9371972930014716657754) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018049) (lf 828750302432985110) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319063) (lf 1026943867054456843) (lf 1319063) (lf 1319063)) (node (lf 9002839869819446395028) (lf 1035927976699068470) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 120960977617050) (lf 134704134553680) (lf 120960977617050) (lf 120960977617050)) (node (lf 3309863) (lf 882806693846089776) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 954848888547246108) (lf 12819095703) (lf 12819095703)) (node (lf 140200686117047) (lf 1144039658134208570) (lf 140200686117047) (lf 140200686117047)) (node (lf 57731273482311) (lf 6494001586253917896712) (lf 57731273482311) (lf 57731273482311)) (lf 3359067)))) (node (node (node (node (lf 548871) (lf 3309935) (lf 548871) (lf 548871)) (node (lf 15101075617) (lf 8486466129995403804700) (lf 15101075617) (lf 15101075617)) (node (lf 141300197744801) (lf 8265096213702441074752) (lf 141300197744801) (lf 141300197744801)) (node (lf 1908841) (lf 855785093397463048) (lf 1908841) (lf 1908841))) (node (node (lf 1155211) (lf 819754091852234763) (lf 1155211) (lf 1155211)) (node (lf 15637733513) (lf 7896161321232462676012) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874311) (lf 1026943867054456908) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798679) (lf 828759097855049740) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 125351037042699) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 9150539922645040398388) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1103490769484300296) (lf 14430134467) (lf 14430134467)) (node (lf 3227913) (lf 8560226081394077073430) (lf 3227913) (lf 3227913))) (node (node (lf 981871590655615114) (lf 7822194192156302082076) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 135802505322663) (lf 8486529194683838267446) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523571287) (lf 7305541231908302716936) (lf 8523571287) (lf 8523571287)) (node (lf 3359031) (lf 7674737351848366751806) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 810742495758942252) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 9371972915721065496640) (lf 13624713411) (lf 13624713411)) (node (lf 15235375275) (lf 882780301137838088) (lf 15235375275) (lf 15235375275))) (node (node (lf 774704907278172292) (lf 100059450884107) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1044936280432214152) (lf 9371972904725949218860) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14698537163) (lf 8486484175180238897236) (lf 14698537163) (lf 14698537163)) (node (lf 206716307161192) (lf 7305604288900155785236) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12147990677) (lf 125353654517836) (lf 12147990677) (lf 12147990677)) (node (lf 12953460881) (lf 9150611980239078457396) (lf 12953460881) (lf 12953460881)) (node (lf 5839151127) (lf 1103469879702585366) (lf 5839151127) (lf 5839151127)) (node (lf 3227925) (lf 7453340374375221149722) (lf 3227925) (lf 3227925))) (node (node (lf 103914386186381) (lf 7084369465202851627036) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526453) (lf 125351037042746) (lf 12953526453) (lf 12953526453)) (node (lf 1859683) (lf 6493929528659879837704) (lf 1859683) (lf 1859683)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 810733698323546123) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 864785690750566444) (lf 11611185285) (lf 11611185285)) (node (lf 55531042054213) (lf 1026938369496236104) (lf 55531042054213) (lf 55531042054213)) (node (lf 17181769936) (lf 7231790286609372577804) (lf 17181769936) (lf 17181769936))) (node (node (lf 1695883) (lf 119852807700491) (lf 1695883) (lf 1695883)) (node (lf 3288702989) (lf 98961147248692) (lf 3288702989) (lf 3288702989)) (node (lf 7449747535) (lf 8412724221582542372950) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884563640382) (lf 1044936278552674324) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10671546515) (lf 981902372551442443) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 8412580088802280210486) (lf 1482805) (lf 1482805)) (node (lf 2040023) (lf 1103478676869480486) (lf 2040023) (lf 2040023)) (node (lf 3178785) (lf 828755801064947750) (lf 3178785) (lf 3178785))) (node (node (lf 270367) (lf 1116978477548388380) (lf 270367) (lf 270367)) (node (lf 1564735) (lf 981902372551442490) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 7231844327605877866504) (lf 7047258181) (lf 7047258181)) (lf 3211601))) (node (node (node (lf 1122439) (lf 1116978477548142603) (lf 1122439) (lf 1122439)) (node (lf 15503515811) (lf 94563100852268) (lf 15503515811) (lf 15503515811)) (node (lf 98530627489893313900199942) (lf 1144050653250650184) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859795) (lf 7010456379322219577356) (lf 1859795) (lf 1859795))) (node (node (lf 14027071633) (lf 1026926274868150283) (lf 14027071633) (lf 14027071633)) (node (lf 3288719403) (lf 963869282075738164) (lf 3288719403) (lf 3288719403)) (node (lf 1513262256791076936) (lf 9150612004428334268512) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 3162371) (lf 7674566193072293806102) (lf 3162371) (lf 3162371))) (node (node (lf 1220745) (lf 1117015860944044043) (lf 1220745) (lf 1220745)) (node (lf 30239992635415) (lf 8265096208204882935862) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 1103496271069052996) (lf 15101305051) (lf 15101305051)) (node (lf 3244331) (lf 909831590682116158) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293663) (lf 1144000075715379228) (lf 53330676293663) (lf 53330676293663)) (node (lf 140200551833759) (lf 963875879145504832) (lf 140200551833759) (lf 140200551833759)) (node (lf 61029808365607) (lf 7305658325498614562824) (lf 61029808365607) (lf 61029808365607)) (lf 3539291)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 8412697168098940895260) (lf 2617548835) (lf 2617548835)) (node (lf 141300197630113) (lf 8043744292016778559552) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500738633) (lf 936849886690279432) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 98961147199495) (lf 1155085) (lf 1155085)) (node (lf 12416491657) (lf 9150539918246993887276) (lf 12416491657) (lf 12416491657)) (node (lf 44535120437257) (lf 1035953265466703948) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712130791) (lf 909828289194442764) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122323) (lf 126450682888203) (lf 46732801122323) (lf 46732801122323)) (node (lf 167130062790702) (lf 8486466143189543338036) (lf 167130062790702) (lf 167130062790702)) (node (lf 1744981) (lf 1103463281961631756) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 7231844337501482516506) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236565) (lf 810733698726395932) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076626847213796245654) (lf 9372062982216054931510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913153246644708950046) (lf 5903624711100845686792) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3359035))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 8264952087519248678956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 119852807848008) (lf 14161600707) (lf 14161600707)) (node (lf 15168258218) (lf 909801898902110216) (lf 15168258218) (lf 15168258218))) (node (node (lf 385031) (lf 1008906381149601846) (lf 385031) (lf 385031)) (node (lf 10994520702000933650442) (lf 7084369478396991160372) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921869) (lf 8486511196778003169364) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130745) (lf 7305631310497920057364) (lf 16712130745) (lf 16712130745))) (node (node (lf 14295670933) (lf 139646433067015) (lf 14295670933) (lf 14295670933)) (node (lf 3557187619) (lf 100060390441014) (lf 3557187619) (lf 3557187619)) (node (lf 12618104419007622332438) (lf 1103509462121775126) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277079) (lf 7305658338692754096160) (lf 3277079) (lf 3277079))) (node (node (lf 103914386137229) (lf 8043600157037493141532) (lf 103914386137229) (lf 103914386137229)) (node (lf 2039993) (lf 117653516156986) (lf 2039993) (lf 2039993)) (node (lf 15504023779) (lf 7674521149379438624776) (lf 15504023779) (lf 15504023779)) (lf 3260743))) (node (node (node (lf 10000375941) (lf 85770967253020) (lf 10000375941) (lf 10000375941)) (node (lf 15369281669) (lf 1008900880973905964) (lf 15369281669) (lf 15369281669)) (node (lf 97926681079912863791333380) (lf 1008926169741606984) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140753059315888) (lf 8559955859918876213260) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 1433759) (lf 136347495383051) (lf 1433759) (lf 1433759)) (node (lf 103915460059301) (lf 1026919677798334516) (lf 103915460059301) (lf 103915460059301)) (node (lf 647239) (lf 9371972927815693402198) (lf 647239) (lf 647239)) (node (lf 17181958334) (lf 8560172037099036901396) (lf 17181958334) (lf 17181958334))) (node (node (lf 14429708439) (lf 1117010363385823243) (lf 14429708439) (lf 14429708439)) (node (lf 1387137825643986964) (lf 1008906378532159542) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 2040033) (lf 1103509463195516966) (lf 2040033) (lf 2040033)) (node (lf 3293473) (lf 891813892429758502) (lf 3293473) (lf 3293473))) (node (node (lf 4228112407) (lf 7822284264148849655836) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956091) (lf 1026940568519524410) (lf 69823350956091) (lf 69823350956091)) (node (lf 13134550210374361710628) (lf 8560009900915381501960) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3342673))) (node (node (node (lf 1122313) (lf 94567060275244) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 1008900880974020652) (lf 127005875298467) (lf 127005875298467)) (node (lf 118211393151171) (lf 1117009263874179148) (lf 118211393151171) (lf 118211393151171)) (node (lf 2040053) (lf 8559982881516640485388) (lf 2040053) (lf 2040053))) (node (node (lf 1543675923) (lf 1144019866924613643) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 1144013269854912564) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 9150621013826612281444) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 7305658333195195957270) (lf 3227907) (lf 3227907))) (node (node (lf 1515657) (lf 1117018059967332359) (lf 1515657) (lf 1515657)) (node (lf 11437512784544503578662) (lf 8265105215404137693238) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101304989) (lf 1103509465343000646) (lf 15101304989) (lf 15101304989)) (node (lf 3457325) (lf 936856486981271620) (lf 3457325) (lf 3457325))) (node (node (lf 10625756967207516225564) (lf 1116978477548535836) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1144019871287591070) (lf 1035933474257174592) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 128108608643239) (lf 828755799051681800) (lf 128108608643239) (lf 128108608643239)) (lf 3342687)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 3422871587) (lf 8486511165991677591580) (lf 3422871587) (lf 3422871587)) (node (lf 9445602264933595480224) (lf 9150566950839874437184) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15638257893) (lf 7305766411889671651336) (lf 15638257893) (lf 15638257893))) (node (node (lf 9887797121270128132100) (lf 981883680853491723) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 15637881009) (lf 8265123224305089069100) (lf 15637881009) (lf 15637881009)) (node (lf 12101532526851584983048) (lf 1144040757645852748) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 17114783959) (lf 7453340366678639755276) (lf 17114783959) (lf 17114783959))) (node (node (lf 46732801122309) (lf 116557292929100) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953460909) (lf 8486484157588052852788) (lf 12953460909) (lf 12953460909)) (node (lf 1531270608053633044) (lf 1103496267310956556) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162383) (lf 828755800259641370) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305635348) (lf 7822230220953321111580) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12416639157) (lf 981890277923356730) (lf 12416639157) (lf 12416639157)) (node (lf 6510223393) (lf 7231790284410349322248) (lf 6510223393) (lf 6510223393)) (lf 3522875))) (node (node (node (lf 872488965) (lf 105562176487435) (lf 872488965) (lf 872488965)) (node (lf 55528894275589) (lf 819749694074175532) (lf 55528894275589) (lf 55528894275589)) (node (lf 8338874188302428700867) (lf 136347495530568) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826438291535) (lf 5682263784414951669772) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9961593105864873558022) (lf 1116992771199516683) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 783720904639398026) (lf 8043600170231632674868) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448837) (lf 9150611997831264501844) (lf 5436448837) (lf 5436448837)) (node (lf 2105565) (lf 747678909386244116) (lf 2105565) (lf 2105565))) (node (node (lf 117110136283269) (lf 1008922871206674439) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959840803) (lf 1008906378532044854) (lf 3959840803) (lf 3959840803)) (node (lf 14430036119) (lf 1103489671583268896) (lf 14430036119) (lf 14430036119)) (node (lf 3195163) (lf 882806692772347936) (lf 3195163) (lf 3195163))) (node (node (lf 8117414157133615939732) (lf 9371765730346996776988) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1414164371814563866) (lf 126450682921018) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1892579) (lf 828747002958528520) (lf 1892579) (lf 1892579)) (lf 3457353))) (node (node (node (lf 13221666949) (lf 954848888546885643) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 864785691555921964) (lf 1368103) (lf 1368103)) (node (lf 116561454579844) (lf 1026943867054456904) (lf 116561454579844) (lf 116561454579844)) (node (lf 811059) (lf 7010438364923710062604) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 105558217064459) (lf 9731940489) (lf 9731940489)) (node (lf 103915728511117) (lf 864790089602433076) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448519) (lf 8486511200076538052698) (lf 14027448519) (lf 14027448519)) (node (lf 17249067233) (lf 828747003898052630) (lf 17249067233) (lf 17249067233))) (node (node (lf 7896026205551422750854) (lf 1035947767908483083) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 99517816152213) (lf 963870381587398710) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558295504352788506) (lf 1103509463866605616) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309861) (lf 101166210727974) (lf 3309861) (lf 3309861))) (node (node (lf 10805829783) (lf 8486367050803601473564) (lf 10805829783) (lf 10805829783)) (node (lf 69823216705591) (lf 1117015860944044090) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099005867797004452) (lf 7010501413119470108680) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3473749))) (node (node (node (lf 145140366778374) (lf 954857684640038923) (lf 145140366778374) (lf 145140366778374)) (node (lf 12416508069) (lf 954857684640301100) (lf 12416508069) (lf 12416508069)) (node (lf 963883583311200390) (lf 1026938369496236108) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2023543) (lf 7231844329804901122060) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 117653516124167) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 1008905279020564532) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 1103458883646619656) (lf 5704933395) (lf 5704933395)) (node (lf 3318163) (lf 891813891356016662) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 1144039658134208519) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091763) (lf 8265123229802647207990) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510305359) (lf 134705744560232) (lf 6510305359) (lf 6510305359)) (node (lf 3309873) (lf 1044943977549987910) (lf 3309873) (lf 3309873))) (node (node (lf 123705863954589) (lf 8265096193911231774748) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356162593) (lf 981890277923455040) (lf 35738356162593) (lf 35738356162593)) (node (lf 127008828350631) (lf 828759097586614280) (lf 127008828350631) (lf 127008828350631)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 286725) (lf 286725)) (node (lf 106113677893777) (lf 8043744272225569259548) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421857) (lf 1144019866924712000) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076843046387410583718) (lf 7674638242969750470664) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 221195) (lf 1116987274648551468) (lf 221195) (lf 221195)) (node (lf 15637815463) (lf 1035922479140929580) (lf 15637815463) (lf 15637815463)) (node (lf 44535120453701) (lf 1026940568519524428) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523800679) (lf 7010528436916257636364) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 123154362794056) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 8043735278220454035508) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 1103478674856214536) (lf 14295916739) (lf 14295916739)) (node (lf 3383707) (lf 7674728322658879438870) (lf 3383707) (lf 3383707))) (node (node (lf 120407194820755) (lf 1144040757645852683) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642841255) (lf 8486511180285328752694) (lf 105015642841255) (lf 105015642841255)) (node (lf 8523620431) (lf 6272523563778688778248) (lf 8523620431) (lf 8523620431)) (node (lf 3473717) (lf 7305793463174249873470) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 9371972895929856196636) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 9371954901322555981888) (lf 5033730115) (lf 5033730115)) (node (lf 1908965) (lf 7305793433487435923464) (lf 1908965) (lf 1908965))) (node (node (lf 702640716170477700) (lf 1116991671687872523) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1044931881714614408) (lf 9371954890327439704108) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12175202411205714526218) (lf 9150548947436481200212) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 9372063017957162926262) (lf 7305586274501646270484) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14295408787) (lf 123151745384459) (lf 14295408787) (lf 14295408787)) (node (lf 12953460881) (lf 9150593965840568942644) (lf 12953460881) (lf 12953460881)) (node (lf 9003002017000365523092) (lf 1103489670777962516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326223) (lf 909828290133966874) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397517) (lf 9150395794262824747036) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622839) (lf 117653516124218) (lf 16711622839) (lf 16711622839)) (node (lf 15101206689) (lf 5903633718300100444168) (lf 15101206689) (lf 15101206689)) (lf 3440961))) (node (node (node (lf 2483134469) (lf 123154362793995) (lf 2483134469) (lf 2483134469)) (node (lf 12148056227) (lf 8264961094718503436332) (lf 12148056227) (lf 12148056227)) (node (lf 55531042021443) (lf 1035944469373550664) (lf 55531042021443) (lf 55531042021443)) (node (lf 17248886993) (lf 6493920523659648335884) (lf 17248886993) (lf 17248886993))) (node (node (lf 1695889) (lf 5100748811) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 9371765743541136310324) (lf 3020251173) (lf 3020251173)) (node (lf 5436465227) (lf 8412697199984778100822) (lf 5436465227) (lf 5436465227)) (node (lf 140753864720572) (lf 882806691967041556) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 10256777044238822162438) (lf 1035944469373550603) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12282388643) (lf 7822284278442500816950) (lf 12282388643) (lf 12282388643)) (node (lf 16711868629) (lf 1103489671851704356) (lf 16711868629) (lf 16711868629)) (node (lf 3391773) (lf 8560181050895361425440) (lf 3391773) (lf 3391773))) (node (node (lf 2214846491) (lf 981870486714007580) (lf 2214846491) (lf 2214846491)) (node (lf 12685058221) (lf 1026937269984591930) (lf 12685058221) (lf 12685058221)) (node (lf 7047258211) (lf 6493974564656153624584) (lf 7047258211) (lf 7047258211)) (lf 3391821))) (node (node (node (lf 188423) (lf 1026906483658555399) (lf 188423) (lf 188423)) (node (lf 10847144912193109417990) (lf 8412580083304722071596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1630279) (lf 1117018059967332424) (lf 1630279) (lf 1630279)) (node (lf 2023651) (lf 6125012663782550487052) (lf 2023651) (lf 2023651))) (node (node (lf 11879456905) (lf 981890277923356683) (lf 11879456905) (lf 11879456905)) (node (lf 846771849111306380) (lf 9371810779537410097204) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396644407632502292552) (lf 9371981937213971415130) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2105569) (lf 7010483406417541988374) (lf 2105569) (lf 2105569))) (node (node (lf 1237129) (lf 1035951068658057312) (lf 1237129) (lf 1237129)) (node (lf 9002857884217955877012) (lf 1116992771199696950) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 120960977551514) (lf 134705745166440) (lf 120960977551514) (lf 120960977551514)) (node (lf 3326247) (lf 891813893100847152) (lf 3326247) (lf 3326247))) (node (node (lf 855771900802187414) (lf 981870486714122268) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 140200686117039) (lf 1144050653250650170) (lf 140200686117039) (lf 140200686117039)) (node (lf 61029942616135) (lf 828753600028393480) (lf 61029942616135) (lf 61029942616135)) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3342703) (lf 155659) (lf 155659)) (node (lf 123708011454609) (lf 9150548916650155622428) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557171377) (lf 8412670166292385923136) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755045) (lf 882806691161735176) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1269899) (lf 98959939239947) (lf 1269899) (lf 1269899)) (node (lf 12416589989) (lf 8043735273822407524396) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453641) (lf 1035951066443415628) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798647) (lf 855785093665898508) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 125353654517832) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622125) (lf 9371900851529957670964) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 1103496267042521096) (lf 14430134419) (lf 14430134419)) (node (lf 3260681) (lf 6272613645666841002010) (lf 3260681) (lf 3260681))) (node (node (lf 981870491076804746) (lf 8412490002516081475612) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 7010591510958326464662) (lf 9150611981338590085174) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523571279) (lf 7674476113383164837896) (lf 8523571279) (lf 8523571279)) (node (lf 3408183) (lf 8560181067388035842110) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 15235080355) (lf 810742496027377708) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 9371981922920320254016) (lf 14161584323) (lf 14161584323)) (node (lf 1851594) (lf 7674737322161552801800) (lf 1851594) (lf 1851594))) (node (node (lf 253963) (lf 864791188308672523) (lf 253963) (lf 253963)) (node (lf 1400875) (lf 9150620983040286703660) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 9150566961834990714964) (lf 14698504387) (lf 14698504387)) (node (lf 25233924214) (lf 828750302298767380) (lf 25233924214) (lf 25233924214))) (node (node (lf 14295474325) (lf 126450682920971) (lf 14295474325) (lf 14295474325)) (node (lf 1466419) (lf 9371972909123995729972) (lf 1466419) (lf 1466419)) (node (lf 7986667591) (lf 1103478675795738646) (lf 7986667591) (lf 7986667591)) (node (lf 3162391) (lf 828752502127362080) (lf 3162391) (lf 3162391))) (node (node (lf 121506572230797) (lf 819740898920677404) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515701) (lf 126450682888250) (lf 1515701) (lf 1515701)) (node (lf 6913040483) (lf 828744803935240200) (lf 6913040483) (lf 6913040483)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 819740897712504843) (lf 4630814725) (lf 4630814725)) (node (lf 15369347237) (lf 94562832302124) (lf 15369347237) (lf 15369347237)) (node (lf 55531042086981) (lf 1035945568885194824) (lf 55531042086981) (lf 55531042086981)) (node (lf 17181769904) (lf 7305577262904345001996) (lf 17181769904) (lf 17181769904))) (node (node (lf 1302663) (lf 125351036928007) (lf 1302663) (lf 1302663)) (node (lf 11068262641749675245580) (lf 954862082686664756) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5302214727) (lf 9150593984532266614870) (lf 5302214727) (lf 5302214727)) (node (lf 17181958390) (lf 7305766418486741418004) (lf 17181958390) (lf 17181958390))) (node (node (lf 12282159251) (lf 1008923973335646294) (lf 12282159251) (lf 12282159251)) (node (lf 29140480991253) (lf 9150449851752004452406) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711950549) (lf 134702523793446) (lf 16711950549) (lf 16711950549)) (node (lf 3211553) (lf 828759099599880230) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 1144000075715264540) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 1008923970718318650) (lf 35738356244535) (lf 35738356244535)) (node (lf 7047258149) (lf 7305631303900850290696) (lf 7047258149) (lf 7047258149)) (lf 3244369))) (node (node (node (lf 1237127) (lf 810742494416699403) (lf 1237127) (lf 1237127)) (node (lf 12282355879) (lf 954857684640268332) (lf 12282355879) (lf 12282355879)) (node (lf 98531217785703672605851654) (lf 1008922871206674508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859763) (lf 7231817308207136849932) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 1035933474257109003) (lf 14027202705) (lf 14027202705)) (node (lf 3288719399) (lf 981883680853655604) (lf 3288719399) (lf 3288719399)) (node (lf 15101206735) (lf 9371972933313251541088) (lf 15101206735) (lf 15101206735)) (node (lf 3187075) (lf 8560009908611962896406) (lf 3187075) (lf 3187075))) (node (node (lf 1515669) (lf 1144037459110920203) (lf 1515669) (lf 1515669)) (node (lf 34638307581975) (lf 8412670160794827784246) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853205) (lf 1103509465208782916) (lf 14832853205) (lf 14832853205)) (node (lf 3260715) (lf 1044939579503476798) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293661) (lf 981870486714155036) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144030826654) (lf 981890277923422272) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808136231) (lf 7453232278088559411208) (lf 61029808136231) (lf 61029808136231)) (lf 3211615)))) (node (node (node (node (lf 548883) (lf 3424627) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 9150566931048665137180) (lf 2885984291) (lf 2885984291)) (node (lf 7121298999747529801888) (lf 8412679173491640680512) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1621353597059760200) (lf 1044936277747367944) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42334217805837) (lf 98961147199499) (lf 42334217805837) (lf 42334217805837)) (node (lf 15637880997) (lf 8043744281021662281772) (lf 15637880997) (lf 15637880997)) (node (lf 57729259970569) (lf 1117018059967332428) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712130775) (lf 936849886958714892) (lf 16712130775) (lf 16712130775))) (node (node (lf 29139004465157) (lf 136348502523976) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879702701) (lf 9150548929844295155764) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 134702523580428) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195149) (lf 7305631313796454940698) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236557) (lf 7084360458003596869660) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361651826838) (lf 105557948629050) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913288357932064948254) (lf 6124985639985762959368) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3391803))) (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 8412526040109193527340) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 123151745384520) (lf 15235342531) (lf 15235342531)) (node (lf 827469) (lf 8560226073697495678984) (lf 827469) (lf 827469))) (node (node (lf 385055) (lf 1008906378532012043) (lf 385055) (lf 385055)) (node (lf 11745468587) (lf 819754093060210740) (lf 11745468587) (lf 11745468587)) (node (lf 5167996997) (lf 9150593983432754987092) (lf 5167996997) (lf 5167996997)) (node (lf 16712016057) (lf 828753600833699860) (lf 16712016057) (lf 16712016057))) (node (node (lf 99516339626117) (lf 139646433067019) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187603) (lf 100060658876470) (lf 3557187603) (lf 3557187603)) (node (lf 14430134471) (lf 134700241633302) (lf 14430134471) (lf 14430134471)) (node (lf 3293463) (lf 828755800662294560) (lf 3293463) (lf 3293463))) (node (node (lf 121506572181645) (lf 8264961085922410414108) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638576050203) (lf 119852807847994) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876195) (lf 8559964864919107715080) (lf 1876195) (lf 1876195)) (lf 3293511))) (node (node (node (lf 11074117765) (lf 85770967285788) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 1026915279751823404) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182403) (lf 1026940568519524424) (lf 125908377182403) (lf 125908377182403)) (node (lf 974931) (lf 666609718046916620) (lf 974931) (lf 974931))) (node (node (lf 1695903) (lf 139646432919563) (lf 1695903) (lf 1695903)) (node (lf 95119232770189) (lf 1035926877187293236) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 9371981935014948159574) (lf 7449731143) (lf 7449731143)) (node (lf 17114775742) (lf 7674737328758622568468) (lf 17114775742) (lf 17114775742))) (node (node (lf 14429905047) (lf 1144031961552699403) (lf 14429905047) (lf 14429905047)) (node (lf 169328347742228) (lf 1026920777310076982) (lf 169328347742228) (lf 169328347742228)) (node (lf 136354475983060) (lf 134701315375142) (lf 136354475983060) (lf 136354475983060)) (node (lf 3326241) (lf 909828290939273254) (lf 3326241) (lf 3326241))) (node (node (lf 253975) (lf 8043645193033766928412) (lf 253975) (lf 253975)) (node (lf 69823350956087) (lf 1117012562409111610) (lf 69823350956087) (lf 69823350956087)) (node (lf 125909316706469) (lf 720650714552205320) (lf 125909316706469) (lf 125909316706469)) (lf 3375445))) (node (node (node (lf 145136138895364) (lf 94563100622855) (lf 145136138895364) (lf 145136138895364)) (node (lf 127005875364007) (lf 1026915279751938092) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486173379) (lf 1144030862041055308) (lf 127007486173379) (lf 127007486173379)) (node (lf 2007269) (lf 693631315811188748) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 5100863495) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 954862082686812212) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 9371981942711529554020) (lf 5839167571) (lf 5839167571)) (node (lf 3252619) (lf 7674593214670058078230) (lf 3252619) (lf 3252619))) (node (node (lf 828750302433935496) (lf 1117018060974129252) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11437512784544503578646) (lf 8412679167994082541622) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832803997) (lf 134703462858822) (lf 14832803997) (lf 14832803997)) (node (lf 3178801) (lf 1044942878038360132) (lf 3178801) (lf 3178801))) (node (node (lf 1297089473536073758) (lf 1144000075715411996) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 9371810785588483047582) (lf 1144019866924679232) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 135805324288199) (lf 7231889363602151653384) (lf 135805324288199) (lf 135805324288199)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 6644097059) (lf 9150593952646429409308) (lf 6644097059) (lf 6644097059)) (node (lf 9445602264933327044768) (lf 9371927879724791709760) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16712016103) (lf 7453340364479616499720) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887797121271134789642) (lf 1026919677798285319) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 15637815433) (lf 8412697176895033917484) (lf 15637815433) (lf 15637815433)) (node (lf 12101532530700077023240) (lf 1144050653250650188) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 17114783927) (lf 891789699415851020) (lf 17114783927) (lf 17114783927))) (node (node (lf 10182836931262867980292) (lf 116553870311435) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879686289) (lf 9150566944242804670516) (lf 11879686289) (lf 11879686289)) (node (lf 186922681532436) (lf 1103509461450686476) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211535) (lf 7674611231267590848538) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305635340) (lf 8043591149838238384156) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 136901614297269) (lf 1008911876090232890) (lf 136901614297269) (lf 136901614297269)) (node (lf 193520556703776) (lf 7305577260705321746440) (lf 193520556703776) (lf 193520556703776)) (lf 3277119))) (node (node (node (lf 1409359877) (lf 9060286475) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 7084369473998944649260) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613893) (lf 139646433067080) (lf 1613893) (lf 1613893)) (node (lf 69826438291503) (lf 5903624713299868942348) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187979) (lf 1144014369366392843) (lf 1187979) (lf 1187979)) (node (lf 1417261) (lf 8264961099116549947444) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 9371972926716181774420) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105533) (lf 828759098391920660) (lf 2105533) (lf 2105533))) (node (node (lf 7822230220957683957892) (lf 1008922871206674443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959840787) (lf 1026920777309962294) (lf 3959840787) (lf 3959840787)) (node (lf 16577650839) (lf 1103490771094913056) (lf 16577650839) (lf 16577650839)) (node (lf 3244315) (lf 891813892027105312) (lf 3244315) (lf 3244315))) (node (node (lf 8117414157133615939724) (lf 864776894657544220) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1414162721943142426) (lf 136347495530554) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007331) (lf 7231817306008113594376) (lf 15504007331) (lf 15504007331)) (lf 3490121))) (node (node (node (lf 13221798021) (lf 963856087935844363) (lf 13221798021) (lf 13221798021)) (node (lf 56628540137507) (lf 7822284272944942678060) (lf 56628540137507) (lf 56628540137507)) (node (lf 125357547602052) (lf 1035951066443415624) (lf 125357547602052) (lf 125357547602052)) (node (lf 679987) (lf 7231799293808627335180) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 105562445021248) (lf 10805715085) (lf 10805715085)) (node (lf 103915460010125) (lf 7822284277342989189172) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 9150593986731289870426) (lf 13893198023) (lf 13893198023)) (node (lf 17249067201) (lf 6051252714582900473878) (lf 17249067201) (lf 17249067201))) (node (node (lf 10805764245) (lf 1117012562409111563) (lf 10805764245) (lf 10805764245)) (node (lf 103915996881045) (lf 981884780365316150) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510733373595) (lf 134701986463792) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162407) (lf 7305793449980110340134) (lf 3162407) (lf 3162407))) (node (node (lf 12819112095) (lf 9150449837458353291292) (lf 12819112095) (lf 12819112095)) (node (lf 96114251522628260181950494) (lf 1144037459110920250) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1099004218327990436) (lf 7231862342004387381256) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490133))) (node (node (node (lf 1122437) (lf 981879282806915079) (lf 1122437) (lf 1122437)) (node (lf 11208532105) (lf 963864884029259820) (lf 11208532105) (lf 11208532105)) (node (lf 1035941177349128326) (lf 1035945568885194828) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523817079) (lf 7305631306099873546252) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570224147) (lf 117656804573256) (lf 5570224147) (lf 5570224147)) (node (lf 7449600047) (lf 1026919677798481972) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 1103463281693196296) (lf 6107619411) (lf 6107619411)) (node (lf 3326211) (lf 936849887629803542) (lf 3326211) (lf 3326211))) (node (node (lf 85231410240267290920763402) (lf 1144039658134208523) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 101717107957927) (lf 8412697182392592056374) (lf 101717107957927) (lf 101717107957927)) (node (lf 8523620443) (lf 5460866824533992112136) (lf 8523620443) (lf 8523620443)) (node (lf 3326257) (lf 108864000081990) (lf 3326257) (lf 3326257))) (node (node (lf 12953329823) (lf 8412670146501176623132) (lf 12953329823) (lf 12953329823)) (node (lf 175926223028272) (lf 1008911876090331200) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805189808295) (lf 7010555456314998652936) (lf 135805189808295) (lf 135805189808295)) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p29950 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11f23c3c4331f811dd60388f9680ef42c403b476b810e03dc0ca817e8e67170401c470d8e1a20743bd831483771e1c4088774837306ec36281b88e3f023415f80a88b171f2c27540bd8eda1dac40e882f0e661c7c05e8144890b01cc24240bd8b1602f23a0c6db0da9107e8508740882f107c35f8416a13b161454b473b905a1cea3b2c01b213a1d92874c0f50285118e01b8462a1cf053c088426580d20992391c7230179439607790e389ba036a82ed05d013943864d583d7137d437e24784e8a1bb0dbc82050038f621c2238ec0bd20061c7286dc31901b5436600290d780ca01da821d04301791f0e41787c2a1ab024418080da80f7019405e871d105a1c2403d8007203d0c9619280da801301940045045817a41140a24009801211b2869c0710606036a868c49509cd43360e880872199433e1b7902aa19b03f41b79076a19700f404e4725817a1c943f9880d0c89432626787b28013002403c47278e4e02f2863c06502893ee62ce8fb8a18b41e43e747b3892201943d950c38e3a02f2860c2bf0621407e80f8264902b20c440a8660a17f019485f407d80ca01f285fc04100ed42f6177902aa177019481c508d80ca423285cc3fd0629413e2ce84eca057019482787f30eca098c00a80072055413e03287110e6e413a821d04304cd1e7e405879ea16f411c39f47718fe61dc23dcc7a10f71417682e80bca16b1c7c05e4fb9817a13b47dc871ca167427c20150b1a0f607c2857c065013201e4856d0790e3142ae2bd8ceea153078c853c30507e942961ea83fe8f2f20c43cb50a380ca07240f88143208e1d42850c80b0edd41963ea87a10e350b6e04680e105b6419284fc8230f4d42763f986faa03b02f480e80788e071c0c3ef509b8cfe1ab23f3c8310fcd3fce823876c8f2b3fcc3ca4823904a208a84cc72501791f6641887d8a12f0ccc1a9509587fe1c1e3838794a12740241a8509186660d42847c1e307f1423624b804300f5422e4158f9ca1130ca420c508786a242163c587ad10561aba841c33907ba0eea840c33320ff0eec3ca8835103e1ab24c8c0dd132141d61999074a0fb01a43918763017a18f41345031856602f4818876a8ed320b43b44761903a1d8283dc75120f32074386506b80d241aa83bc067017a41140a546ef817a1c743778777062941d61a88fed077541ce41a87948def1d8437b880990121902838c0d707f141be1a88779a0121ab238bc7790e2d41b63b587798ef20c42835c03f00ed402e80586aca0d320bc38b50678c56193a832c0570149418e1799052a0c320bc3b55043a0861d8282fc2090841415e0349056a0bb1c744168714a07f0b241884991811a0144052475f9322269411d8a228dfb1d7c3b286ef0dfa1c243db903e8e431c8405e47b3817a1c7439086ef0dee1c243d9903fa07e01ea82dc81d0f6541663be8310a0af086c1325055885214c42395053817a1c7437790518eee0c42827c077000a050a826c7170ef320bc3bc504b8126136c06d5049a08a02f2820d0410179411e40e8732a08b1ccc821c81d0e4141063918fc702851df637e877ca07f0024237503d8502193a397c82d0e5d1bce03386f2a077019c020903980ee02f480ed01d0e1140de4058740a04f409c3af5035839e050a819c82d0ebd1cf6417873c8f6320b43d85031905e1c7a817c40b07e940b63a681f2831b023c0c646f381fa02f438e871f0e421bbc37986f70e9a1cf439981f3030215ec0a247358e6a202c3b1502b828601dc814c72f204f20b438450258e9e1cae417872aa0470ca421050218dfa1d9280fc765017a1bf43924191811e041c0c8501d905a1c7280dc0c3018a0fe27d3c08f03210fce33f8fa687e30fcc06a83f08f271b6c36847058e0a1e4a80cc3531fdb3fb43ca422d845a08bc33950178a3640563ef86af0e071c0c414501382ae0e52808c6810c261aaa807c17d033940363ef83330e061e241a94fe59fca1e52805c353201320843c1c8310f05401e41086ae9ff719ec7fd470190461c043d383fea00b0c341ff50038dde1f2c274500181da08427ffc4f70a353ff61e486c69ff70d041b14ff98cea1b8431586b89fef197c1a947a38cfe1aba383c7070f453fd63ed851a9fe71c1c3d184008f1b20d43c64ff18fb220c43fb4fef83de10023c2c78508021c043d3483390663fb641a87809fd70cc41a94817902e19823edc8250fb51f963f288350e893fa63f587fd0f353f9e41a87e49fcb20d440f47e3906a1f8a7f1c7491fc320943c24fdf865a0c6c06d4fdd878a1b1a7edc30905791fe641188250ff1176e33b85da9fb31b6435c4fd78d160f5c1ba4fd589ee14627e9c021006a11727e8c22505aa0af27dbc4331f6d3f3e188875f105a1dda7e6c6df1f970f0c3634fc980e611fc350847c9f8f202c39a4fc580e6137c7e1c47f0be617dc33940cd819a034c01c4229844e08a43394fc180e6137c23e4fbf898e13aa7dec0c1019e08427ddc0d504213ee641687ca9f6f024c26f84b08b5316a42d186c69f6b19ec12985e09f5f024c2168fae9f6713747d8c073085611fa7d7c4db09613eb626e847c9f570f2c3634fa984560af23ffc8310ffd3e9e3568fa58d9a3e8e40f8fa1906a20ca7cfc6830d5d3e7634286ae9f37141c28480389f330ce41e783b89f2f08ac18382789f2b13947c9c46b0935) (ReplayFast.packedGroup 6 0x464e37486c68f931b6c3e45191a3020d4a8c7c5bb0b7200e28c0c6590d5d45e62828562917719dc3634325810e02241e39178862f0c5c19248858c7622123e4c7c90fd2208c45d86cea2df0efc46948ef8aba25723e4c7c90cd21b3a3e4c6d5079a1f2443580870112234c367866311de0ef23e4d181128e022c042916f09c22454497844909861f243ed8fd52142254a8b7d16f12d245ec04380850b5607a40cf918f0e921b4c41188bb8d3e1a4c45d8f9d1309463e1e68087010a02240cf874511a641cc1de518d8d061abc8c5d09f08014606367916f12d245ec33c918112ba1594497869f0cce18ec44287410c623f340f182b707dd46264118f9c91df1a4c4c2916f12d245ec36383c911461e5c3d2869f1176021c1e68fdb0c1a1b1c32783c5061a0ffc4775183823606828c0d16f12d2021c045916b0aba251c27f854512a545ee043808b0ada15cc8c4516fa30645bc3cd87eb22f621ac042874b010e067c0f4917311de1b148c0888506460ecc210517b810e022c2bb8571231145be8b78087011245ec368518992ba45ac4a35187879a10028c1c97311a6460c4358087011219dc3639181110a0f1c7e688a311de0ccc8b983bf230b41cc3a25183a30625ce4b98637125d460e33b86c7079622148c0c63b125d45fe1848faca2fb16dc2ee517b879a0ef4469517991a6228c8bbc333077d45d618e8418a2e7021c042917183de067a8b7c693130a1a7c33e88bb11a6021c0448339077e45b63cc88230d5d45ae27c855ca11f0c2484746d78d3a1b5a3dbc0690f6e416c8108721002209928b4c08b09a61ff28b3c08d01be036a8b2c42b08f9458e02c80a6a2c31cbc38a515f833602628aec5bd0c5d456e2ba81c2a2b3010c245915788de45568018078a2a7142c2b1515183c2041c0c4514f8bce1902887c099221e07ca8a6c10d031101de1fe81cb00ed452e0ea836f02854526285856d0ac5451e02484bf013945160c4818d021e158a82cd0590e6d450e0d886c68e67170c39951418aee1b1a89fc69f0d9d44f621b84350ce5409e1e48360882b409c132423f847e1d7439b4411882a1044363513b89ba11fa89cc6dd0d9d44de2bd81f2a26b085485f902704c544ce33386b8a2630d041b04f83899a3e0a897c4cb0ff944b603781e501b5103e20786c6a25700f424a84bf215b01e4856809aa2531c4c3ea84eca24f10241f7502d8e5e40b2892c5b70bb5448e2f786f78dee415a875c2f50436022403487210ec243aa890c051014d192e32586c6a23f00f486b511d81b213ca88dc6df0da1446602a80a6a22f0f2c173505d842e0acc82e8240a22b1094236511380be1172888c1f30136443e834874ea21b16dc31a510b8e5a1c62884c72b0241441e39a8266a0f741ec0f9510586660ee2881c4bf013544060a290ff9f8e1be287ec4dd09e543ee32386c6a1f3038c0db80a6a1ef10ac22e50f5806e117a7e7cfcf04c943ce298814aa1e31ff481650ef8886048285bc145216e0602876c7f30c8543ae13190e986d60fba872d07900f143362ec82aa8b171ff42c550cb843641b6176906ca19341e486b50c781c602a2861d0590e2142f681490d6a0fb0bb483e50b9886210bc33950b1a1ae40a47ec50af8dba428634e86cea1030bb4160907d842e41b683682b2a0bb1d6c3b6505581da13ca827c4f908921462821c71701310e5e29e847c871f0e3c3358396817b075c05e46f383a61bca81dc08520b9407e034901ea06b01a48214fdb8d0a42027e2c2fd20f93f0e0398fc2906b022c86446fd80d61bf2418c1c9207520be2198fc4905b132c827482585e242e240ec2fb2199206e2689054903302148574817839243a2408c07321c9203e0e490c6901b072485e480b810a432a03cc06500f105fe043817e84c701a4131409d810a0272159c08905650606043818088df01ac2374099810a0262253c08b094d11b6035846c88e701ac239447180d611c2134c06904d1099e03482668297019c0a5414580ce05120a3c067028d052603381488287019c0a144a58116129204dc0850135027e042809e856b022415a44a9811612a2403c825102d1e4641287908f8f20c43e3474790621d1a37ac81d0de9200e40e88028eb720743ad472d903a1cb23fec82d21851bb641686ec8f8320b440347ad905a1f023d5c7ad0f551e763d6879c8f171eb43c547fb8ffa1fea3f5c7fd0fd51f7e3fe87de8f7f1ff43df474b8ffa1d2a400c81110011ef640887bc8dff20d437f47a18f42203a3fac7a10fe91f563d087d48fe71fcc40648058fe620123aec7f30eb91fc640587f08ea7202c3a946f1905e1bc23d7c82f0f5d1d6641787588cc3206c33048139032198237fc8130cc1006e37f801a8df71bec00d46f98df2006a37ac6f500351bc6378801a8ddb1bb400d407780ca01da7ecc0fd00ce40d23b5c1c70ed53f460488fda9f8319d47ec4fad81223f427d4c0731f5912c604984b0815b023405640a9811a02a22eec6770bb90d9633d836486cf19ec1b3427980e209e215ec09105793e5e0488fa888ff01cc23f415d80de0572053c08d014d029604680a48157023405545e18cee17822efc6770bbd149e33c852686c719ec1b143698cf60da21b0c67b06c11ae633a86b88317023c0c54189811e06220c7c08f031d12060398480890701cc241447d80e6)) (q (ReplayFast.packedGroup 6 0x122470749638c4e258a947c8210f063faa75ec07300da367c24c8ed924de49826d2c02b003a154422e4d99843e087437f4d978d561bfc40f47b580de01b46c881c900e2365c0398d9f00c619246cc8da51d7a135c2f787b508e6004c00b90448f6b1ed482d8fc70e42003c0a24e39891238a2716ce39091238b2946c5b50bb925c6309861512e11efe3df8828a5170bec86746098f060d5a302c6090cce1812944d289092e122c7be52899ee212447bb52879ef6122c7ba528581a64a0e06084f2a4a34944940c01308e549fe0da80a4a4fb43ec32582aaa4f743243e2527981820074053510b8336442a93bc1891e2f49dc78b81991cfd49de0cd81951ce149d635892738e063f52938c6db0d8d22ee36d88baa4df00ac00e926d8c4e117a824c36f05f64122935c6e91fb9496e10a924ea3cf1a6c92d4977839e479a452c0d1019e10141fb4887910e229411d89769b771e0c1a8488391061ac26c9cd851b2a35fc0cb8d929b0b49ac6c281991b7549ae0cd81951b05442e04d910b024149a682285491089386617e8e18a4cf01cc0368e11091a385a932c07300da368c2468d9ea43f3f0490f51578032001c8ab526380e601bc0368db7091a36ca7e0c6931f811156021807908aa1ebc385526180e6498424784951da14986039806d1b3e121c6ce5159884a456292fc2690e6a052a90fc0d1019e01c4037838f0d32487c1fa525d8f060d4a92dc07300e2182292cc5710d8d495e038806f06820e5292ac3b50d2618ac7e0525380e201bc1f2838e80131c3c3da848f0011494617787b6a49f0bbc80f46fd8dfa0992926c21524970bf413250e5a1ca1f3a924c6db0d9d491e21684b08da31a7c368524585e61c82921c06703ae4262920c43b0ce51506085854102b948fe0ea814aa16f073c07e8195216d48f68c586b0a47706ac3e4523982f20eea91bc7e5033d48d634d86cea4671a0435545038a0648c63528672a45f1bac7e5522d82ae1a9491351ff8cae19648ff522b8aea16aa8dac39d236948a634f83e52235489e285856322de150a912c1df238924be2ee85db00be24ba911c3d708013de67bc8e1909163dfa910cde71ea6122c7aa521f8dca1ae290ec87b011a024418e824b05c5486e1258368882b105403c5219812602443338634a42f1a6c3c952158f320eea496c093011e15c42b3487b925a21ea909c20d0841204e40987df0a3124b631d892ca423024c048910ca41f094c2ee520d8ada481a441c8210f06425a43dc87b01260244441520ba10a0d4a441c637221a220a902c3c5011a023c902520990421e0c84852078126023c2b352058aea08240df492d8126024431c892ca40713e428d51f98126023c2b791f8a4031e243ef8ffea3ff146c8fec35323f71e2c3f051f98a0a15a2754c3c71d513c4e1e1808d01223c4a496d10d125947ce04980910c653c4e18e82e49d53092c1734e7b9cf63aa2758c68523f139ee8f98eb1033239ea754cea91e2547de8fb8376a3f30ddc35791f78e0a20aa8cec67b233946b61e191aca3eb1b142104ea99d52066c73651f3832a065c72551f1a052050a8f7c059015108c611882330ce547b604482ed213147ae86383cb014d47a603482150dd9479e07e9044a3cb022c26887fca3c70bec0ec8720a3c304c41b451df81c20b4c05451dd83c60622763cecb092a3b1a8edc30105a2089415e51d99e7e3d9c7b591d783be0c148eac40b07dd24ae74c80451d9923e68ea88f9089a24aa8eac44f0892242a8e9c4b5096639328e8d18b1f39473e8aa846c86f703b406f8e5286e70dcc32c837a9d7b0bbc1798ebca39b00f425a809aa397156c25251c98f421dca0bfc1cf01fa05fa8e3d0c509d14716048830901b5470e07a80fd1c7947060868fa6a37f1e9420051bd807e435a822c067208946ee02f8038a3730bb410b82c1056546de26b85e708dd1c5e38b809ca2df137c8b75049839241240a451b586820f241b151b383c60c241f751b18a8a11728d7cfe10f4d46b618e8420a35704b41b1498784960d821d6c135075a0d8a4c2c5730d8d25a634c86250dc21ae24a9c50b0ac91f260808188827704ec4c287c90aaa25a23e4c13b130a1f244c3854d0b0a254a8cbc43f0a3145ee33a8946a2df10cc23f49738c521772232c24f1229116e22d802508c9251e37086c6925f10b422e49158c4a45f2477c8210f4504ee09d8972910b196c28c47c78fb2146209dc13b125d130e2828526864b0f541de413ba32e208419287e7027625a48bd867711450c963cb8325110904ee8cb88210fce1f1c09d84c3128e23bc4978449122925761d6836891df465c41087e7010e04ec3e384c3128e1f643cb808922de1462261c7c9130e022c04288ef0afe25742b78527087e245449784e5098546a60ab91a78d4a150a8d2c6a50725468e37491a18652193a8cfc33107ae0dda217c66d0bba176c02f842f08b946761e086c6a3370d041b2519987820d8a7fac7991fc2425a469c6a502ae0e4a451c6e70d8d21ae2db862e8277044c09d9199128d04ee0898087010a04ec43581a10e92208c8cb413b82261f244c3867f0276228c35788210f06425c46948ef810e022c27a850511dd1fa6043808b22d613e47fa87e8a333021c044919710421e5c3ec851b22df197c8b751978f921e8c4c350238dd2408a8cac30907e9) (ReplayFast.packedGroup 6 0x3d143dd84f292c7030400e80a88a670a747a3444180e601bc77580f500e23cd401f80630056007473f808512c614cc38c809b051e3cc485f82150e161bc4395844102423d0c28a845c92c701cc0c989631e2d25ae0ea928a92c7009c067818889c7103c03980f91e7e0db4067802709c6064c93b840f06da03e40398f3f09c6064c0388f3520d61c443be82ef0182007486080a489c701cc0378eeb01ea01c479a906b0e121c2c395803f024214549498f43092e11242218f47052e3cc442091e881f3103c1b6803f00e601c403784e312c6260c05b81c903963bf477a8f09092a12642ce906b1e0a3c2c384870b0d6e40cc39592930a2a048400a80f904c63ac42a8896a93070db4207803f00e601c40378d911ef63d8478480f5130641aa6c8c36d081e00fc2ce8ed09b1b145409049839da21c24385859b0e5e1cac40781210a5214541da855692c7009c0c980cf081e06240c98073018200740538f16916b034406783ee89c7073406980c109c613ca299c03f2191138e1b6840f007e14cc27147bb8b4236c2299d0c90ea1138e2cd840f019e01cc01381f3032649dc0c9927886db01cc036840f1c220db40b98dcf09c61eec71785a10b3601b40398d0d0a6636c23ddc59b00da01cc0378db3039203d40a290470ea21ce43fa80cf004e07cc0c981951b82062c2ac84cb0b29138e036807300de36cc2078e1106da05cc6e781c901ea05148238751250a38bc2ce81f30326066c6c6806d00e601bc6d981c901ea051439b877d09c622d46fc44e380da01cc0378db3039203d40a290470ea201c46f680cf004e022417a904509c61eec0f948b58182007405282bf00e201cc0368ded05a6380c1778310914b066c04d48478182007416b80a4901b022410d86f08f7f01140cc8120893f1cb439f4445805600742b9845c86db11141b68551093d14ce036807300de36cc0e480f500e237b406880cf00c61efc0f98751208e205c8a5836b0a651efe067807300da009c0c987bb832a4a723dac19b2221127e03680730056007422e8e271b42189c47c436d888a01b4039802b003a0db42a8845d1c4e449447c4371808a442a1b6c60d081e01b4039806f1b6611142d38dcf09c2166c0388ded1c2234343738e330f6a0dac1b6836f06e238742d086b7093e43ec3dd87bd0a5a229440a8827246a17b435589828f6b01b4039806f1b660304031801d0392205c823875103e6064c0cd80a71b19111606980c109e61112299ce1d080a0fba222c06d00e638441da806d00e638bc2078e1100de36cc0b98dcf0b3a132c296853301ea01c46f6896b0f6a10fc02684931b421aac40f8d99108e018c4b1844b088a13ac3ea801a8f6b01c4039806d1bda01bc6d98e1101a2033c3da860d0c26259c1d283b323ce0fdc45a836f1c391ed635587bf0939103e039806d1d46103c6ce8df51b3e01b43da880c908b17ac17787b708e6004c00c924e8f6b1ed4036848910891ed6037806d02e605bc6c88d950a621ed26facd9d081e3a8c039807100de01b4031801d1a12366c7088de71b5e383c26a929103ae14c421286491c323de46fe85ef08e61ee471c8d8921f243ec93f912305b237d26cec40f1d4601cc0368d9d1c22383c2438e149b3b3a8c2078d9c9c6301cc0368dcd1ba6121c6e74da180e601b46d08e271c5e124c7184da19b4238ac2438e369d4f121c6f84d8f9b1e121c6c54ea59c02121c7034e39810a0bbc3934d9f82de367a6d8c5a50d8d36760b78d9c9b4701bc0368db1090e36d26d0c48d1c71367603692611b4121160b78da2901b05bc6ce440f80e601c4422840f1eaa05bc75d440f9d4a010c24b8845019e01cc76a8ed70b3616842d385a51df607342078ec91ac61b1c4068ea7078e48ec93f8ed11e4a065c7494ea7804e00742a8813e881f01cc2078ed8901b064c768440f8b4a168406880cf00e601bc0b78d291d4e4aac363880d1a52103c2028ec31da63b3a406c29d1d862034867836b07de3b3a77dc0731d6a05bc79f4ed982de3b6276bc0d325063b567528495108a01cc7bd816f1dad3b4e1b7880c9da341ec86b4ec18e12435a04ec2c901393ae637385aa9d4b01cc75188451ee205bc7684845891e122c26a8ea300e601c403680631d4a075c2988845250e4a247a986491ef23d942f7925121b12116751848b091e1244752807102de3ae476a8ed30a960a744228ec09da74a147694edb8b2a1fd439c4ea580de3bec0b78ea49d47034c060802b003a3a8c22e852524de49942478491255a3b6a932c06d0056007422e852501a603049328da1255b1544279441380de01b40e681d71b4d103e209840e9d7b1f0c2534ea380e63b2c7518ebd1dad4aae03880731d760bbc14e8ec29d4705bc75152a98e061ac2765cda525093a8e015801d1d46117275fc7e10f160d5a751cecb00da01cc038806f0a4a366c7648ea31d6e124476686490a92211475f4ecb80e601b494985251b363b242478ecaa54f19c43358542a54b1c0c28c52a383de167a422c4d500c6075c298884521b30bbc3fe90450e1243626b9cd73092a35aa950c21b203d415e17a9056a53f0abc7cc529d8312370294dc2c920a549fe060801d24fd4a663b08264a52f1a144a1c7791fd52476015801d0cf219dc23048f991f224742258942a52b421484b52938056007422e52919c2e))) (q (q (ReplayFast.packedGroup 6 0x16405240998c1e365a015c5ef249500a6037806d01720db407c8029005602640b98da6813301bc06980c1091e13cc0b98eec805700a405c836d01f2103c04c8491091e00fc03780d3018201c4015801d09e61d9477b8f0d08be17142ec829d1de23be410a90bf0e1641a43ac806304821c7c731409980da02e4037802901f24a143b28db524de498a031c19b013100a605c836d01f2103c3da80290916018c3dd806f123a34ca031c4910b4e018c0e680b700de034406780711dc23bbc14b81d91dbe3b9c20283ef06d644d2031c491091600fc2d3806f00e2018c10f8ee91dc23bbc222829d09aa3964771808506770bbc81c421f8916087c060806f003a47ac6d28e5e843f00fc2cd819b1da100a63da806f00da02e468087bb08d200a46c0806f00da02e43da80f906da169c20984d51b4e166c2078045033620f46db806d017201bc0388dab01f217ac26a821f1b52085480f82fd1b71087e03680b900de01c46d580f90bd613541b68063051e36b442282ef249e14bc2958723206a0cec10f86610ea61c140fa83fd06ed20f6036806f00e236ac031829d1b5a0bbc85a906901320a5c6d4480d8e321d6c12047b581f202e46d2876580de368c245848f1e0d1d560d380a68b4b13e428c45238fb21fdc2cf44418a4620a21c0c0450f690c4e38086b083ef07cc05dc7570faa13aa05cc0b91b1a0db40b9840f01ea03e4038806d00560074765845d08be15442a480bb1be2374c0e481f71c0e0bbc26a853124d107de00e80b90056117c2db836d053a110205dc0f9017614c449040bb80e601c4272894f08d6259c30c8604817336341b6840f01f2034c06087650626169427981730eaa07dc05c80f50aa202ec47c83810cee1eea1c0c0c1003a47ac1c040bb839201c40368deb1c020bbc05d438181a600ac25884050d8623e440685b7116a15841c0837d0ce507de07a807100da37146e382ef03ae02ee26a8531208902e607a806d00c620f42128843017602e426b88871092215c0fb8dd690af01b4705484980da38920fbc0d301820ff40fb483d81ea034c060807100da018c6f58dcd1c02386c17781c907fa21222d2c0f91b1a0c4c3aa876506da05cc20780f500e201b403185a5107a133c21488431bd637347008e1b05de072486e484381ea01c40368063009a12244218dc51baa372c8a587310de2085414b8dc29087122402680f500e201b403188431bfe3794704914b0e621bc410a82971bb1210e0e48489009a03d406980c100e201b403188431bd20ff41788849910e07de0fb88478b3613ca421c1c901ea01b403182ef0e42410437a836f042a388c14b8ddc907b01c403680631ba237bc7028e1f03920bbc1b7904109ae38d22d2c36d107a1692420c1c9208920f620283a511692036089806d1b0a06e442d844910ad16966c6831301a6030427985a10b4a1544363806d0cee23e468547558052034c060806d09e621042a887bb108611246854029810e021404480d1019e01b4013802908d2360c6c382bd07960622234c0c1003a47aa189c0f91b1a212403687651d4a0bbc1b681731c62072420780f500c60c4c7148425009a1d5441e888708d207c440686f10326066c6fd82151b1e211c6f0483d907a365637486528eab0344067806d07f60ff471083ef07ea0e0492444698e6211a485a431381f23634424806d0eca3a94177836d02e638c40e4840f01ea009c243859d06260fec1fe8e1b1b2a07cc0c9819523ba36fa189c2ef039201b4031802903ee1d443aa8887208e1df4044914b062637dc70d82bf1fa136560e480f500da018c3a88887208e022404388171bee36fc4b8c36b2365221e3a8874d208e1ff4234c46902891d966c6836d01f21d94207484980e201b47538dea8ecb01b414e8e2d00e201cc30283b500da03d4038806306420a3c1d785e1110e37cc7158de30bde1094026821510921d94926488780da12244b888871bbd3646384872f1075111648e84449b1b03e4207803f01ea42f441d4d3f810a022c74149838d6213e4952496383d2167a291c7fb0b3d1046884873086db01b41b6840f00de36bc07a8d3f1c2a03e426484871c1e075c29889831bfa258c398872b1b1a499c684802b003a117422f85150a4617642088ddb009604840c985511f79260e036806f1b5e01c46f3802b003a0bbc934845c92c70db403680f9081e01bc6d787bf81ea20ea222c0d30182007427991eb0dce1114363475d8eba09021b6c40f007e435c07c8491091e034c060836d1f0a260c6c6436d8e160db469f840f01f2123c0378eff01ea1cac01f80cf0056009c00e845d12c6145474b81210f7e064c0c48f289a7f34fc6c6c06d081e044c03781769077075c271c53102890db607c848b00e23d4c2478f750e121f04039806d0c923de47b284d70bde0bcc32040f9881e0db401f8ec109c6103c03780731dfa03d407c8d3f1ef6075c265883b079a07a4397814306d6476403980711eaa01b40318029061a0bbc3fe8089010a3d8c74982a305ae3f4241dc06f00e63bf40388f5500c60e3c7b582fb06de20ec8204d3f81a603044c1c5a709e5258e060802b003a029c22e81931b19026616480988a67075c0a144e382e603e2220c28f0bb90b7624b8d6a81f30db4207807301f23cfc2718f390882258c16e853300e634fc06980c10932) (ReplayFast.packedGroup 6 0x12bc435516da2761942776d16d1dda32ba960c1830ac947de33f91f70f454aae35192af0ce549de93b92aaa57f0f5459a52bd807e01e295dc10b0ce54ae606280c307e9384624684991c21372e3528dca9ec706147b152b78bba19bc1b052b5825200e2959c343068a00e2957c347255d14fe02c90c68a7314fc29c867282a305440bb52b18a16499a957c34900713e9633f8fa4a1b301a486c52ad8cae1462955cba307ba2d3a94ec395253a0e42952c4e50b3d328e2c28cc899433284651529d861207941fa52918d4a143c1a48672a51f15d445141c1838607040fc8fa6a0271a94809528982ae0e3a943c12d06d14a163388390a50746a42ab527f87aa0ee2651cca30b1a32a293ccb9b07ba2d1a93bc3d707aa2d020adc15b234d041608181050ce549be1a483909be708046f9526983be0fd2933c5710ac5499684883d51bd5498e904909aa4c302840df52518a26159266bc68119ad492e2ba922ea4831a8430151fd805221d28fdc26b072947ae2158480a3d33ce4355519d8dd646728f3d12106c1478e1eb83fea36b113c8da51d9a0ca13aa8dac44d187946ae31c8a38a2db13e427f8ca6a2bf18e455051578ba616928a7c6371501452e31b8afaa26b18dc54551238dd23f7c21050898dd24222890c24704a200e2811c3b32045401e3529006a237419427351118f5a1c52773c6851dcd442e8fd851ca213113c2268c36a1f31c8c3f885948d230cc43488806a1bf05e40de50dd8afe427286dc44d0b49433e8d78352a1830ed47e050b387623f023e3c4f70f8d3e967d286aea10f035c279507b8dbe1b52835c50d0ce540962b8917aa02f0ed435c50158d0e313a804c4491fa9401e1d290129fef0cc41bb4f798d0a3de27f4c17903713e5e2248f79a02a16927b1c1bd0382037c0544f61804600dc22e4f478c4e09542f04f4586621a141ba4f4388fa181279cc67f0d0a1a045c94f35825e149a798c1df03793ca6047808d03813c96090902503e53c3633f920a9e171a8c13985b50c3a180a784c23720dd188e31186b89c3338641ab4f0786320a8a782c57f1c153bfe35185bf0ce5333e2c6857f199d371e0f78dc69dfb163466645bb8b7609242ee4dd58b6a375277dc67f0d02327277cc6591bb13bde2a48cd29deb07bc9114ef18ade141402f805b0a4d3a9e3708ea68e031c043564eef8c6e2bda776c4f719913bae22685189dd3017c2304ee7866220548034dd783de375a771c6630cca1802770d1fd0a3d38e621f8e389dbf0cc434786fe9bb713dc6ed8fea9db308ec716ce2d1f393b5e19890869da71b847694ed586523652195c32b21b53b4e34c862b074e1ae254acecb15293b4602b80ac9d9f18348d14ecb84763b2619883509d8f10e49204ec38d720a0c3274ebf861a3aee27086549d4f18ac3264ea580ae029a72fc3311cbd3a8e26c90529d070c341704e7f8c1e48ca738c11b1bbb47fc6ee4dd787ae375a731c0e3014d148e22484e50a46147a6e6c11b23fe373272fc23706a13966156841305d110ee21d842d1c73189c2ed4db18b6a36c271bc4db0ca538d608d8e339fee14726e7c61f1b9d38c619086549c5f113c7ea4e2d8662424a715c85123062322714d183230a210a6e9c085010e39dc7388dd30276179c3148e748fd3046c3f44e2787fa1b2c47a4e25a12e0d4c1988b3e9b730f0c6dc4e1f82fa27aa6e6cdcd0d5d386680486b09c1716146634e09879e47426c6c6d91b19381e014891a9c0b00a448b48d980522362701c1ef1c030f5c8e84dff83c60fd23e3c7c70f4937ee19883549bf342cc3574df786420ba26fac68b07ae1b326f9c1f901b537c60bc81c09bdf1b7491a4ded8dbe1b3a6f1c11b1bc537ae7f691049bd30f5484d8fe5220937967f4916a9bc7425c804909a906720cc3664de1832a10026efc1e1020e062a6eec6af1b0720843c187d91b05376e8fd851a9bb3424c3584dd78f0a3faa6eac61d0bb5374e30d85b51b9d37463148da09b9f1a543004d9b9d8e366a650c57f0b0a32826e6c6091041372e28786729b8f100c84f86ac9b6b13dc6da4daf89ee36ba6e2d0150a3d1fe62cf87f90d61370e8bb8fed212137061ea8be29b7f046c7ff4db9863a0ba26dbc7a51fdd36d608d8dae9b67427c7f74db18c3a17726d7c683202d36b69478f9c9b5707bc8e84da983b6036a6d3c3231b29369633f916c9b4700a44494da1849e17826cfc24f0bb9366608d8d989b3b00a442a4d999d7e147a6cbc02911f5363e0f7819c9b1b1a4c3694d878c4e17726c2c6270bc1360e7fb851a9b0301a48f14d3389ae453a67dc4cd21bd14d63418534813b011c04e45038cf2140a4c6c04522bd259e26984a8903701ac40d4819807a206210fc4c7043d253e1e491aa814b038405248a5808a2292490c6e923590eb61e083ac923b038c8f5481780ce205a47cc12d2369221e36d923490b7015487c4857860e3e5a424c84311a121162f786fc9087021c04491768e071c0c7cf483d8d3a446a3dac67107291d9607180aa8dfb455c37e473580b604fa29ac4f70a691c7e34686830d1233ea297caf3188a046c4f544698e6a0522222c21505f6098a209c0dd2241103e4c5898f089e2632202c5050ac90db62158fa8843f109c25984a481f3043c2b08fa681a70fd489f83ee817315d41e588a2816f088c13c40a585a6)) (q (ReplayFast.packedGroup 6 0x92c17053cf87aa4d1c96353cd81ea075c0a24dbb8ffe36ec32e85d4843b085410e83508ef31a143bc8ec8a007400c9ab53cb85fa0bbc6af53c9a0d222924f4cc43023627a29e3c5af1dbd4f161069022a7871a148c553c18122024c31a53bf8c6e30f29dec63719354eee31b8b66a7733d6c780836f1edd4ede1e78f9907fe3a0e1578e82a76b028417451418cf20f2c8a043e58dbe0f0c1f29174a1eb008c87a4dcb9b9600e29d9c69d0da54ec634d8602a75f142c21c53ad8aea15c464253ab866a0d4a0fac59d03e94ea61768722a65f19e49974f2581ea07247924f6380a23d8a9d3c057218d4e8e1ee833907714e6e2de86309cf34e8c9cd8e78a74b15dc293439b873644c29d1c19b1cf14e867b585eb1ea14e7e17d8266a50b19a4942484589ae21129cec4dd090542567cc83cf21293c561d08273054939f678a8199032a39f278ace6f03363c52756ce4f1d6a065c7564e799cf20654735539b83323c42406c0470592203404e53998062117a9cbc0fd02894e5607e8180a7270f140df539184620af2218c43108bd4e3e1188fd08217042c0ae538d83124e1e0109386a7170ce41dd53898112021c73446ef85e61bba9c3c03508bd4e167aa836f1ed5279e4f689e90afe279a242c4df08661212237c7b708de4e0e0098019203d3a8e1768ea286f3019c0348378a6ef0f0c18e82e0a1ff0de49bb806721fd1bd682386f50a024b329c0c3c326f70ecc84452f38ada159296fc17d1501483e09a83689daf4dec54492f314fe1a0c9078a2f0c1a29b430a8613150a2a1c2da8db1046e3b5c96f8a42a187430c03c47038e063f52231c05f08c6096a9bfc203078a408a979d20f145e4dec5448a6d0c2a2a143098a87110e2a2c33f8db1046e375476b8a430a924bca9bec4c709d14dee1da937b0aaa2a0a9bdc60d0dc21ae434b8a7f1f821614545520fa41e2a24370860d241e2a248998a8507621ae434a8a870c2229b2899c3b104a64dec1b086bf226617729bdc66f0bb93ed61d78fb4a6f34acc01c812506c5483e9079379150d483e306920f150a185453653798c2629b27dac2530b763ed42ee8365086201740928038a6ef0dd41bc81d502893afe3fb84031d7e167a9bac5bd0c054dce71b862ea6e307fc1f18416a6cb0f049b2536f8dd20ca4313864ea6db12bc2b1536b8c4e45f29b4c60d22f94d9e1cc8ffaa6cb0e64898536387860c8c374841ca6c3017c9685273a4e61e8a9afc55b1e354d760ed8188a28706cc8a1502f83be40ba80ec06520394d6e2fd8fb08eff0c4427487d50efd4d6601f80f7032a060497d8078a6af133c214846c881b03dc0e3818084670af4119862e880f103420386c6a1e7075c879535581c6136c053802509614d1e9a387a4880b15bc2025353878a19e48a042a78d0a0a9c76b5351a402425a9a7c3cd0da54d363419294a67b4cf44834f0d86663c329a5c7970f4a4b1a9a4c3cf26810a9e11b82a6a4730ce491c53478f2e4d029a2c11b1fd54d0e2b88fdca6830ccc1dd533f82f2420a99ec02911fe161448d533b863a0a8a99cc79707714cde08d851ea66b1a74039806f0a16150a483c029120d4cce2988f54872b01c4037866f0cce0e52998c3330dfd4cbe2b786c6a65b1b6c368532b86720f3c1ba53298dd20c8c3275327814e0ba2992c3c706824c8e1ce836280c70114031400989920022990c2f306294a1e1e49286a63f15b44a952518ae24942824c0692091410603390409f07131c7c140bd80ce02f2379c0870de54c760e492cca63712540218078a6331d8c38790d7000e09928e7c009091e3f1c4078017000a473a4bbc08712ed4c5e36e856d0b55261e1e38986a62b046c84b5313878e1b1a988c05d08b93f8e7f19096a61f083c1f3518ba3161ab2986c6dd0d8d4c2e14b82e887cf0fa41f380daa613433c963520f8b6a483a983c63110ae182a21dc62708760f2412992b70bba19bc0b783669b974abc6e55305829e0e5297fc3190ca149ae33b926a8877189c21d824f22f94b7e35182730c053d8e06e80a888af16e422b85da9e8f05c40e14e078bc217742dc845c88774bfc31392df0cee4bf42bb926b20d610ea22cc4591e8d10ee2bb86270b6e176c2ee845708b208dc124843b1c0e00e42928f62a60719bc3338392a60309ac11a52ff86524bf431385b70bb6177422c8237049210ec43592ff1c0f368c46c80291c0e4b3c46152ff8aee494496852fd8c4e4bda97dc73d0e154be61e2820922b54bde2db92f5925e21aa979c6271b6216d413992ef04aa43da978c4db09e54bbe3518606a5db38b44584a45948a18ec5af52eb8a0a14247d3506b8aee04bc7944ccf999e328c66f4cd78d4a41aa38fc71f19ad20ce1ea883321214ba696d8652a5cf2cc43098af485830b041ff4fe983d23fa2972c2c122094b3e93282af0c6110ee43592cb0876089496752e390ae4902970c6bf03854b4604992d0a5bf1afc3274a3d87ae0f5451e52dd87aa0eea918d2af2461490630292410f0d49460c29250a463142c9184f43a4823d0a96dc3010c614b668ed8630a5af0c0415e50878186421a96ac05f0bb5440e0249102a5a7078c7d352d1885a00e2967c0d905794b3607a8144887710ec2584439887212c2965c5b70c611e163c28350a33f1a2c8cf52c98a6225da963c3d508014b161a09230a587) (ReplayFast.packedGroup 6 0x395c71d946105fa09a44bb8e4b03c638f203dc1751ca6132c03d880fa84235fa03dc07b1c7e05d472982fb80fa1c4c0edc7d5105907163ea84e680f7203c2e88e43038a05c40ed81df1afe38f4725808705f601ea407c5e3101e35fc0b88e3f08de393c0ba8e530ba2390c06b847f090645bc21584350a52394404591d302aa38ec8248e4b03c638f42b5855b1869203e2f1846f1c9e071406b881d08fe45bc2158e511c9a022c407481d8ba2390c17d82611c96518ca28480f80864072237c1751ca611bc71d81dd1c7e078471e8087038a1744721806903ca392c17d880f1afe123c7dc480f88de50c2271c487222911be29881751ca613244078e4b03c638f44bb85d11c860bbc72381751ca611bc71f84c9239e138a407c1751ca611bc71f84c9239e35fc2e88e4305f609a42f5943288df05d472984c90ba2390c0ed81df1c7a392c298881c82eb05d4723846f09c750ac6bf41758ba211bc6bf84e3283a0c340ba82a489c711bca0b8d7e88df17447218069038a11bc72a93fb1c96077c0f281e31c7e38ec71e91c3010e512c727946109c63f1c4078e490a520a741b68e471c9a0bbca2cc0432071138e2378e5527f6392c0f194611c7a021c2e88e4300d2071438790bf1c821c8c2e88e4305de138aa25d3fb1c96078c71e808703ca38ec8e1846f1caa174472181c509aa14c441d90d91f8e391c38790bf28c94fee2378e552896516471d81dd1c7e078471e80870ba2390c17d8069038a209472b93fb0eed51961498e40a8b3174472181c52515138e1498e4688df51842e88e43038a516472785eb092211bc17d8e4b09c6518e814807ca8b3518c728808b0ba2390ca3081c528b2395aa31c4330ba2183406b916f1f924dd2a30c4d91cad517e8b78e508ba34b2472482891afe517c388877d28c2392c2e88e3b03ba38fc1fe93211cad51860f28e3b0ba3174472b44e3838a07940f18e3b2386138aa2fd45f1caa5176140945ca8bf035c846807d1c9a124472791651cae14f42e88e3aa8a307940f194611c7550f629884708ba31744a1e544da89a35faa1ed44d1afe392c17f945f1c7e076c71e84d928794b26a2d8e468ba3513426c81e31c7a021c0e280d71afe4b2417985d128a151867ec8e3ca8bf35fc725945b1c8e20943bd8d3320f2517685f8e40a8b70a0c724543d810e0714a1e90baa5934b24a2d8e4e8ba3035c06180d5019e35fc17c82ff05e639147258e47045648940f281e31c7e38ec71e91c304f6390402090d721621c24388836b0e5e201413c880f1076178c2948e4f22ca39342e884970c2d516e0438977217614a402191651c99516603282fd0bd2515e80f8ec18ffa001c760480985fa131426e84df0c8a394c728849910121624276545583ca0572a1ec0412879514e21384a6a8a33954a27c2871c8d51361448e48a897391ca24c29d1c91441e8838148a88f125ca22c47f08563932a21c5e91cad0e5e72b84cd0bc60bac06c8529072e38ec03381d504d2390c1838e4523da1fcc365864484d30754033836f24be1c8483b8761002a09a292fc00f0022497a1cbc479072d493e044821b249d510671d838b1c954aee1c5815d02124aeaa1fc21705ea0992a16c5290a6250b27dcc4cb1f7150f6724827d1c8150eea0e8e40a87301b407380daa86f064c0c441cb83960bc43fe51bb81120bdc39050b9a17246ea1c1ce49070638eaa1ac38b1c8550cea0b8e54a863059c71d542f82ca38eaa14c0e506f635fca14804100f150b60ae8e3aa8570a6c7245429891e05c46bf51c985f20acc8e48640a84f1e1c72752a181124a82a12ce45284746cc71e426784ce40d481980031d8150860ba8e48908b0bf42478844a83f0bbc034901f20a6084c10d82bf1fa23912a0ec2951c91105600180110829202604584c700f5200e384807c8f830bcc2f384c910120bcc3e083110bce123440186390c2d1f0617987c10eed34ce13e8e488f831f04699541b85163922a0cc1691c91505e1508e48a82b3fd49a0541387963f42a08c3cb0142070aa07c637160944d631c9134a81b2cbc65f8ddd19f14f4619093d0a81737046154a4d981e0f545e34a3d947a293431c8a59972230b41e78be4949b18e4525ca4b169a0f745d04a4b87ae0f5459f4a3f8a7614dc3394a3d947a28fc52683dd14d528f651e8a4b079e296205bc0b7055950267ce8b90a80f2d2c1ee8b9ea80b30444ef811b15c9500e31b8a88a803132c27452c18ae24b02757ce791d5d4ffe1d291a4a1cb43949be53fd82d234229fdc4d90ff94fe602a813ea7ef017409f537d89664df29f1d3e305cd44de0e78fc7206e1d4c0a291370301354e6a985e90bd635da6a9cd570bce354a832d06509d14fd634a9374a7e7005c23645a38b464152119c2330c654fc61ea83d716794afe1eb92be96e72dcc5e583cf18254fbe31d8a7aa5b74b6c32750158d124052536c6390c6e29b29f6cc3f0c6e31a29f5c92f08b54fa613982aaa7cf046c0d153e59f3a3f947cc4ea9811a0244754530d8aea4c3288bc08d0122445a9f1c01f005e0c8412d53e181260244047856b0cda18d29efc3210c9d4c261d282aa9e2f0ccc9844ead9e2e3ab29eec6e10c9d174672085d11c994f6e0cb81f2a7b30f0c8ba46018d3616f430053d78a1615aa9eac273064218841d282a4a7a7092c94353d1878e)))) (q (q (q (ReplayFast.packedGroup 6 0x518472182ef0f0e14a4134853d1c7503361168e4f08661374a3080730032084c721807b238a39147d4916f0bc6493c29e80cc845b135423782131c861ecc00c82ef284235fc009807b045a09b4294815d06d6099a136c4d50032084c72182ef0f6d08b672b80190426390c71d82ef09ae14c4322421384260c1c72280191a664204720421380e201ec1098e5320963944136822d1c9d09b61098e5300e201ec26e91f301b508b600c94211afe08b42488e551cae11bc17994211afe01948b4870928b908b6267808b003250846bf822d1caa395c179826d203a01043b3426da84235fc0ec8e4b04e2200a116c019284235fc72b85e705e611bc41a421380e20064186807b283639548f980db045a0e4c1098e4e845b50846bf8e550032004c03d822d1c9e137c23d8e571ca209cc136815d019a0e32116c01904271f0472b40cd83ae38ea00cce4707162024a2194211afe033403880731c86393c2488e49051e390402080790e12006472b40cd9cae47cc03d80cd1c8608b486a80db1c8a0c1404490571c961d8426c8d80819b11c472b91f300f6434c0668e4f04f60e0c72040cd860647cc009807b1022137c23b8e531ca20e1c01d80cd04ea084a1c3c08b284235fc18191f300f62044729849900ca345403c90e50e221c4c83c8e4d100a1f5430b882d0b8a38fc22d85210bfa059471d81d708d2392c205838707dd11c62698808870750846bf849100821314009807b00f21c243d88471287a0e0ca1644d39cae50846bf807b05fa08b486a8e4520ae40cc38485bf1c9e135c26945bfa84235fca2394211afe01e40219444845b0bf4a108d7f098a134c727822d043639148ed82151c81134e24886fc88df07340eb942f1c7d0e4e7238393044608ac72090811c890e4e26f8e511cae004c13c8393289a0e3624c838c8727075c0ec9440871b019404582f3098a1c7480e91d3007610ac066402b874a105a00cd0330f6200ac00c91b68717512472a42899c7e05cc72442718ed20a241388e448513134ca27822b0116004c186828905021dd41c5846f1c761ff40e78e3d23ba3f44a0982e885131ec403d8d150bc617ec2fa85f91c9e10a423985292576206c71d4271a89e46e43b3410f839a4792016d28b1c85004e0168e4f04e217fc71e828900260dac019881d1c860c2c13c810f1c8a02243bd410fa366423c36f92348027207472182890616506471d81d7005a393c29885ff1c7a043c08685bf01e600cc68a90f30e721ee483b80890116004c7228e5108e6178c13c862d071a19ca144ce4b12ee00b472780f3283238ec14490f30e721ee4823881d1c86075c29885ff1c7a043403385bf006641dc8dd80131c8a11cc18385e304f2395c1c991a50d3e1b2c4ab4977851200b472780f3283238ec87987390f72207472181d70a6216fc760846d002641da144c81d1c86506471d81d7005a393c29885bf06d63924144827d1d8235fc720804100f21c4c4bb901d0f72178c9404ec185160a2472a84911afd19162f78644903b506471d81d7005a393c29885bf0f6f19143d9c5ef1cad1deea0c8e3b0b7e075c0168e4f0a6203cc82246458f6e4e0c23945ff9cae00b472784d70c8a390ca0c8e3b039e021c03385bf213240843bd8e470bfe00ac7608d7e8ef7506471d86451c8639240168e4f09ae073c2df808700ce426481085ef051e493472046458c8a506471d81cf010e00b472785bf1cae392414582891caa35fc2f387b28c8b00b4727827189ae395a016d4191c76019c2df8d15005a20742f194610ef6390c72b8fb91c7a021c0e790990efa1fcc1388e4b28b6391c99083d70c8909c6a0c8e3b00ce518468a881d0ef6390c7dc8e3d039e16fc0438e5704e2178c016836b00f60fe436487249f73043408785fc8ef7506471d81d7283238ec016836f1c9616fc40e85e328c23ee41b5807b1c921dec8938e468ef716fca30881d0bc64a8472294191c7600b41b78e4b06d6507c3bd808707f6508a3bdd41f062a004494c877a9f730c249508e44903b00d440e847e9e873f1c387807892ef16fc3ba8e450112407240ed4191c7616fc07984c509be39440eb808b208a00d42948480805b00b4a0c8e3b098a075c07985bf09be39440459040805b506471d85bf006a01ec23e847f0a52178c40e8e5312ee35fc0b8802d1c7e072413891071c8525de01a847d0a1e14a423f94191c7603cc0eb814b1f8e178ca0c8e3b0b7e345498c8e430bfa043472b8e3d09b225da40ec03508fe178c23e850f0a52506471d85bf01e634540eb84cb20ee021c92f8e3d1c8604342fe480fa6b63952404d45b1c85098e1b782628bff17bc92d943a8bfb17f42ff86728ecf0a0472045bf9cae1d9c2df402d804e00b407490e28ecf0bcc96445d18a52459472745bf9c86150617e8e5686031b3c333862e846307347dc422d8bd20bf413287670faa1e8440442138b7e178c01b803300f634541098e3b02ba150423d86a1046208a41168f431c8a3904721829f1afe203ca1f42138bc6084c1368e428427075c109802f00f60bf42e88089011639147288301044a137c72094391afe0994407d0330e1242fa2e8c2fd099a084c80f446f80ce01a4a1a8e3a88d3133417f872082eb0dbc234939e80f7203c03d81751ca611bc72785d11c86035c24a8e4d1f6245942f185290a7a) (ReplayFast.packedGroup 6 0x76436587248723199c3378390900b10ac22f4803a58e427c3d147c18c4a43023dbc8210f2e4e2a04cc33901311ece1e5917a8ef7044c86f4777840a48aa3b3c3cd24791d8e1e7938b032a47421bfc67906fd1d861e186e922e91c3608d819c8dfb304c08d89e08def159c35e83008acf45142b346efa4ce12b496080da8c8b092c1e3836905d2216c10946438c4e367a31ac0892061185e2d3905486ab0ccc1aa45ff85460c2c13c45fd84160c9a2fdc83d0c620b3e1e682ce8bf30ce440a40cda20a4b7406691b88beb16b431845d1a4121e8a2dfc7330c690c9e19384208b5307240f9455f8dc24f7a2a0c60f0d0241ba269d35d0ad511ee2b1818e88ef2bcc227cae9089e2baa238c0df015511be95686ae888b1354298847288630f3c1ee8bf68847136c258441f89a2472a0dfc1bf00aa06f220ad15526ad0cee032833a881709ac8094409874a09bc1f09288873b0f0c99743978202062a1c9c0551cc50e4689e8480871b49dc5ca438b8c7618dc54f4387991218ec5504385999e33ca1c1c3af250d0dfe373898486f709346fb436f8782257218ac341073a04c41b2430786820e7446942b5874a4a22136c26d0d0233743428b7d1e160ad466d42cf855e0ee215ac26d0c6e3212144ccc70c722a5a136c26d0cfa44e2138c3cb037909b633f8271164209b4672868119ce1a145c18c5b0c2a3be411b823b27aa2a8a138c67f0d02339c3428b830d06332c139826884db19fc3428b830d023c2c673426986820e748094267878e092c1cd426590d610c4317426385ea4a82116c6271f6908ae08d900d0a3d06ee16781bb06a1084e33d931283e318dc5ec40f1a746420c15980cd883e0602060c5771e6901ee179859120a501de3378667072100b61278db080330f1420e40138d7a4b82003c3c126cd00160098e4328b600140038e4680271504002400785e6395a002d46108de00b40038e430026506471d94211afe019481c803b000a010c02090411c9a39041b580c08027506471d8019018a50846bf801300f63454044808b010e02bc001800f1c8a394471e90d7045647743848fd11f4e1cbc2af81432822101c874400780ee391c06683fb0e1a50846bf90d708de000c00340cd805a0334237800780ee391ca0c8e3b0032031ca108d7f00ca1ff4390903921b21c243b080070a5201f4132846b0bc6120c72740cda83238eca108d7f0112021c0578e451c7a25c48154077805a506471d8019284235fc0758e3f039240ac724836b081201dc0448087284901dea0c8e3b003203ac71f81c901de394c06394211afe01943fe90390e120014021807d208a393424785d0805b506471d94211afe392c0ea802d259250846bf94191c76392c0ea802d019a506471d8e4b03aa50846bf806500ee1ff438480f11c9a07c401d80411c8203061118019018a030405f94211afe004c13c85e300724b442158e510502393c41a8e5483e3506471d8e4b03aa50846bf806500ee40e2078d4211afe010c07840779c96506471d8003002201dc72080f10e1240cc1318d331c8503c6a1090d71afd01de0458e51001e506471d8e4b003201dc71f80f11c860dbc222876320663f1c384923f285214a4a1340f18032392c03b8e3f01da0c34724828b0ca101dea108d7f010e38f4001801300f650dc03b40cda83238ec72581d500320304a108d7f00260dac0668e4301e20224045800f1c8a394411581f11c9a4d847208143205242fa0f8c0f1001e000c1b594191c76075400c94211afe07c472380ef1ca612548f8807883e303c40438e3d01123914007836b283238ec00c94211afe004c03d81f106f638fc1fe9437214507c60f887110efa0c4415f885683e3508498d8d7e81e30daca0c8e3b03aa50846bf80650ffa1c84384874d208e07c4078931b1c9907c6a0c8e3b03aa0064009807b1ca60dec0778e3f1c8e3f641fe8e3d286e07c2078d4191c760754a108d7f00ca00643fe8709018e030405f80131a2a1384a2d80f11c920dfc1c282131c820104a14901d1c9e12644074213844642e2066d4191c76392c0ea9421251635fa00cc46f019a394ca30822d1c9e00641098e4305de50846bf82671c9a010c24a901d082a022c2f1945e84cf08b4727842b04ce391404880cd1ca608b47278073003201ec134847f238a036c23e83971c9509a6a108d7f00ca00641098e4305de08b472784df1ca247943bb831507f6099c722807b04d2392c13686c9232909b600c82131c860bbca108d7f00ca51841168e4f09be394404587270f42190c72b42698032084c72182ef284235fc032822d1c9e137c72891e50eee20941444267819a394ca30822d1c9e00641098e4305de50846bf806500f6022410d92a123da1c842f187710fe641e498d8e4d085611fc72b80d90dde0ad432183fb07aa43ac72540cd845a393ca108d7f04ce178c7d98e4d008649ec1168e4f09ba099c2f1847f084603347288e5700f609a40098d1512ce156487e81cd03a638fc71e85a90352062a133ce57045a393c26e807b00e609a413391c51c8a084c721946100320bbc37b4269819a394404582690032084c72182ef019a394404594211afe0194a30822d1c9e178c7d994591c9909a6a3080190426390c17794211afe0194a2b426783b2392a066c22d1c9e45bc2f18213045a393c00c80cd1c96)) (q (ReplayFast.packedGroup 6 0x221c4e54d1587960f1c28c8eeb087e2e6e6d08d148ff30f2c1e183c7137e152c35f8bc5138a07bc19086530c9e138430687f893c32e6c28a83c3078e0f2c72889bf0a961afc729811b13c22b4a729c515019a0f2c35483c7138e26547bc84f91c5a10fc2e98ee7046e34542d685de97370f2c7288b9b0a9227125cdc3c3078e0f2c72889bf0a961afc2a48bc513c307bc70090a113c126fe4df8ac9023615245cd4e51819a0f0c1e58e510d0a0f1c7298e5513ae265c27c8e2d1dce1abc11b85cb0b5a20844ed87d9232e177a72ac11b15c205f434286af10421e5c9c59083079a1b5c5734e53819a0f0c1e58e510d0a0dac35788210f2e152460589d502fa4e2c84183cd0dae2dca728c3390d0a14a415f83cf1f3a47447588821103e4c743cb878d0e623e641ba90611c9f0bd410d82b29c9b0f3c19c8f9d23a23ac4410882b039a03d498e87970f56411c7cc938b07fe1d4404482ed032a42dc420857d03e5392e584857f160d392682c88109c8f05f49e74c5b879e4f0a559cc4b13da2bd45598c5a9aff100484f909a969f0abc5a74c31806a009409f4c1f846e4a325e5c66f0cda05660ac8110956705f408d8c3093572acc4d5811b1671278656d89cf02362f2a37ecc1f15ce304c37e8d7e937b43844d6c9bd13c20f744d64e458be63ec2721c4010f4a1e9c3c18823232138fe901817d0fae1f7c839882923020eea6bfd00d24052db66ee8b9a969f0c3417141d5879e4e2a0bac1d502e926f61ea83cf137927365ff844917e126ee0f792c68f6f1134115438d93ee39c463b40cd8f6e033435283cb0d8a254c8a8838d071e09cc91348399b4a34ca417cb23134607bc57147b7874a03321c6c0cd0a160f2c362895322a2469c2b1838d07861b0c35f90a903c64534417864e8f231bf43d19404871b1afc85040cd8d7e42842a480cd07960f1c1e189cd169e390c3c883cf07aa26f45b9811b1bba0e345ac822b087e11346e88a4a8f23152c7228b4f07860f1c1e580cd0a9227343c887b710722db471f854d196d20e61e58549169e39143c887b707860f1c06689cd03de26cc2a68e3f14051ede65c81ef14091e467228e43169e0f0c1e383cb019a15244e685590a521e442a687b7023607bc6ee8cf28f6f0ccc51589bd1bba3ac47ce90b70f6d1e467228e43169e0f0c1e383cb019a15244e6850b0d8a391c0f781ed1afe0afc1e183c7079603342a489cd1c860ccc5a785290f32208c3c8854d0f4626ea3c8c7970f4a1e7441c87990f223f848cf8fd71bea0d4c1ff92cd05fa4162723c3330ab214a472381cd12a605e49a487990f3a3f843c8883906a6467c6fa84d91035391e4db811b1bba15345c44e4587860f1c1e580cd0a9227347218b4f0a161b1420087a50f2e35fe6bf93409c872d3c1e183c7079603342a489cd1c862b1c4c9854b157e07bc2a688031589390e5a783c3078e0f2c0668549139a0f3c72191d11c7e26a40f7854b1651390e1e38e430a9a2cca721cb4f07860f1c1e580cd0a92273419c86c50a9a152c59389a703de254c0bc934b25b92d3e1e183c7169e390c2a68ae49c870f1c06683c3169e2ad457383cb0a92273471fc68b0d8a1abc41089530f2e4cfa618cfe30e192d3e1e183c7079603342a489cd0a9a38fc6189277078615241e583c7280a2d3c19986c512a605e480c938a9c7f0f0c1e383cb019a15244e686c50a1638fc4d68e71168d38fe34286af252a208437e87971afe420a4e6c9cd17362b244df811b0a9a37745d149cd8a96273456d899515a62acc1eb81ef23a2153456c49cd8a9a38fc4e6811b138527366ee8bdd139a2f9a71fce3f1671273672183310d16375c90589cc9c872ce46ee8b409c83273c5e58e7117cd38fe5e58bc9138a380c5e2462d8c5a19ca066c54901990df61be83f0819b033471f8da18c4e368271fc0cd0a160f2c3628fd31ec24a4c674936126d538f60ca92c68fef10fc11545238b6e190a066c54b0a9218dc2ac83cb078e0f0c36286bf0a9a345485085230a5e1fdc6d980cd144a046c65e4db393b6046c60740cd8c6e03344ff8cbf149a32cc6d987a2819b0ccc31b811b022a289c50d87a307aa1744410882b0b121e5c3d580cd21491fde31b8b2f13462c8c5858ae303de1394224859f0fee1e5c3ec89530a3205e432f92dc8a4718dc1e583c70786503471e89a316462c2c5718af303de148a71ec3c3078e0f2c31b8d151e1a289465e8ced1856319c0f78e3b889213942cf8ff1266d37de8a889529b0332fc52cce71144d292e5258a589aff05e42b24d3387aa4d0268acad5178e27247388be282130424a2a4ce988f615a2673c10d031d33762a48787199719bc3174b7b8d0a19fc5bd4c85990618dc66a4133999e33a2093c127026600e25cac1c727b5157e315855e9707071c9ac4aeb839205221c8c66507210e76374839c89c713242714aa18c3e4fd254bc3af27a50f961d083e4930b16f49d84977807a01e2182c305205d10360ca840c92e30e8c9b8471f8d521c7a4b3c56f22f1257634e924890b702149c4419183c20642314c629226520f60719162906b19ec962471f8cfe1c7a412c3471dfd207626e861690373b6c96640b7816e0aaa3aac0df0ea920460e79396888b01a4408844504c240e2408c7b90e26435a407c059085a117a404c1e323891ed633487b48e4b) (ReplayFast.packedGroup 6 0x197c157855d094618ca16fc7990fb6480a16ccfeb1fda0752121d3411a66363c1e686d319e508fe310864e823f152465b4117879e1e540ea400b823e002c08b8769110507464d88637137106860ab93fe833b0274826903e801715242a58117023e002c6ee8bc48017047c08b8549033a0f2c6ee800b138906762a4811f022e0f0c5b6400b83de002c2018df90f4a196492e400b83de1afc18681a10c1a002c1ab87890ff63aec2cf400b83de390c17885cf047e1abc32c83530f121d2c3fd819d034645cc2cf81d10996130494d800b101908fe41088290e8e1e0c3fd81a32756167c260880c834307bc72182f1057e1ac470c882110521d1c3fd819d0346167c0e8804709961304462903a828f4afc5d8411f822e152c06683c707861afc08f814715a62b2456881a10a922b3a0d0c1ef240615fc3f08adb0f561a7456541478a9603341e38117028e2c642a48b0903421f5c90141a1878e03342a58117023e051c2a48b19161205f47f3916b047e20843a381a109762bf211fcaf120221e8c59288871651051e08f80cd078e0f0c0a38ae103de200c4ae8b20828f047c2a580cd078e0f0c08b86bf028e07bc2bf8ae70d3a1b4c1e68e3f047d051e80787490e961f6c3d49203028e08fe2a48ade828f10041e683cf0a922aec4d58790823f0f2c1e389950786265c29482bf023e264c1e783391f3a3ac4410882b0f2e1eac7cc938b07fe0bb4724411f819a0f2c1e3899f0a9626841e189970d4a047c1e383cb13320f2c1e381470a9226720a3c3cb078e152c1e183a5019a267c4ca811724061f5c3ef9073105240444d2802d04e620bc8098615065e426c4c689a88233077c9d94117a3e61bf40ab83c7022e1a9406683cb0ff2278429483c3074a063408c81e902e208fc12182d902fa051a16ccaef0c2a184c58d802d1639090e0a3817d13962b820a3cedd1b7a03d40a3803f217908fe08b83c70a961bf435280cd07960f0c4cb89a1133e047e2bf89a90ed21c5a08cc3cb019a1bf41d2818d02ae045c1e38da30a922784089852902ee01fc08c811f133a26644cf84f9136e1da44d186b1049e20843ec85a5087e26cc2ef411f857e39e40ca82d905be3b7478e8f1901ea051c0258217047d046637e815702260e940bb83cb019a06341e38549022e0f0c3fc89e10a520afc7728f1101ea051c398872b0eb2047c1e683b702fa39e45708b0715de0b7c91e81190c2a090c79743b7822e0f1c1e183cb132e1da491e411f9dca03d478881131e760e3c1db827f1e6e3cbc16c804b1d5e047a0c6cce7031a078c46949cb90061c5c59047919c962c3a37ec11713c20f1c55b89e1078e045c0668abd0786152c1e58993156a2afc0f78549157615fc563869d0dfa2b0438b8613005a2b0a37ec4f9136d178600f9398822f15241e18117079617844f08b470d4a1fe40668c0b13aa05f42a58c0d0d7e1bf441086cf0f21218625182af22191e4635483cb078e0f0c3c846fd8f2e4d041e6857f0da6304a2f0c3c3019a0f2c08b811b13ae13e437e87f90666218411b85e10c1a1ac44e588208bc3178494685dd087e27742d68681102521863fc90910f1620ac3b486b08dfb045c06683cb07861bf428a811b1b66275c27c89b713a11bf62a483c3078e0f2c2a58117019a1fe460789d5181605f46068beb0c2a1ac4410879726820f3436b857f0df9165e1ea8d7e822f1fe419980cd0796165c08b811b022a25744f283d510061e8c2c388390afe07b4410882b010e060443087970f5640dc1dc93a9214927964f68a1909f226dc51389e50c2600b451449e58d623764410823713971f642d2843f1b0926de30a92a91dd526ce5e5918e931b1afc36882cf27351da630686bf27bd045e2cb8549019a0f2c08b89fb13ca15fc50287690c26221c50047698d6220ac3d588210f2e1fe41998dd900960f2c2a489e1022e26cc15f898d079a4d041dc83ff01ee085c17681210e521da4159498d8d4a1afc36947178d7e1fba08bc597019a15243fc89e10d7e07bc401811716d632c462086a50e2e1fbe9a7923c8e2f184c4438cac822f1fe42cb81ef1006045c06683cb0a920f1c15f817d137e0f343f787170dae2aca38bc60d03de05f44df83d10c2a263484887890f061d2c3fd87a522e24a9438b8402931b07bc0be89bf07a20ccc35f898d0f4a3afa4c6c79720ba0efa3f7c1ef06661ac46ec8821105608dc3a387970f5645c41df8403012a2d3a2cbc5490ff2152c06683cb0b2e1fbc654817d13f91fbe2a58549079627a406687f90666046c50987ef0d6220843ec85a51bb210fc11b85d31b0a286a3f7c6150c26286c0168a1c8b2f152c2a483cb13d203343fc89e10a521afc41c8597079a1fbc08d89b7135628823f7c7f90a5203342a58549079627a42cb83cd10721b5c65c459790720afc83a9341137e1e643cd88230e961fac35886af2022173c32b826d0aba073426885970fde1fd48348757131a07cc8c18cb5005a32ca4dfd347080126ae35286d28ff315241e183c7079626fc066854b13c21afc4d586a50ff22b4c4ca8ad1159e07bc27c89cb087e14643f087ab0afe2b6c565d1870da5272e1e383cb0d522e6c1e387f9159e033456884f915963bac30a87df1052404484d8ad7110e2b6a3fcc7f9019a0f2c08d89c709f21aa44e08d150fbe20a43d19011139e))) (q (q (ReplayFast.packedGroup 6 0x94c160406f803a033c038806d00520a8c11b8135004f4cf4449925325d90076039806f003a033c0b583c10555007603980cf004e007409f83c504060aae374842080e70ecc067406f9c0a033c038806f00da241c0bb8557040600a447d8855055618341ca88b10d0a1aac410878300e646649a28892920f3814067807100da241c01488fb10aa0a8c48582371b9a224a485c0cf0dd60f0490949078dd60f1482f407380e601bc95347c7819e01c4036831d0f8d240e27b881291ff15b445144c38ade130a46cc6bd0ca5230e0bc81d4916b132423642c1921618e48fe42a7879e0b047cc41b9837a24740dc40cf819e0e94153484587960b82153c0cf00520a9c1da8916854f033c4228029116222d4313807100da0a9c0678029116222d4147936a916b00a448588b50d0a236435688210f2e1de401488c3079e3e648408700916b00a403980710c1a183c3028912908b0ebc6d1483f879a1d023e3c24b054511160e681f2872b01cc038806f0f6a469a068c6e70425033e4ce88d9019e03444ee87c7026a27747028029107e01cc038806f00da2114483812d1b3a07bc7728f3f1e6637241ca84d503ae10940218445116121166cb8e0513ba044c014854b1b5e23fa3e3c0d113ba044c4ce8e051b461f1c6ee8d968f8f23646d180d1133a38143e3890713ba00a4039806f025e15246ce88ff03de3b942988f3e8f8f277408980290a8a23fc9a688c281a3267470280d111b10fde338836281a307a401480d1072b01c4037838f072a0f34014807300e2100491e87a70c1a208c97786af0d02244a068c9d91161033e46c899d019e03440378071071e0f343da83f71b2e07a446c8029108a3ef42a584010f8e23fa422c073040a4a0a1fbc8d9133a033c06881e900de01c41c783cd1c0a00a42a4918d11fd034670289dd01a2365c2a88525025e241c79e81ef1b39034608980d11bba368a068c39500de01c43da802924ae20d434f88ff24e6246a067c029019e15442a4890711fe161445a87411235033e4ef81e9133a381401488b10d0a1abc41087d91b2e169448180cf1faa23fa067c99d1c0a00a4458868511b21abc41487fb01a2033c038806d0a964cd448383f712360f5c7d2859f13aa38344228f5093bf2674702802911621a1435788210f0627740898feb1b46277c09a8d9693bf2774089899d1c0a00a445886851b892776037806d02ed27660148e09118526764ce862b243d2756039807100de273a4cec62b01a2033c7e083f7133a23624e7d3851e0526767e0807300e200a4458891b07ae1b844ce86b90d2a4e84489499d80e201bc9dc4875840e49823acc3ad076601b403885510aa6152499e92530052368c70288b1121638b476c8237267621d21d6c3b30cf20eb41b7921d0eb219c4335866f068a267489080d113974e44318499d87661d641d686710cde0f044ce89cb085a149c35e83b3065210644e6cfd10c61272e66583ac8bfb0ecc2fe49c58eb205224dec637175926ce31b8bb6935b2eec31d8a569357293c31d8ba4934b18dc31c8a5083e307c45dc49a1977218ec52a499d86860eb20d0c3490341202e25a880a9333284c504858d1441265e35d864c932b023c6d4447788ee2c2c2248afe9327338c2bf8cec931b137c9d7878691e30fbc6f683f891a702140458e72819303241fa48838d062dea406ccd71b951fe633987e78a261f9a3fbc2050aea09c23f3c51100711f7e26684ec8f2b13c43294791881a4bec8de45c38b860ae431847698eea18c23acc3c724351c5e28981108e1b30ec639844d19291bf65aa8b8708d62dd2369c9bd135a273a32ccefd19dd14762bf857b18a50fb690486aa87d73e747d18df4876f45bc319431f8cce18c217bc4cd0e390b662de8a3e84871b6c327418d8cd619bc30141498292325c31d8aaa829318e4a01411f8c7218dc76b40d38796034a08cc2b90b864c02066c34921cd002e2a683cb00160334069c523144a18dc4fa40cd8a96002c066854d05ee0edc0698bdd023e337c0be86bf02364c5416c87810f122e24839874b0d4a090a069c0cd0a9a002c0698c59019a153400580d3076e046417b81ef1c763222069c149076e046408d851500160f2c2a683c30d7e05f40c687e10f163fac5a086a50afe147472083eb07da034a0c6c119076e046c9014149876e046408d82f703de002c066854d0e1a1d247f087db24064c545eb411985ee07bc00580cd0a9a15246578bc902fa0f2c066800b0a9a0f0c17b8bc90cb20e940c6815706d60edc2a585290d7e0afc9e789bf1e223b7466183d307a204641088149063e1cbc8288f208cb3045c5b845818c6e322228ec57f0da62f9a17bc3b70016152c06683cb07860bdc5cf8c1913b230942a38c0d262a046c27c87890fbe273428e42f7819a0f0c1e583b700160bdc60e89d7173a151c605858118361edc5f7458185ee03341e183cb001630742a38c0b173a275c1db87f71ba10bde2a6800b07860bdc2a48c1085ef0edc00583cb078e0f0c15f82f70a9a2e8c0be89de8afb113440942f78a9a14545d188f1280a0b7c901934122ee1f8417b878b06aa15f42c082170c69173e0f7817d022d128e0be81d4876f15341e383c30a961afc00580cd163e2c9c2bf8b330d3a1b4c1e683cb134e2b940f791bf078e2b641e589a702fa1e5c3f383bb077a) (ReplayFast.packedGroup 6 0x1dc6037855113a11bce0378b59166a26bc5a1880303de15445aa42b3837a01bc0a38ac70d0a1dc43578821103e20ac3cb87d90f1a1eac4e88fa509b22bbc19c9083274647dc1bc8375010e073c07e821b05ea2c3c1598e010de626ec0ca88411ffe310a159cbeb0c72171c1598ff310212bbe5cb89c11c062eaa4e8c9ed17ee36ac6314771958e1a14037814715de1e8c7d28821103e20ac26c87970f1a1eac483833921064e8c8fb837906ea073c10d82f5161e27441ff91ed0c721dc415949d182f227445f5817d17de171c98f8bec961f1e8c41587ab1f4a13645f983ff058a18d2577c06f176231a462585c70a96314a539c3dd0f4620843cb8aef0ba23b64882823714e60abc9bb41bda6fe06f200cc32900311fde2ba820522b602e49d38eb8837b01bc0a38ac70fee06f44838b21161e2fc43d1881f0afe27545f74b218aa21fda0dec06f176231a45fb85771f3a382441081e90f2e4e2c0978179037a09c41e48a7b1db22bd23fbcac70d0a01bc0a38acb120e1fdc5878bf10d5e16142bf882117da2fbc3cb85712472254a48dc57112a51fde483806f028e2b1c56587f7161e2fac34286af10421f642a5891a961f064c379c3391f3a0fac4018eb1104220ac26c87970f564e8c96e90a505da1bca3fbcbf3161e2bcc3428f9d107238b494a8821105605e408987970f561fdc1538a76961f15d41e48205025a06f40bc8da521052b2e03793ec958f2d5c31b8b5293ab0f74839938b02f21012485c573245d0066375820900311916375921284c70f7419c867f07d63e747048821103e07343cb878d09b24e8c13183748863387c62b4147828e2d0c0a38431172d051e0a383cf257e2d622e7d13d1f8501be92a89cd0b9e01bc48586370c8a29b41ce8c348c8b242c53685590b9e242c31b806f0db64d4c4f183e5164e2e945a986450c1e05f45748fdb079a2c1a4dec69d1bd9191619186db0c89242e594806f0db6173c9a989eb175a242c579839d07860c8c62b817d2452090c5ab860d1fb60f349bd490b8b9e0eb403745cf939a242c563806f137a2c84536863715d22e9458786370b9e1b462b789d48b9f30dc0f786db0b9e30d4368817d15952c3e36d9141161d2c9e31b841d187526f659486db00de450459089eb18ba07bc4de4ac7958e242e4858bf2958f2b1c5908b2700de29b409a86db04264c942b785cf8c6e30d461b8ba50b9e2d4a593cac7164231745d681ef164e2ca653b863b18712c9e03781350db60f1c9978c5702fa4c9408b8b56964315440374b1da46e1572563c06f158e2c664f58b0f8c6e278a563c6db158d2c1e1d993d8875b04d41d64af189fe4f1a56fc0c51f752b6e56d8adf096a12cc7484adf9ee612fc74a4adb9d2e3e0425c8f7495af21ec1f34acf9f4e4e4a565c3cd137d07960f285429593078c7984ac78aee19e47fe45fb8bf62bca4cac0e10155007600e89948ff300743fc47e7803a1f9a406c01d1019049e00e81268ddf00743774809803a2022195c01d065516fe00e85be845b00741164ac3803a412a55fc01d21712aee00e9360956f007495543e7803a0f9a55ac01d261d2ace00e8fb4955700749bc4a55803a37ca510c01d25a1282600e9230940b00749594a01803a4aba4fec01d224127a600e922493cb007486a49e1803a471218bc01d062d277e00e916681b7007406d4039803a00e24eec01d1f3527369df8c66922f0a4c329406fa4aa01ba489c4f70d1a16bc409409982364d42037c9dd122e241c04c8071122601bc536801d23e60f0c6d39329210e415427980e322460a5c6dc406f80e21b6c850922918ce30e46268b570d060ce44e691f307860c8c6d39329210e13cc071860d00de0b9435583cd055e4ce44104913803a47cc3a0891309e20f9a4eec099122e27661e285710db61b1c3318dec9237246c5f4407181ae01c24eac6db0e821b3c33486670d3e15948d98630939b18ec53b49bd8db61d0436783cd0d3e47445ab452f98ce31342978dae933b198c89c491b9c5e2fb248bc0990db6428416085568b9319ec7fe42c1a2720b043a086690d3e18c48d992f28b8f1a0c27b83390b92171c2e688128b931a0c27b86ab10421f642fc85c91fa9244e1069316921718dc5f44907975a23ee31b8ba4916318ac85948938cd619bc1a18855939a1e4a3e3c5bd260d17ee2978ddc813349542fd8c33186a2e9420e8c3d187213e461d809916a61cce34f924881331a042d780988bf726f4399863718ae10747678c6518ce48a45ab86850672311427c87c718ba48cc4108797102a16b42fd857b18991f1e00e890f0db60ca476a879509de0f9c3a046459b4e0eac32247338c6e1cca20ec62108390c0636d83008e6726f45f98c670e66221c63247338c7629dc399860d0eb30c8412147338db648cc41087970d9e199c34f8631253e2d5a37bc3cd077510763008fb722b90e5662491b518cd0dbe00e87e726da00e2160c66722710aae33980cf803a1cca039c01d23cd01c625686f680df007436f8fdf083a41546ca406d8766105a014c01d026e4ad200ec01d0aaa153492a933c804f1094229401d819e0ca400e8551019e0ecc00e85491c0a01bc00e80cf00e201b401482a300e608dc0134073819e0dbc129875880df38140378029022601c403682a3046e0e544588f9d10421e0c6fd8da30f8e)) (q (ReplayFast.packedGroup 6 0x7340fa461d8c3a307c7164b6d839a0bcc26c8215203d1a867c78e2309163e2a23cc6a10cde11e4502460b8ce2142428389fd06c9032e226844b1765032606580c888f311e43054b6b9fca0efa5acc25100ba0da25abc12b13fa0da25a7c3af140a2d3a5aac2090aea4be40809392969f2aac0198072968f1afc1704b4386720efa5a0c3c3063a0aca59ac33115952c9e5b78ac1164b39c44dc4b218d061a145bb49859e0a261258cc6850d022e3258ad0911d922cfa3c8cf231eda383479d8ec50ab61e421bdc3cb01460dea587ce7116dd2bbe0118245264d04de3408aee805304dc1288247005104de1e4902706d204dc5024029879200a450283628e4b13643924aef8d061a145bc427584ea0b82565c11b1dc11c36224870c917722ec21d4ac781be0b9255bce111c2a12447bd4ab381c63a92556c6f923c529ce4f38aa494d338b45164a6782364802433c61502811fde434886721e10e0e33d83c9025a1fdc1c14a5f9f3a20ac3d583eb09b238048f18a5b839a414a518c1ed149104f6399813c94531aa42ab4a1d80ae016c0e1443194aa070a091c14f024610c2506c5750dd63f72486c7e70ac5242612a82490071050e1a08135264504f609e855102851dfe51685b98c762ba20a1c1430c1a4bda237c6770b6e4a42217cbf90c76297a0c6caf90c7628c209ec143027a10ec9b7842f0a921c7c291846f031a1abc41487fb0b724fbc61f45b98c2628a46788c9d03de4a92237c143027a4dbc21d860d0b7610bc22b91f308b200e40a789dd024e280408885230a921c7c0bc846f0b7220e43bf8c370c7629d241cc9890c76278a3bfc7a310561eac41487fb10421d1c0f791711fde37e42cf84cb07b20b34260877e8b73050c306890c88df04f40a1842f26de10ec2a485b90c2620e42378b250b0a2c52217c143085e16e68f9860d06822aca217c143027a4dbc21d842f25ce16e43098c4b1ce227b22dcccc11ce228a2217c6a90aae055c1d281430c1a16e4217890d0c2620e22dcc5b925e910be33f86af10561eac217890926060f348d3900522d924365f485b71b3e18ec52d49098bb6444c2ee4839980618ec2918a688fc7421c80042759d4a0b920c6cc2f0c262fda09ec6a9028637546d8818d00be16d435191f30c1a155c22b860304ea04f2108c0c701ae08420a1c733028507b63d1882b0f5620843cb83d50ba24b948524143828615440f645fb955a18ec64c45e593e218ec4c745c9952618ec63845b394ce14be31d8c00828707b437385e50b6617ec38f88390c263114626852f0aea172427b8613121224341b58af31f3e207c3f18ddd023a04540a19331175914be2d988390c2631142fd86a90a5e099c59448398bf617942d98c65197633447cf88210fb2402464a45b38bca183c30a8c470bf616cc62745fb8a9607b639981ec864f13dc99841ed83da28340f685fb064e184c63445fb907215240f685fb141b0c9c3098c5c93cf18ec64645fb83da0c9c3098c690bf620e6193861303da20e248dc63b18f920e62c28c4c8ee716145e845fb864e184c0f68c5d064e184c0f68ecf0bca31a45d68bf30bf62bcc183826904de15fc6ff83f518ae4f5c8b787728bf731141a688390afe17ec0bc891b18ad0c9e0f685e517c207b42f28cf7064e179467585850a923342193c1ed0bca3b3c67b8ceb19760c9c5958267155218ec64a432798520d3441c83270afe16140bc8ce112363342488c63718fd11be3d1882b0f5619fc2378bdb143a200c41c8195252911be2c28bd3137628320f6c5e50c1e185463585e50c2a183c4888c5f1d9e2fd409d8baf07aa16146278549188e11bc4018fa505e618e40f6858720a527462b686c69397025417249c1804202a24d7c61319ed261632c8cda837f06fc0549392920f142c9604841806e0af220dc66f139507ee0fd841a9023130c9c684048ad333a408085688ee7142c0ad47718cf21414339413d8cf2277455b412b827a04aa3b6c4ef01b51c5e35e864e8df30c3432746f38c7225920c6c2730c1a063480345f9866608dc84945e58c1a1736351827326e911be1ff87a50f4e1f6441185cd08dd171e080818e8b673e7c41087d90b9a3f52095c12b00710d261a493048b6342448d790a48a6b12b42b14431830a1c5a0a1c5e50b6616c429a86f903ae3f1c0a143b787c6036a18ac25106290dd64c2885727350c9e5958e711445083e1078326863f0cc478442b38766191210dc30d23c506f627c910b212d05ee4e68141837a0acc5638acb028201bc3d18821103e1e5c0bd821b07ba4e2c4ea817d08620eb4539421b975a086c5d58639149e0e742bf8ba8843715cc33c86e90c723f2c527417b8f46207c4e0855113aa279a0a0cacb158e1a1415981bd0f46208440f87970f1a2c6448383dd06723e94758837521064e8c0a0817b0b8e0c7c10d84d903ae1a1431c8e4f23921db42d790470bf214b40a2431f8f2e4e8c157908318ba10c42c28c4d0a164e6c18f83b70a85171e3d188210f2e4e8c157908302fa05e419c881f0f1a1a141ee83751f4a136475881d70b361bcc2e3856d0aca13d42fa85f88b8f310431c85c71c9e16543fa87728de71e0c6228431268a15b48ce8af280db083403642b3837a01bc0a382b30de61dc42a887a315de208440f882b0f2e27543d5938b13ce05f45f789bb18a9) (q (ReplayFast.packedGroup 6 0x5b41b28671083505461fb845b02160a6401483c7079201842aa83ab147a05ec0b683650cde0d0c1a28631057a03540c4899107e205c473d835b1ed1042e03085550bc209e41d58029078e0fdc51e817b07e21afc085814d08b605420a6d39d0c99042e01483c907560fc41e386c507ee01842aa8a3d02f6178422d827911b22d642d384ef0c9208bc1af825102ee45440a6815d021600d42b284230f210d6e1f8840f16720d6631d89f0829b03540a68fad189108be15187750c6218cc33785c1045e024c1b284b1024a04c41b742798a9601820a8c70d0d4101860308ff90cd605441b280290d7e199c31592db1f5a18c20a8c3ab00520f1c35f8061076218a41fb854d147a18ac1f8835f02da09e401b8f61188a3dbc38682ac80c30d6c01486bf00c210f41b2806102ce0fdc2ab8029078e178446c92a680c300a435f83c9078e0eac1f883f706b629b422d817b196228f43b491f30cf6155c46c870d16b21a843f1864902ee0544030825106b2033c29c406180c20a8c3ba8c4886b700a41fb835f026228fc0b6835a947f189c70348d9a2de2aac65a435b875600a41e383f7147a05ec22d8131024a0d7c1ad83f10cf6155c8f980cf147e1c345ac86a10c9231ca2f0c029078e32c21fbc13514da00a43628549078e0f241d583f70bc243d49c385510aa632c435388d90cde32b43178abf00a62a5c0bb4abf84224d742029246952f32540ae43f7826a47cc1fb443d852210f2536c2531b0e19bc1b249cf84a64daa46cc67b157e0d92386c70d1c3612447c3470d892e122470e436983a20da4309870c8ed326543b2865289571da415143f78c16149a1eeca4b089a0fda1c1c38307ba0f5c5cc4383966e0f545a2412b999e149a014c12b070600a2096d2d7054500a6095802902562a5c0128035006e2aac62484af09560af496b80c5015213cc46c812d038100a60148ea910f5245e5ef8c27079e2e2a369cf631e8d17266358c6d0c1e1bd21b4c6130c2a32ea144d2031ffe0a221b0c5c90c6e18e453e42ad94da2ca20e8c6d3122e32f2095c12b04960c849e88e5905d218842098b96825704ac2aa81d104a6189c95b41d1825619ec451855107560fc422d817b16e6292c1b0867b114615b415680ad10f62d3c01a85c1031e18bc21985a116ae07421b0ca4b02f6154422d83f106d20d844e7866f0c5e10cc5abc5a116ad2dce1d5817b0256154422d83f1147a2ce631c83ad1ed12aae2e0862e8c9719ec4e843f796e649e41ea83d716710ab612891e084f30ab413c82a882570fdc09589cf048e094455592191ff104ae1fb867b0256192a4e7c36906c20494098866f06864f0401c464b8b821b843178c550d8d0fde1d583f107ee04ac1298a3d02f60944123864b0b8221ec555464b9da2094c22d8cb104a219ec31793c122de2d3c01a84af0956063c2bc864b16b205b40e8464b89e6192c87d80c5010202da0e8cb5902e2059c14c827f1cf6332c4e781d096af05b45ac49178892113464b46d38896113463a43f782560da41b086710cd619bc2ab862f196245bc62f412ba41e094c09585530291079e48b864c825704d41b183450cde19c49078253048e0eac1f886a919b2339c2a4817b0c5e4f04095878716ae3b441fb84ab0d7a1b4c51e81e7065610f40bb87e316b110f614c864e83cf030c0f3817108791b4e0b2816702ba421c3694cd9a3f232a45ab4cd78d2a3fe2667c66d27822772665cccb1f0a121c7c54ccb891a12247c44cb588fe45bc06c8232996318849cd85bd25c6457221ec5c1087a2d6425584f2995b28841324ca9806a15bc64dc4af19d11b4e1f880050da62d6264ac0d5057a18c2639c63110ae0a8a634d0ab19c90796335867103c931962569152878318ec64d4385958618ba099cccf070a04cc2bd8cd8875b112c2268a7c87570f041d583ad0652191262fc1630a850eb619486e9075a317c9b2903d04d1317e1e086e90756108420c83ad12ba307c82a865298af17cc51f4b5998ae2d6424584951f19315e7c48e1b091e3e1a002cead1b26122c73e800518ae065c7554c59a11e4f5a62bceb309163ad2622cfa90c992d6670e84871c410eb61d68c4483bf077c1fc412b96b2024c216812a9897312c6f3412b940a04aa1fbc3f70a4d30f631d8c3c8bcf179c2f485eb1efd179e7aa85e71eb93156257857898973d542478f58989318c43198093019d311e31085fe988b468c1e093c5188718ac2ab4c419ece3d942458dfc987300fc01e80048bff17fc20c4c3584fa180a311c623186a12642498e0e986b385c24a8f76984b334c671858d19f1083e375820e956f2adc70b8f85091e3df2095c12b06c5307e06c90708c473e1470a84971ee90ec634a83b10c4530665da857b17712fd60378af497e334cc71e909697df0804a08408d812202349f182e497d7445c18b93b501b52f9e11b93b697a713fc76f4bcb905e382456a4baf81fe49125d4cd85003e00c422e422d845a094c3378d8687270e4c174452b904e1ef4295849a974718dc5fc40d18ada03425cfc2af27452e6e2458e16972f1dd41514b898db6194a181c06f189509e6181827896f7094c6c248d38db645023cac6e70f2921d61e188748deb01bc6344389810e234a084c389021103fe07f86f496f303f489b42f785e60bda377c50b0ddd2dd60e6912e83eb) (ReplayFast.packedGroup 6 0x18e431b8269055a262c1328b3506c11726107800507664dac0ef8b23165e2bfc579909b09ca18ec4148a370ff6258c49044d395de104c62341df8652077c4b883290dd20ecc10780050c6e16ac6dc8afd160a4ddc9c0892101be2784053857f26e638dc0108afb0cda134a0efc3b3000a16ac9bb938112420adc0ef43f9889a49d2107c3f9041e00ae194802b07c225c41948ed50f2a21ec3b645bf8652188478a420f87421bac9bb83c327b2248410789e909de369a2d5c639095718dc51744a1863a0f0c6dc8aef082617fa1fcc6eb06520fe4250862106521bac32744a1968201b419484318e821e546ca84ef15ad0fe6306864e86df1aa42e48615135d0c2e2828ca881ff019c07f42df9e5210c2159c2ff0e4909fe903836e84a3046c16f406d84a24dac036815d04fe0acc13c857f154901b679c86ab10521fec41087830766094403683cd06521ba4002936b02ba1da432983f309c2421c18583f90b560fa61f4932e87f3136400283450c6e09a42cf8589145e262c543887910ee3fac0cd863f20a63a32185d36b0c72279c2df85490b0a079a159c3450c6e15fc540427f8c72191413c425185663ce49b586ab10421e5c2a5815d04fe094413c42b3865201b43748f39000a4dac2b683b30566050432984e10616078c2a885650cda128403a84aa86170ca4374865309c24dac0a0800507d20fe41858f0700ea12863558821104e1e0c3de84a102ba0d84226862884ff18dc31c827f14a24b7c4c5406d86521ba403646458afe279a036c3b300da105c105865309e60364119ce37046518a62df85aa84ff18dc31c827e87d3101491d8810865b1b7c180824306360cb43268ac307d21d02305c9b916de02645bb453593920d7c5e3410ba40a15d429a810a8bc339c45e345cd8cf2242a2e0c3af150916fe84d88210f060d8431d89f115fe4d145b145ab952628dc4c79345149115a651b85398c762bfa04bc9a9012e2c12293ce25165d12de179858a887b289c1af8b2e84cb0d841d7844d04ca0d7c57f441b84f218e48a743af8c6e0d8431d8a371ce2263a1cdca2112190e5609384c286cb1a942b68df706c90e4e1d08760838315dc010813903810d9e4e08366837f08242ba83c5037d0e2e0b686d286cf08242ba8b55159d0d962b69226841b0e8c322402b841a00aa1b1c57124d50d7e08d91ff1b061aaa1a1c3cd26c50c561e6910485eb0bd482e430797663f545da42bb96c22ffc0ea8bb8851307bc5f4427f94862a2c8418a5084df1bac4e8426ba1da1cda134c6370c72290a133ca490c762d8a128c58d03ce2a62125c1d71035058605680ab0042058211ac23513f213fc4fd4247855e4f9211ac4f909ee281a08bc1ef022d079e31c891a826b33b451281ef185504c60f7883f080100a613f838e800b0ebc00280291da60ebc002802904ce273c0f3412583a20e52088d40b19f100161d780050222261a039cba117b207bc4e44005916208d409a8005024a04c40a48b7b1ec201ca11ac8b1000a273c1d789c483cf00140a4416181860622095c6310c6617042584005800a099c1c5867b07560f1c095930d0db60c849e88653056e421c0a9c3ef0e8104b660c8bb682570014133838b078e092c09586db06420e4c329412b800a099c1c583c704960d9c088c66b249102467478e811cb625ac6c44005939e0012039ca2110d500161d780050c42221c2e68028800b01cc096809102a6094412383af000a04d47fd86c50256032622f938714422aaa048c34107560c1c1348157019209bc092850f1bfe0442002c07301220014092815304a2091c1d78c491fa2058c1c7409182a60a0413d8005024a0d7c089807304a2091c096813d10ae024435e8161240e079a048c8f90cf61b1c32a85a10d8e15e49f081e6800b01cc1d78ffb0d7e054c1288235000a3124318866706910016039815304a20ebc7fd86bf11b208d436288f9025a3b44123813d0122476c7e8864f071e0a640a79151087a05940ae909b10421f6422d8361055a00141448265889211344f8423584f640f20aed1350bf5054e03983af233604b4092815301930c541a083ab0cf60c1c13480c904d6033c4064153825a0ebc33d83ab00e60d048cd902707361b1418a8135024a1c7c0a9813d022605720b0c71f02b9054e90380cf083619a42b484af095a00e41358235057609941c7816102a60cac15142659bfe15920f3c039095e16fa096c73300e70e2c8f986db075e04b403981350c16224c4a7836306ca1b1412881e70a4e0d0c7d78264868709448f99387087904b64ae838a80e70e2c1d786a900e60e2c12392490cce18c47e8874080e747cc36d812d004600cc01b8343189201cc1b288570d8a05ac0b682a3055219242d58556825b12dc1b2813102da04946248857025912de335866f10a910f612387e7193627f220dc7f904d64a7411a440f806e108a1fbc69b22ba1e1c3e343c98c6e29421d8c339079e3ac21c5c3af00510d6e48b93f1280d0d1631b863915050a2614483610c7218dc2d28a8085130d842d282798716321a129c4b7070108b631b863914b9057635688210fb20a241b04151a58e1e943cb929f2595042e96080da80c31e1c8ae402987ee00a41298ba9045900a601480610aaa042c0a886bf0bc209e4353815d045f0a44327415d8d7e193c1e3867b0632)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec4d186b110561eac4e483d112ba289a1e8cde91d0642921c6c13d06bd0c4e183807b00da4dac2a583af00160c4c1b28b0f1ce232cc0f78e09178d0d965e58ac0862726e41898f9c863b01ec9b585e50dce0c8411f89eb0c26288a189c82110561e5c3d593b713910c1e2a48137800a01b49b5807b13b62b8c7388c0e80f700141838637062604dc18e807b06c90e0e7f28e7e80f704dc399806d026e18dc1c18639192618dc5e0807b026e04f41c693d51df50e360f78937126a1ab46e3882b0f5615242008c8307a60f442c1905287071ccc60343658e6627da18ec73322690c1e31c831300f618dc09b813d00da426c18e882b0f560c1c09e909b10421e0c41587ab0f2e0d945f88bff0a9216145fd436597720d162a4858517690c1e1838adc8627154403dc005068a01ec31b8137027a01b41898365071a1a7c3c983cd06be2fe463781ef24790d9609e8add281e2bf434f81ef0ece1e4a189c639027a274c4fb89c313361a7c19987930d6237641e6882104720c4c3cb906d22090d1603d8637026e04f40368639213620ac3d588210f2e1e0c18e8345060e2fc47388bb2860f2bf44dd8acc80f718dc09b807b060e0d9409e86e706be44fc63b437780de30fa1b2c1eb16090c1e4fb81eb8d3e44e2096c11b06ae174c719407b826e04f431c863700da0c741a2807b213620843ec87830c7204b45668bb306ee38d2096d09b10561eac41087970f060f542cb8bf1214a0fcc0f58897112a2bec2c7906280f704dc09e909b10561eac41087830f2e18dc0368345025a1f6431c936b0642116c9ea836507060e947b2807b060d0e0e09b813d213620ac3d588210f061e5c31b806d068a04b419086390ba60e947a5837700f70f542cb8bf107e607ac44b889500f62be21bbc0cb17490d165fc8add1bc62e62096c639045a04b4517431da13620ac3d588210f06274c4e1899b214a37a483e909085c71b6c0028ab9166e48d4199854116c90aee157927e846b0f3490b4137826e18549b58140826f01b409b8637000a09e431c82e30d0a1ab441088270f061ef4764831d06ee08d4036800504f20b8c34286ad10421e0c76485d3110e1b6c41587ab104e1ef44a1863926d601bc1a283210ca6138415d838313e50aee34286ad10561eac410879702620aec5dc819518b50e0e4e18f931c990d161a2813113150dde0368a5d180e0c8436d88870ca6300c2708be90ba63e4c4ae8bfa863b01b400281370c6e09e417186850d5a20843c18ec910561eac40f878d1f42250c19886390b96205418e83d71bea467c8f193c305e614b482c931c863b01b44e98bff1ce22fe45cc89d50afe2ff2171c06d0c722d845a289b1148607bc1908b370b2e2da436d88870ca62d9427084411cfd09e656e8ab915fa266c34281ef0d5a4f0c41583d70f5604c4582423580da08f209bd36b10ce04da107c45b1eed04de0368005041e18dc11e82c1215e107409b800500da1ab4410881f0f061e5c13c82e32122425c2e59331063a154411a93150ec62d6a18ecbfd09fe2fea171cb37177a2edc5788bb484f32b7455c899b159a128c57d423d960a2da460389f717821a1419883cf27863f6c0ca900a841f01b43738005213620843cb86370706083c15f83210ca6193c3108279047a44149a082af02f20b8c17086330c624d5436283098cda159211ec38307e6136484d882b0f56207c3c688210f0619fc59b8bbd1732231c46283311d920ddc4a185af1dbe478c6bf823d047207245d74279a13620ac3d5881f0f1a20843cb867f15ba2ae45668b0123c64cac7cc826584be41b2107d09b10561eac41087970f0600142d5863914ba262c096cbf114a1047e184863080db0eb4036922926d601b4096811f041e3b3c132412d878604b2132c329163200142f289ad0d563654410882909c21e0c3cb856904ce1fec7f5833314e6167c0ca86f70e8104b636f85fd0766128208fc06d110e047c18e806d07ca4ddc6dc877508260ecc151411f823e01b4443806d26d60ca4269922900de18dc31c8269150e36544de86b11c5a16bc2708a7f0ba614ac773406d9d9e4dac096826500da289c9b58005165e05741e1831d075a0b841ce8be519ee0abc6728333246605f45b5406d84ca04b4107936b0a363234036936b073a15fc643406d875a146c9b5812d041e323419486e9025a09949b5806d0afe25c41f482788a37146c132839d041e4dac09685491309146e107936b025a099431d8aa50b0a152454c44d3800a16aa096cecf0259077e00283ad160104b609681df0c6e083c6498265073a322c2a4857b1905077e096936b02b904b6374909b10421e5c0ef8265041e18e431b84d326ee0e741578b07079a1524882812c89a718dc132820f068a15242c28a7e875b18848d14265841e4dac35483b30652099476785c90dd2134c2df8971075a1aa40ae83612136236441087d90bca046c28d84f52505134e9b583b30652099476786e9000a134c0ae909b10421e0c31443ad9e264ddc1e1938112420c242fe80db26e6369c336881d2505099613285bf1d9e17241d9936b0c6e3bec35588210e8e1e5c3ec83ad26ee36e49c08921055e02541e681e9220a270c9f38bb2875b18e431b82ad06c2262c1d6933684cb3b3c2e48ecf07660ca4374800526d60994269c3c31b724ca42fe84d284cb) (ReplayFast.packedGroup 6 0x491c21681070dce13c49f592db080a2b0c0c38908820f44948be84db248e16dc9f5905509e61014074822904462aec080810704fa05da114c4db09e603bc0749309224a10b426d86770b6e45f492393eb0a0a10140868fc90c0a13cc07780e909461d0411486a70d6a02da114c5b7224a15249f5410d8ce608a40868aba859b037c752422580d6022c2678720812345743108cb10642194426d867901720c4c27940578a4e261466a4013844a3f44048858f00ae017c00940918e8210ea009c5e10326089400286270526188414c8281052e0f442c7802500760b348b7847f227613143298013055a2b6c6cd81650122026c38c871520f21eb48de8e1328a6383a166c5e10c4e163c01d829705020a641498193055a48842508c4105de0b3482145e58c6e0dda2f0c5e10dce17222f0c225057a031406c84f325fd17268ed864e8b1f0894002825a8577197415d85f48a6b0ecc8d6452d898e12cc868452b8e5e1ec429884d527e620ea293c98518d10b9e15b82e68a373b1c25844a3818a4472250ce931b12122c74844778d7a47d2019c0330042096a237c4d51ea9110609e83f2887b465485382e48843186c35c441d8afe026213acac704e9102e61e8a788723189c2dd936b08de21ac55d912486ab0e448f585da868f176c2ee805f101908ce1e59024840f01bc5fb41fb83f60f142108419040e0f8411941a3868e0d5411b82e905c2025415781a3230a44121a3c7810f1241cc3a5910503460abc4e542338466036a08cc347023107ee1e283e303f50fa62268af687cf18849f443438d4609cc1a143d389ee1a34409425182fa09449a04119848a04621e8c05b04b50d9e1a3840a868718849ba42b9857209e20e0c0a303810c7e226844b17f10c4e2bb812f17dd0b8e334924884ff1e0c3cb823c84f315c4928827e847b425c3bd9340837f06fc1b38fa684371ba41f392490cce4dca0efd37f00f502662c28a0680f7001403682370c6e026403d81df0c2a38b45a941df80da08dc3bc806d046e2d140ef8b6527360abc1718b371bd208f204cc07b0c6e086c03d8099048f1a1418f806c813301ec31b806d075a08dc5b28681013241ba10dc06d0c1e08dc71683ad16c9077e2a0809986662cda03dc63703be01ec31b809904f101ee31b807b03bf1854574407b8c6e01b40ef862100f5077e55c86850d5a20843ff806d046e2c042d785d515d211342a88af6813318dc04c860f03bd026631b809915721a1435688210f2e18e4517821b0dd24e6c8ae8323055e38dc6d38acd067241541a183b8843718dc04c806d046e2ae434286ad104218e451783c30ffe1e5c58085af0baa0c8c10d8b051b2a2acc1728acd055e0ce441f83b884372bf4574844d0afe2bdc1ce8afa813318dc036823703be183c73f85af0b56173457b88210ffe17542268ae880f71b9c11f915d0b7a09ec920406d80da4dac03d8073180227c404c8c8d03de086c09e8247193248f4183c3cd2659091e10d813d00da4dac03d8073180227c404c8c8d03de165c5dd421b80e64dac03d806d180227c404c8c8d16c6380c64c81ef107e474204cc00500e64dac03d8aff013201cc9b5807b13e22bfc64c90af18fa36d410d409980da4dac03d8073180227c404c8b63027a426c1d78bba8133026408d821b8aa231c204cd2971fd618343c187a50dce2ab2039c00526d601ec1838073013201b409e821b048e0c4c1e887330d061ab441487fb19de07bc95286f487a301ec9b5873319a90c4e3998a26848f426c1238365075e1dcc5ec424794361614505421b93b6305c5718c210d061aac41087d91b7e15ec1898c0e813301cc04c8551027a01ec9b581eb07a502662a8867f00e604f4356882b0f560c1c04c859b00f64dac1e883d50b2e42941f981cd05e613643fb83af16262c2c23b8702813301ec036936b13b6305c5718ba1013215446074073800a01ca09bc247273501ce09b863b060e086c20e806d26d601ec59083e900e61abc410882b0f061e5c3d5843d088212847f584a3079e37840ea444190561eac2204073964201cc35743659626161459140738d92207c41583650f56488c4c289d500e50fa659089b9141627247cf93e5079e207c415878d0f560fa2251c13117b112865258fef19dd11065978131164510f65c28131172110762a8821a875f208441587830f2e1eac5f8438d90561eac37c83fe86cb20ac3d588210f2e1e0c5608bf1167d086e036936b00f604dc1838b2104360d94357882110561eac1c68e71194a32cc2c28131197d0e3659089b9141627fc19884f7102a16b44e4831d848e18c210dd36b00f60c1c31d8137071a0c7420e860d16420ebc10d860d0d5e20843c187970eb22f943b1852684370ebc59086af0dce20ac32787ab043510769b5807b16421ab441587ab103e1e344108797075e0f441e78f9907d34cac86583fe87a710f465f43d18a6a2b521d7cac10c162cfa18ec30726d601ec5908a0b13fe0c7435688210fb240244f5438d80f64dac2f28361146e36d454c413780da4dac183807b182e04dc2a88c210af60c4e2c28c1b0da230b2183c0050a924dac036807b060e0c4c2a583af07a20f4c1f4838d12ba32fa1f4c13d2136208441587830f2e1eac5f885e087a704f4591882f247a1ac41e6882b0dae1eac59789bb15a90f46005813d26d6)) (q (ReplayFast.packedGroup 6 0x3746f380031e6603a47ac806305f500060018f3301d23d642ce84cb00c6021416c84e70f9a1f2c3e890690ea6016c0fa809b0002011c01e8b751e92379c1488f4f061e027a02dc07d1d6e000c799805b0186064c0cb82b280fb03a47ac80031e6616742658063008a066c0708f5300fa446c04d407d80b603a47ac80c7096a0272001c003018e030c06289df01d63a047a7822700fa1c6406180c5018e277c74080e51bce016c0748f59228e202c7a9809da48e3d5a03ec0c3018a031c4ef8e8101ca08c46f3405b8ab201f404e8f1b017e3a040cb81991e663adc07280eb01be016c15140df8006156403e809d1e3602fc74081991d6e040c202813e817f000c3388559013a10142b58f1b00fa064c05f80df1e66065475b810300aa4fe42578a04813b01f40c980030186453203ec07d1d02027479980eb1e9e03946f3806305ee2062070c4bf2236440a04ec1cd01d23d642ce81f301d23d6403181db0ead01f60748f590996000c03180dd01c2037c6f38f4f1e6601942ce807d02123d441fe81f5013a1d32084c1cd021214a42ca87f50eae07ca03ec0e91eb2037c799859d01ba3bcc2d4875120f201f215ecb831e35089e15f82c905863d247a6822705790bde001866b0ce203146a782bf05864e447a6407d9bce018c03e413f8326001409f42d981d213047ac42b3872e3c6a0e5c4c9097e13a204ec3cd07fa072c20b88da801b4df47ab400381d23d6406380c3018a132c001859d1e6603944ef8de71d02003404e40ed8a7614dc2e7409d80c603a47ac91c712ed0036001800d1eaa030c06280c701d23d642ce8f3313be3a046a784b5097e3d5c7a9916505b245ba006c0c3018a031c0748f590b3a3ccc4ef8e8101ca379c01e80eb1e9e018c0068f5d05e6430c7ac84bf1ea63d3c15f82c905863d247a6805f0139003606180c5018e03a47ac859d1e66277c740808501ca379c03280eb1e9e132c0318f5d05e60bdc67d858921da1f4a001c00d1eaa000c7408f5d01da3d3c0738de701d63ccc03180e91eb220b43e7823180c60aca076c08500d603a47ac806305e61f7c11887cf1e6641e407280ec813b43342c7400381d23d64265806309da037c79980dd1bce03a47ac8063094e000a006c00d013a3a04253c0e108f10276006809d1bce039c23cc4791e9d02760748f590996018c04e87cf056741e44bb4105832e3c6a006c0e91eb2132c0068e8101ba037c04e8de71e6603a47ac8063000701943e787cb20f22dd40018078813b018c07484ed1eb100360748f590996018c0638085001a3bcc03381d70ffa1c9c3e587f509ce12fc25a8f531eae3edc2ac85950a524592006c0e91eb2132c031800d1e6603946f3803d225201e2006c08501d23d64265809d0a5204143d68b75001a1e1c7ab84b5094d041603180e91eb2031c3e584e7097e45947a9409d839a02140748f590996018c04e87fd21f21f2c2ac84e7096a041204ec0630a7a23f2031c0e91eb2031c031809d1eb612642498de71ea6039c06e80e522ca3d3c7408f330a5214f42ce81cd1de6019c159847985e63d72159c0e91eb2132c042858b21f212d42ac81059f6e3d5a04ec06301d23d6406380bf1a9e3d74266809d1ea63ec421591651c8a178c62b85f70a5214f4779806703ae0acc7a780e101d63a0479980850b3a1ae475b852500ba041423c86b527ee3d440c982ff21e11ae60cd902d26391ad606180c5017e280447842b380ce3d7406180c5017e0c3435a8e8100b2037c5008f3311e2105c7a886d71c4e0aca35ac0e91eb23d7417984cd010a490c3f98640813b03a47ac84cd092a379c07380dd01ca3d3c7408f33097e02742ce91d880c703a47ac8c4b1eaa039c06e80e500d61324243848d1e9e3a047998f531eb6021403190691eba0bcc85a81c90d4f059c779406380a6027425a8f57085a018c22e85251d6d027604e82991e91018e22f80630bb23d22074c0e91eb903b64bb8de681d303bc7a782f301d2379c0718e81007a02140768f3309b2073485d46a3800a2c2a15cc3cb05d20b8405182b88d4308dc9b44655a62a1e047f3907322d621848bb43c18782148c32a466f8aee22ea32ad3bd19e9194611b936a8c8b19dc50643c187822aba319c3a1235918a62ec845a883f109c25c841f2222026a30dc039140247ea015cb410055182e16584028bff4b9438045b59bd6425a250c12d237d108634a842087a316d430d8695186904b63ec878302590b3e25083d117da0b3c9b78c4c87a30b3c62692cb07a2314c36d82cf189a189c2e4936a87a32e9c1678c4d0b6e4b2c1579265046e17744b9860d1bd23142167c3d1189e240447e85c500de314c80a8ba7059e14cc62886e10bfe08ec2d8830d20cd17fe53888fd12020f4462785c500de314c80a8ba7059e14cc2af8c508a670f5430785971bd218e41f98701039a3a8a167cba706660f442e2806f18a640546278bed0a6631440bd860f0d5a498c31c8821046e29c41d087970786422416793768a6718e453885278c564ca2250c00515d90f461e8802d19610f461e8834302f50f462de80611b9d0c4e3d5878b0f3a2fc213ecaf521222ec20c3c6ad21361a0463540938126061c328422981ea14ca111cc3900f1061e2db81870bb9025e04b8a3a830f16dc96c410781261b9c32640938126136c2db912522fa) (ReplayFast.packedGroup 6 0x3bcc07a81c900fa3d5c25a804707020dc4246859b0a2a310c7ad407d81d6059c77981711e66014c7ac842d00fa12349368f5a80fb01f47ac40eb9eb2003475b80451bce03ac26090ac81d73d646f3912b1ea6353c625849901d63d6c7ab8f83239a12d438c871b208e1f54275859b00ba027e8f585f70be6187c2ab852119ba19ca02ec00d1d6e14a429e93cd1de500262168529001a3adc00480eb0a7a3bcc0eb92cd1f8e1c3c4bb80ed1bcd00260048f59002f136c04e86171e6500260048de70a920172004c103002e00247994017801a3adc0cd859d013d00262948f550206003475b804500f2132438487b108da005c00180091f8e20ea02ec42d00b9040e21684e1189603b6029854908b903ae075842d09be3f248b787870002353c7db898d0ab216f408680ed1eb213cc6d8854508b503b6294800d1d6e0004265853d1de6092c2ce84e501da3ccc74081a722c5040629e8ef281db02140068eb7000203d40eb9045259a0bac398801d20d2229479940eba2de16f47db840508b6186449740e989b6185a072cef3018a07240068eb701c23d4c25c83810b360372070c5291de6037e1b6933281bb000487e9332818b003475b931d0e6241a425d88a481774c74779409d9eaa136c0008d4f013a03146f384f301763a0402880a90172104a062c09d1eaa003475b8075017e1c243878753018a064c0cd8e81107a488429591511de5031626d800109e6030e2cd8444817f00348de8eb6813b3d540f4800d1d6e3c6c07b8195038e02746f3803f01861d443a790790e7a01e40c080bf2441030e0068eb71e36071c0ca84db0002211c0f9409d9e36136c006800109e6168404e8e8100a206e405340bf8ab23eba05dc59b0176169c79940bb810a1354035800d1d6e00040e6819b21e207cc17587511586411c0f08ef30a624b3204ec00d1d6e011404284d500d6166c07b81d30332169c7998b95221e43c43a782bf05d61cf40c0876b0ab20ac421188411e99018e3df8ef280ab14c43534027804e10ac02a805d80a6117202acf59004e10ac3c38f57007a379c0068eb7007e166c7df90c90f9d00f625a845d00b23a02013cf530b363d6401384cb007a01260b88de6807b1254894931a804f3d4c2cd8f591e66009c6f38013017d009e3c386a71ea63d647ab84b3098e166c0068eb703920e047408413032602ec2d44013a6364314296400d809200340618f52801b00340b68de700aa3a0401e80271eb2169c799805d1eae134421384b900c63c6c009809d0f89004e0808f57002612942ac818e813b41e488f4063832e107a02ec00d0092152c3c3402782da379c265802680ab00040099118809305b46f38f5500923d6462584c9004e3d4c29280271ea6004c006859b0002458c9888e81085a25dc7ab8713096a0712024cf55001a004c0b68de70b4e168479980491ea6017441e85251d02058c2a585551de614c4167849126223f4c7b08f5b00620e6c314806d031e0414507404982da379c7aa848b008601e4384852b00c5009e009800d0b36009c98d90c521a1004e6a7800d00263a040008055017202a2009c00d0326166c0098f5302da379c0248f33013a027c62580c388561494988409f92ee1c3c3a98444813b027478d81ab001a353c3dd409d80923ccc0098f53001a166c5ca8751208e1494988816308563bcc7aa80fd107501260b680131ea601740c9800d034a07f41048f1b0092057c77940498b4e03f40e78de700ca02147ac809d0e5e01240a284c9098e14a405f8f54813b3d646f387150e1247344bb8f57189610b48d887868093073c397873b0ffa3f640bf82eb07b60dac1f78f50802700340b18ef302da01240c9859b1bce44ac7ac85a71e6607242d4910f0ea241e48468f5b0c92004c7a7407d8b3a14ac3a685a8804f000425f91191d010036062816d1bce027403e8f5301ba009c0068497013e48847ad8f590c3e15349ce402780fa3d4c00091191d0212fc0618f58801b037400683ab186e0a244f1400d81ba05b403e809d004e30c42a681631de600347d48f55244214c4167400d81ba02742a6800102da379c03e8f531eb2027c88c8f531eb24c6c38987d51d02072c7aa8787001903760b68de7013a01f47a9819301ba3d6406f912b1d01037604e80dd01bf06d40db917a81bb01f47a9816d1bce010c0c980011d02030c04d871920f225dc87e92208187000425c908709462b0c7ab409d80fa3d4c013855702d614a40b681631e66379c7798043013a030c03c87090e5e2bac1b5817a818705b403e8f530002027c91090fd1eb10276013816d1bce05ac799855700fa3d4c6a78dd5013a125c04f92211eb63d6426e853b08fe191c0768035086e1b3c2ef843b06ba1cd204ec0430a52000403c87090e261ec43ea882d1eb243f47aa846f222901f60b68de7004e02740b18ef30aae01f47aa845b0c4a3d6c2988491059d0276061802708b6257421d809c818b05ac79940c3804e3f4a04ec00527ed01f6013805d21ed009e03e8f59013a01f47ac85251ea6027c28a854902da379c021931b0e161ebc01384531eaa109c05fc7871ead027e24a816d1bcd027629284bd1ea501f6000852521fa3d540b692210a920b3c298806382c63bca02dd00312ed004e15f82c305923d340098f48808f419404d400382ca3bca000c0011d02))) (q (q (ReplayFast.packedGroup 6 0x64c0f98751208e016405481e900063d5c0068eb7085600f422f857712ce09c40c88ef3263a14a401691ea80bf03a40108f590b3a000c7ab84d1039a022c2c5802100123a040188f531eb216740018f5709a207347ae82f305f23d3c7a680a5032607da02ac0211eaa01540b38c4a80ab000c7ab842920f2416c0108f59001a3adc45a8055257a379a018c02100123a047ac859d00063d5c26881cd011612cc0098de70062124c7ad8167053e3bcc7a78067096e3d72023c05d0e721f547df403189ce1f443a981f30326104a010c03100fa3d4c0e680031eae003475b8021008e3a0425c88a504a61c6438a857b208e043c98e809a808f00c403e81cd00063d5c0068eb7013a3d541128047208e017c910409d8062000c7ab84d1039a022c0008d4f013a14f402e8ef31f8e019c39140478062003475b807d1ea601340e680031eae089482d907901750086010803100063d5c03e8f53084e003475b804d09a207340538e81016a3d54112804720b641e43e184a5089202ee03c935700aa379a05ac0031eae13440068eb70002353c04e85290a7a3bcc125859b21f9029e21384b9114a4444252409d9f52009487e80a7123a4a3a023c03100063d5c26881cd011601ac85a4021801a3adc03e8f53009a000c7ab80211e3603dc0ca855b008e0482010c021013a3bcc0b385a10b3600c40068eb700fa3d4c02680031eae13440e6808b1bce01948788721032641e46ef80792292158c91085111f51027601085a10b3600c40068eb700fa3d4c02680031eae13440e6808b01ea3c9482281930a5214c47aa8fa9006a10d423d405f82ce015405d4021a10e00c40068eb700fa3d4c02680031eae13440e6808b00be008404e8de700ca1c8483c904700f242349108f5b09ba0174241861f0aad027604e84131d010276018807d1ea6000c7ab84d1039a022c0068eb7097203a404e40219ea6000c7ab800d1d6e0004261818b004203cc05380ea80bf01f400680b500be4bac9d240b58062003475b807d1ea601340018f5709a2073404590bb1bcd017e03e80031eae017c26e80b51d02059c07240b59eaa3d4c0018f5709a2003475b8d4f02ce014448e81af1ec63bcc87d855f1b4203d400b8f5b0c0a0da202fc00109e5011e24f840c8063017c6f38047000214a402a8f551f520bac26e803101b6030c78d81e30169030e02f8de7008e059c77980031eae003475b81950ab6103439d874d0186037202fc075008e14a403e800300be4884062c4dd22ba120a02fc07d00ea011c29482eb001a3d4c0f48001018a3d5426e8fa90062036c02f8176818b000c7ab84d108ce45642f3808f81c23d6a02fc0031eae07849af805e808f003475b807d1ea601340018f57008e3bcc0478de7018a3d549108414818b0bac00084dd0a7a3ea4018912d016b3d4417f8f5c811f1a9c023c0b500063d5c03e8f53084e003475b804d039a022c07a931d2202023c6f380c51d02011c7a782ed1e9a038415282d70bc1011e02882911e92085c023408f9f8e1c3c05f407d80fa3bcc04780df00063d5c0628e810a7e0c8423c40df80fa3bcc047800d1d6e03d40018f5709a207340459044811f14a406f407d80fa059c6f3808f1eb6003475b803f00063d5c26881cd011642ec070cf5d05e619247a7408f89223d5429e836c80fb040c0828f1b011e03840f0807d00063d5c26881cd001a3adc0008065007e01e4384870f0f621eb4087875305d607cc06d84dd1eaa10a49ab857b095103860828f1b00063d5c0728e81107a06bc0d680e1059e152445d845a820b000c7ab800d1d6e03dc2ad8b83081a379c39f904702ce3bcc41d931d1eaa14a41b64103801a3adc0c9819b107a3a02075ce8109720dc204ed3c92169011e8ef8f4c8013003475b819b008d000e07580091d02000c799800d1d6e066c04e804681d7000c79981cd00123a040068eb70336011c26d80010f0e14a429e8ef3108e1ae2074c06701370194779807d82ce379a004c0031e6603a47ac80091ea607342ce807d03e6064c2098de7092a0bea03ec74d013601f40048f530ea241e498d8de720b6015427140e980063ccc000809d0f0e152c87e400381d23d64075807d0006040c0048f5302e2379c6c8931a8207003475b80f5000503ae0048f5301361c2498d8048813714a40048f530f621cbc271805d1ea901f63c38f54802f20ec29887390f724452004c00d1d6e01f474080090f0e3d5400b804703363ccc0b88de71896088c38481650a563bca00bc07d1d0200243c3801680fb016400080a723de0f2c216845d0cde203a02fc00d1d6e07740f082bd1e65014e6f380531e9200043248f4f1eba0bcc85f87110efa40fc1888e81057e47ba029c0650b36003475b80011a9e017c2ec864909de1b9c7a7805308be20147ae86c705e610b47aa891d09ae3a0469f86171e6607340cd90f080a713cc2b9845a808f3d640068eb7008a03ac03e852900a63d540238f5302e2002479981671eae3bcc25a931d22c2026a023c4c9008d014e0068eb7008a14f4779805d01ea1cc4834872b220604847a9851500a643da03ec0eb1eb2003475b804500fa3d543c38f57096a131c04d871b0faa13ac7ac859d01db05c4799407d9eb2003475b8045099201f47a98047897e121c023407d9eb21324075800d1d6e01140b88f3302ce) (ReplayFast.packedGroup 6 0x20843ff85d50fb2147c025882b0f56207c3c687970f0613ec27e865f0cae05dc0d28379000a2b3411c88c7176a43fc4ae826114be06aa0c5ca7f12ba062a0d8c1b300f618e431b8c3316b618547ce882110561eac0da82370ef206c20dac79714fa0f2c5ad93b7176506ce0ef8639174601ec0ef863714ba237c5a28be907961a1430a89b7063e05dc357865b09f22fec4108bfd12ba1ffc3cb8571120e319460385d5062e2e6411b8b9f05c106c60028af683572da45828bc117ce3b220d2c797079e4cac7cc826507fd06663d1882b0f562cdc96390a5032f07a418681958b86063e1e585710572287413c418b95163b5c521909b10421e5c2bf8a810ae2254c99f8a50830f2d841eb8639124a249c647860f1cfe0fcc41584d90c7e1eac1ff8a5b1afd05fe44285d482ef18541fc4165a036105a0b1c3e1076d057e8b9884c828b27d460281ef192104fe19182751241043e31b8ce2821b002c002808c82171ba48a04029852a00a2084cf671ed60ff479f41079a4a1b1a081c5291332161408141058c6e31da081c57b14310406370862b1c6103ce848802c81db4d040ca909681d704f435840e98d0a3f844118ec90d421ab2072c6851fed01161e581c0807f00fc02240e1839e4e5206fc3a506cd010602090ba81bb0f2c5f540c79de2117a061c0bf00f2014c3138ed322fa0d0c11b824f07220b3c061813d030e20843c190911355030e630858518d902fe03c862722fa093c520863b16a501e603c8bac816b04f484d4079816a01e437a85550a9a317405dc585059d02de31591a280f31bd4633817b027a498c11b806d0dea319c33f817b027a1ab4410879724c608dc48780b717e601e4054c6e926ee0abc88283cd015102de37a8c670cfe05ec09e86ad10561eac410879724c608dc1ea8de9214a17fc157830d108a29da05ac00515e502a61d093d8808f011c8be40a7900600b204ec09d15fa18dc2918b22813f1a543708aa10c3e3b0a04eca350c762bf203cc6e907420ca40fd4063a82221d40898179282900b6031809d17ba00245d5802d17b6184c0028ad30d021aac41087d9013e376432f8519013a00245d584491771018e0f8862500c601e45ed4063813e00147698ad3167a3b243c08ed3167a001456981f10c4a02742a68062813f08dc9b581f0813b154c5ee81f117560014569809d167a1a1404f8bdb0c261aac4108783014b397c9b5409f800a1874569409d813a00b60f8802d134102762a98bdd027a07c45d58bdb0c4e15245e7835508d60e947be409b8ee24e1c87a834a811f154c004407d876a3dba03cc6e108420f449464063979e002427b8edf0b5e4bdc5ec405d9a2201366ba848b1add0116022804d1b1500f6160920d0dba00f402e8ab50da9017601e805d0dba4c5c36a84f115ad017e1d980b6807b017491486dd0ada036406380d700be4c5c26d86d5007a159a02fc6dd0ada1b3c36a8663080d01762b686dd07862674363405b86620f4a02cd2d50bb901562248d9880a7189c43585b722fa176c08393eb06fe45fc965404982fa1952023c5c9259500f647881bf0cd2042a018c1790649009e0f787ee8043046c50d4017806e009412d4009801232cc00b85231521004e1ea8440801b32dc0098c0d178a008465c80051612003496582af26d608dc8488781265a41cc18a4021827a2f142cb83d5039a110484d882b0f560ffc49e801709b224fc8314013978a32dc09e801715220f9465c909b1042004c3cb8783002e2a441999091046e4ddc15783b9079a0e4a00bc63b18dd004e0028b08801b32cc004c63718dd000e2ba806c800300c46f3801700063d5c045800d1d6e00047a980090a5213440098497092a3d6c7ac853d1de603d40eb80e12089004e004800d1d6e00c46f3803f002e3d0c02e400980263d6400b8009103a3cca009c0031eae00047a984270062379c24a931b002612cc22a87090b8a1eb4037851d043d000600b842b000214a423e80091e66059400b80311bce14a41b68f591eba13140068eb7007e000c7ab808b1de6075c0108f4f05e642ea010cef303ae00c46f38f5d01ae036403280091e66000c7ab808b001a3adc010870920f21cbc23482291ea20dac8ea4021806202fc6f34001801a3adc0188de7007e005c00090bd00b9000600080170042353c04f40018b3600047ac80031eae005c01e8047004d00f60008f5900063d5c00b842b0aa200f2013c0170aa2009a000c0210062005c000805321f9008600b80091e66008440e8f5880433d6c0188de7002e126416781010062379c7ad8499001a3adc01f80790e121cbc9e6401780123ccc0b2800d1d6e005c77980f500063d5c7aa8429099e20ec75e8730802f003475b8ef301ea000c7ab8f55099e00847a980312442005a018c00901d9008677980211eb23d540048f3300623a04024800d1d6e03d40018f57099e0024799808b0b4e037402d81d70922023c82240319de600847ac80091e66353c41e81b3036205c493e402180063d5c0048f33000212d42598e811ea601648f787551e36073c7aa80031eae008482382251eba0bcc17c8f4f05a63d32010c00d1d6e03d441d8f548013003475b8001039a00847ac80090b3a3a040188f5322c6064c0f98751208e017c7aa805500c5017e0e680211eb216740048e8100623d4c000805f22c6)) (q (ReplayFast.packedGroup 6 0x224192879b0e9601dc0118083800a0272011c79b0e96034409c802280ef003c03b886500a621a431b885880ef021c04291830032023c01bc5550031008e00780071122057c450805301390066007886d000e23cc00c896d22e61d14839818911a90066029818e801f003c499800f004618dc00c4023801e25b400288a70046257c0a08087011615ec8b589550a922522011c571001e064c011888901a624cc31b88bb12f1008e067800f800e1554011800f074e021c04580851d2a00dc7934023801e4954043808b010a0fc4011808311ae22b41eb807681074954007802307e219d4043808b010a020c45f83cf1e5a3a740d681af128d020e92a800f00460fc4043808b010a0f5403bcf2d006e3a72011c8f511d215fc2c288e725622392007c023001e49540428089006e020c04f8e87023e01da04fc0850112047c1f84083810a02247454037835e00da03bc6cb11ea235c1e788be806f06b48bd400f80463a9c00786e120ce136c96b80ef006e27940c18422804701dc0078857010e0214753808325ae008c04f862b0276431c7338e770bd239d2041d3dd0106021c04286b71cd5020e26d808280ef021c04480af1e3e4b2c00786750dc201dc05540af89b604ac3188571061101de42d8087011201da055c6f31101020e07184f280ef16748a18f0e801f4954055808300ee0e24042808b01123a240078e9d25722022007c08b00ee02140418ea104660e240c88e61001e02cc05780b102b61b2c29488f511ae0f3c135814a8157020c03b9255010a022c06c83891bfe3a7404580851d4221ac365897f0c6e24da03bc233010601dc06c80d724aa137c1fa81870322059203bc0ab0106216c1e5925500ee42a41724077810a020c0448e8b24aa216c1198e8700ee056a055c2330106495407c86970d321a541f88485030e064405540f98466495433a8147232a061c8e080f90c59061e92a82330106021c04580851cee39b40ad86cb0a8e23d446b896112960f3c8b588bf0fda1e747358843073e22aa0a3d2550466020c33a84391f6e491c258851b006a051c0c892d302cb01dc055c165015602140ad8e9f0a6239920b2c0851d363974298895112ae15fc4a64147a4aa08cc0418087010a39dc6e98e6f028e056c736837d1cd5056e36580ab12de15ec4b04147810e02142a381e502b639b41ee8146823f0ea474240ab91ca255c1ea88ca81070f2c33a80830db2496404186d9000a02ac8a08165023e18dc491411f810e022c08f916a82cb18dc48f411f823e04e631b8896823f1fb43ce884301ab18dc46340ab81061b64002808701161194468895b1142210c3cd91410fd645ac4a24083810624dc31b843b12fd020e1e590250dc24504041857f124618dc4ad92cb05ae2452041c087011602244748959005a00246f2832480ef06447db86750d2e4a9c2a1851b01ae03e2031c63711b9001e03b8555000e222403b86390033014c4bc400780ee0f0c2e6894900c61e6c46a83c3003201dc3758087010a022442183bd077e229c1e683390cf622f413783992262001c2e3841905b60b447344063803221b403b86eb010e022c042874b0fd6460c8b588a70c96257a00cc0ab00ee492c3328005114e00641e6857504120f14375808306464dcc46a813900c6044c08f8ac901b502ae44480770c8a059200cc01900ef01dc05580d511aa022c0438077015603544af8187129245ac3f6879d0313210c0c54187815601dc06a895f0af615244aa41418fda1e740a041658c7225e206ac00501a9058646681399fea210a06ac54d0aa6035444e894d120a24ec46688430f321f6c804892281ab154c2a680ad0fda1e7409c884301a904e62bd889a81ab15ec46540ad810e022c8b5857b127102ae03b896d12b215344a884ff010e022c002855d013a1fb43ce8843005901de09c81870dca468429386e50cea1adc3599343010e021403b80ab015a0354735866d0ac218ba06ad3910636128c32940ad810a022474240ab88e226540b280aa80ef4d0c0438085011201dc74281611e3901de9a1885700ee03541f19285272101de42b8087010a02b49378077250a06249c88e6b0eca4ba2056c087010a4e3c7e88513004606240568e6a830f061c0c7c9790c6e24ca0c3c18706c621b20c3c187031700144534187830e033c4444187830e0e744a44187810e02148c1874520e6050642188d48273021c042800524aa229c46a88430f361d2c4ec886d2306252406786790ade3f3444440cf8c7624ca051c63b112d011631b863903be01ec0c9804514863b5c34286ad1042207c3cb878d0d0a297452893e52656075470483b11c9e2de43b7404580f605041e5906b0aee033c0518139008a3bc417381c314aa12b44b340cf80f605042e283cb20d605dc06090f5270e2884067862e82ef142428285070b86011401c41418366050400491090c6e2d844938c371f3a18540bb8821103e20ac63d87ff0fb21e343d5895d0a32324c32d865f030e0fac70091e30baa3f5c2f18b6c828318dc2e28141036211344db865b0c2a1ac441087ff0baa08dc0d9882b0f56207c3c6879709f2197c0bb807b0c72062c1e58199276e06940c78bc112ba2ed20c7c07b0b0e38042c491e31fae07a4186925b0b86063c491419996ba2d7c4ae819916d1069603d83cb089a26dc32d86150d62) (q (ReplayFast.packedGroup 6 0xf340d583ed035b08dc03641ab95822c6c4d18ad5067205f483f41a586522d0421840c7818e130a038c9d91bda198c333806d007a0cb43a0863100e2476c8bf8b892326415414b8476833f06943e08ed30652067a0d2c62527b9040e0818999083a28420cfc62503330fc4049886a83231a3419340ef83ae03ba0c7c0eb23d103ce079809c804f1a7c09e80268313244466885230311047e6fa84d907ae0cc43d5878b0e0a0ffc2008ec91fae073408f4189953618ec63f4187802210ea0b2c165002210bc0c38ba3049e303a0c3c1870012304c2c28c090afe302c0c48c1111c601b40c5c2b90ae2241c63283168313061c0048c130a9a1614604418780a605965d18c0e82c347e41ca415f845e17720adcbb306be270a003c0072201052e00385328083001c0204147800e297a0a0c00721e104ee003833a8273001c922412b800e42ea07fc00701fd047e003925a81f3001c92140ef800e411206cc0070e3902f600380bc8037001c00d40d7800e1bc206ac0070dd903460038726819f001c39140b5800e42d2059c0070e4102c600386fa815f001c81a40ad800e3f12052c00720a5028e0038830813f28b413e9263149d023e7bb8b9b1ef9022e227808988960fa2043ca672689021631b8bfc80ef00148a540638d5a20843c19091138e39c45e1403780c600dc55140638c76322a01bc523006e3392023c551008900de31b8c8a803318848b740118db6189c023400f887626a2003c007003220840758007001e00dc00888ad0032208434286ad0c1a235c3d2806307fe0f3436d9217008e04ec73f88d080c718341868242802300644108007001e02240318685212a1ab4186860d0022090c04f40118112003c0318f990f323f84003909500322084342878f2656004405880771cfe3b2c7e740778112001c00780631f321e64074801910421a14356860d212a0c34121897e80c7006441080070d6200144468089010e370c11b9369117218dc4594037800e23bc00cc0190f2e210c1a688c70c7621cc31b8523006d00660028797001e021c044888f064a07541de88ab060e2232007c063001e00640038087011201dc0ef80b52452235c6e1809e80ef01dc0318087011200144508dc311a1018e03b800f000e018c0ef808512fe022c443813a811701dc003800f00c6077c042897f11721a1400c86ad0c2601ba042c00f00ee018c00381df0032426c1d6813b0c2601e2031c063000e006405a8077001e48a44bf4063846e003c00380190b7e018a03bd36f001d018e73f813a8033003c4108019000a1e5c01b87970c6e225c42188c6806f212445040198cee20843a38087010a006401b86e900a600b4002888f00c60f0c1f288d70afe23349a1932f1c55018e439863b118d00de0028821003219dc029922910421e5c421809d0dd21d1c0438085011222ac2bf889d268621340cf83bd03d20f349b180a310dd00663cb8783010e0224002801910862d0c4464019800a223c05288ac801f003c029806311d9003e003800f0ca223b402280050ca223b4003834302760e0c03b400f803220840028891000e38b400740198f2e001403b400f8d6204f44574007800a023c00380ad001e0014437400f801e001c0568037110245cc3a48fe10032022c43893450aa621f2056c037000a0064056809d24aa15344558585113502b600c83b5006e003c05780ad0aa63fe419886390012199c5658e3912c902be00c8ed3001e45cc057874520e6210c45640af801e45cc3a587a90e923f840f7860b1d9102b676988b681571c1c85240238c7201e2007c00f0046213c045ced30031008e0078005109a001c42580870112008c1658dc310a1008e00780071096001442683310032021404481bb046e08ec48a8868800f00642a98037000a008c0078007010e022c04280ab113a2244426809d015e13e40f78b1c815702ac01b80190046001c2a680ad02361fa40b040ad9276002447080ad0fca45ca055c023001e021c045886310ba45ac3f6879d1086214203bc89110862302011c02300ee027c03b8019001e001c002803d109a224404e917303de1d2c3d48401079a363203bc023015601dc46b40ab80ee00f401680190aa600640558077000e2304464917302361d243ed8fff0a9a232a055c077001e214203bc019001e01dc002884d10861e647f080ab10ba02cc4278ec9019e153442f40cf846e1f6c27b86911faa16b42e5843f0bbe21a2059c8430f321f6c00c800f010e02242a683a91b86217c7ea85d312d221a2055c553003101de00c855300ee021c04280ab000a00f404e8e29001102ae0118087010a252c055879b0e96460c04f40ab8046210c04f4077804601dc00c8087011245cc3a2907310860ef41e680aa815f001444c40ab9b1a027e00288aa80ef00640078007010e0214429800500ee2242011c007001e027c42980230156006404380850dc24cbc47088dd118218dc476891504b238a4448409f80460064057854d013d02be00780230b0a217c2a680188157003c1e3800b011e027c2c2885e813f021c04491730e8a41cc19285851195023e00c800f000e021c04288531122230403bc8430f361d2c8c1855311c1008e00c800f000e021c042802310a623a4371856d0426230444888430f361d2c8c1854f11c1008e011802d00a603544684023810e) (ReplayFast.packedGroup 6 0x8c33b867500ea354c19083c10c2a2aa203ac05d05360a7c6b3405d809a1994317805d0176344202ec04d00de1e1c68680230cee19e422d80e680a3013403c8ee30cca01bc06c404d8cee19e422d804d053a3584011804d0c920a7424a8d64809b01bc02687870d7645740a6404d809a0a746b1804d053a008c2478d650c92013601186770cf2116c03a812500990096011806f0cee199433186790cf60afc012801705223ba4149827b0c06120402e4025857e01bc04a80bf00a203147d4802502aa431c67e415580de03147d4802506da008c3248155092e431c68f4155a18e3462062c05100461924062853f00bb0174092c0e705ba3432073c4890922342a062cd1f1a36124467e40518536345c02890c6817f025405f82bf132a01bc35d86750cf21ddc2ab40bf8cee19e468e80bf08b6346205fc0230926125468f829f19f9025615f80230cee19e404a80e7018a116c0928155017e342a0aac4970926343a092c6770cf20afc073845b0c1a008c33286630cea0a1414d8d610c060da2062c60d004619dc33286630cea19e4062814b1ad6125c68682850c0e0da2073c09501ce03143248d74818b01bc3c380c481cf008c36086770d8619d433c80e71af6116c6b78495024a34441c5806c81cf025414e829f02963424011806f0cca35cc06cc7870c5d025601186770cf20254248848b091e0364324814b1add025604a80791a220a6c6b34095804619dc33c8489091a025406cc45b1ad9025601184890c1a119c04a806f0d8219dc33286630d8619d433c867b0296342c6a382850aae05b42d386071aa2349c0e18d3d0bd6066c3af4079853a0a7c684406f80de198c310807905064dd203cc06f0c4219dc33186791ace4dd401182851a12125c051406f80de036403c80e70cca1aec18c83850c99036614f807880df01e414f807900de0ca414d80d90002359c07481550a5234c433c8d6700b619dc35d802306de184c3d18c2902ea0e32074c615004503660378079053619d41e080011ace17a46b440bb85260a7433b8679055234243248d6500461254051c45b1ac101e603c80d900de0c84074828f01d2008c05d8d551a2235f46a582fd029635bc2458d750a7a05cc69a8d4109b2028a0a5c6770cf2116a05dc0230cee19e40a5845b0175052e33b86750cf20da205dc0230cca342c24880bb1ad503a601186770cf219ec1548d671a12005c24b849122763ba47b840d980f2265a05fc4991ad902ee8b7862e813f341468685ef1a2501e63248023053a1994317916f1a1235942478d6280df0a141418287004634246b38497093212446b08d651f66358a011c0230abe008c0cf82ac80bf165c0f4809e8047017c0bd805f00f202fc31b89e300be06e4011806f01d601e431b882b000a2ba45f48313174901be02f806f037202fc4f6807901d620840028bf5025a0c0c2a48023040e20ac3d588290ff604f431b8551059e1a0c48c8c6303de3fbc6e3859f03b2160c17880d88047017c03c85e500be01e40158637186e02ec011802b01870c8c78986e907461d84490820b02c64dcc76a866d21fa46a2011c1b900be01bc03c8023005602fc0758821000a28b453d8a75131204b45378549017502fe02f80790c6e0ddc47d81b90cfe23dc0028ae906864dfc61d814b17d1027e1ea823c80bf1714002805f06d6027c00880c30b71027e00881b900be03ac4108783027a0014291936b046e027a02fc05f000a171405f86510372148c534405f83720014008843b002216dc07486270c762fa437492db02be0ca41d6805e81d3014c2e280bf057e1dfc15f80e90f4e18ec41c8c3f1dea30da0dfc323041906e62058523139906ce12a936a836307bc11a923c81631d7405841af800a15a202dd2490cc6199c34f81b10dba016c0d781b3036e01ec00280710a462b8c560831d15a906ce0d880530cce18c4157805b035e01c4002869f0b5606ca0d7c1b1000a1a4c02d81af00a62cb20d7c05b035d06d69f282a705ea4caa02dc1b900b606c436e869f0cfa198c0da81b700f601b411b9085162906d60dc805b0d3e06d40df81c19c5a099a0dfc69f00b606d47168268836b199c317863100b606c43318237000649c411b806d0dba00f43a08777081e504a02dc1b100a61a4c0d8803d0d3a1a6c333862f090a1a7c3188775037e3bb41e081b500de049422d846b1ebe3f547c885ed0fae3b7c9dd805a837f1a4c34e8cd30c6e320202dcb8f00b6334a0ddc7811d9106e602981b0836b06c402981b90d261a6c0da83c1036200f4657869f16e21a746538005161a32f42d78bd30f022a520dcc0050d261a740d8803d036a3bb433e8b0d0d3e2dc41988caf197a1a6c1e085af100e1e6436e8663179206dc501817d03aa2d040b241b78aea3eaa0dac1b10dba001434f867d0cc61abc4108783036e2dbc58581b51d9106de0d886dd0d3e01ec2ba86631f560d820dac23706c2000c7d5806c83672b0457193e515a906c6349869d0aad06be002869323561a4c0028b0d0d261a6c1e080050cce190c59685af0d3a2c5c27b869f158a19f456c83390afa01ba0d5c30d046e0ae20d2c20b0dbe1b548f9922923ae086a038c01126fe0ca412186210c1a0694914800500e2077c58c907b079a06ac0d7802d17aa27241af8bc70af615245e841af800a01c40ef8b1920f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c6fa919f1fae0ffc1bc84d903ae0bf40524073806e01945be89b513762cea037c04f24aa00dc03789b516764c54039406f809e495401b806f268a01ce2a9854d194101be027854d02050196027855300a205940288065169201444eb800515c2046c0278ddb0a9a3052032ced3009f01440278c1d00ca019e0428c1a80cb01440028ae1002200dc9b582370ba22e72027c06519be09b45098005013a008c03380370022336c031861501d64cb40168821079a1e0c3cb804e80cf019466f826d0d5e0014032809d14260ebc016406580ce2f5c033806f00e6018c075882b0f56271c7388bc30a922f34098806480e701bc03380110b6e00dc4e38e7117864dac11b87a31c5a208459d878306a216141978503179901be033800515a1019e0028067133e2c7c0f7806f00c603ac09e882b0b2e1eac098803680df001400880370b2e054409e8abc80cf0ccc033823721221e0c3d2806f142e07bc4dd8785006e0f341e7932d170101be848878b105603ac03180110ba200da033c06d00ce16046714067942e019c008803680cf07bc2c28f171992046c2a48cae80c70144026807b16fd0146031806700560142033c005013a0144037806700e200dc09e802d035a498a031c07300c601bc0338071006e16142918cc70c6e31e2039d36f00c601bc0338071006e4374031806f00ce01c401b86391c15018e039805100de019c03880370cfe04f42a481ad00c501ce2cd936f000a014458d8639018628ca037ced300a1019e0288067078606fc033805107ca019c0288005163e285c5eb8cdf006e0c8c1e183a30ec224841e681e900de32bc2a48ca280df046c0d14067a2be4dbc67140619ce232aa028c06700c2014403d8b7f00de0eb4020c04119c101be03880370ef2426c039823710424ddc3cb82af00dd01ce54f8071006e1de484d8821058e1e5c037d3a317a90146033805119c601442c0406780ce0144034c523070d019e030806d046e148c7168a4480c300140288b1f00f64dbc58d40518aaa00142a6805100c22c4492a80658b0a00da030c19f00c201942a68cc716fe021c50a40658aa6067c65540618aa6018431c8527151d01860289255006e1534011844d01322b2c3db8331167501462a9854d000a02745098b7d0012021c662404d86d601ec0368237009a00147168ae2809b010c036804d0c1a4924121866725b10136021805b06d601b42a88237000a01ec3bc8bca8087001402188211f39010e021836b00f62cbc513804d0bc61a143c1879714962f941b7804f81da462a026c36b00f6010c0288a27009a013c306806d00c200641b5939b055e0b4416a8a4b17ca1c5c7cc88a30f2e36dc6774061808601440ae405d800a2cba028c04d0c1a010c027805b0a9245743c38600809f18341b5807b19ee49241218667061a18c4157909517c10136123836b0086001403d8b2f13462cac6f781b10139010e34283d7009a010c35683f32316207c41584d9039a1e343d583ff05e6013a021c04d0c1a0144186805d008609741b5807b0c9e1b9c032858500c2288c6688e710a9232ea032cceb00c316f4920915c80bb0dac03d804d000a014418689a3165608fc3738e030105014602891e2809f013c3204051a3121e9a027c7a10fe6034407c806906e5013602691e30f4e208c020909a809b00141eb836b00f61a14011861307e6462c31f863d039a01b411b877915fe227c026404387ae3d14382908a8083184c0114025a802167a00cc01902ce009435d864f00320a64150804300823512021c16d0031010600c804102960a34150802300a2064c02186c10d861aec6b48d311ac2041c00082f300ce075c26c804f01ea085409c80b501ae1cb4877405188260062020c01905320a3415086c10d8605c40e180250d860ba402180411a2d010e0128d588083009402082f32796355a020c6770cea06740398148803319e433b845b00a201840b9805d004a01e403780191a7605a46968d4303ae0bcc26c8043008234e2021c023092e0a5c6a04019804a1aec32780430046122c24b8075039a13c42cd8065003235dc17984d902de01040a08d291a92064c0cd8ea51a350066021809509b2134400c8d78812b073409d809505e60a2c6ab4095839a04aa03ac1cd004a35746af84d9025600949e5828b1a9901be02e806102e619d433c855702d214a40b7807500ca009469d8d2d1a42075c9668d43208e01ba03ac06102de017403c8043004a073404a8d2300ea34aa04ac1cd0cea19e42ab852900c205a402e8065004a46f438490790e5e4b34697806f1a6d01e603c84d91ae101e60b98d3d1ae207340128d5b0d760bcc3278041052e351a030c06100ba014433b8679004601e4277845b1ac2122c24b8d631ace14f4310848280f3008c33b86750cf2155c29e8d630916028a030c05d00c2010c0128d311ab2075c6b4807585e6136409540618cee19e4051405da7fa014403a8d010cea19e42ab80611a1a14c402e8d0880c319e433a855709de01842414075a7fa14a46808d0903ae019c0128d0702de33fc96690471a2601be26c813880bb343426a806b004a341c33b86790b4e008c22d8d03024a342c0e68d11084a344c09c905b08e60a2c04f4051804a1aec329404d8c760292012c04d004a0a141418d08804b014403786bb00ba0a7c0a68051004a) (ReplayFast.packedGroup 6 0x161467c840502f2045c4df8307171d02d6512811b197a004c2a4857b19a502ce02d8cf8815b2d1c15b80dc81332f8c0028ced0afe2cb46e080130ae2142c2b28179013241d40d581488157161466940a399a6027e2c28cec80ef0f1403b409b8236505204cc0ab1a6502560028b2c810f2fec31b863b182e148c5304019803206da042c0191f55020e00c834680ef00648c94075803223fa039c019055501be00c925880d7006440640698032228a032c0191411018e00c882480ab0064363404f8f921012023c0370c4e00440cc936f006f00140238007004600dc0278051803201ec05c8044809f09a430a86850d5a207c3c68fa11056016c89a80510b55011e02380068083006405c4037803200dc003804500f602e41164007806e001c020804f0a92305a027c03700822d34342802300aa308400286af103e209c3de804d000e04bc2bd801309862e8421f89d5185a013c61486131f2a3002027c5bd0d36026a020c0070aa2013c59f8023000e0104027806300ca183430983751719019600380050082013c560806314920ccc3588dd910561eac165883f07fd018e2a48b210d5e234c41587ab170a04c44dc404f806e01343428193009e018c1e786af27ca0ec4410881f10561e5c3c687ab27164cac1ff80fd05de393c3b79037017a0382031c04f006e0134020800711a6295a027c0550d0a00dc0268041000e008c15f8549025e1abc41088270f2e1ef41fb830105c6030421f880f009e2f440168be10c263e545dd404f879e38247f4938a808300140278063165e1a140208e2d1b5a208440f882b00961e5c3c687ab036a2f92031c04f000a001c02a80630082207c4158fa10f1a0142031c09d0b0a152458940558aa2001a027c005009e2e445248ac103da2cfa027c037000a013c02689b915822e4459f83af0f45013e00c80070a92013c5c88b770b0a02e45c2404f8046013c309800500aa0104131881f10562b547d0811e80ab2f9409b836e809f001c2a48883079615dc00286ad104220ac3d5804f231607a41ff830d00aa018c597827f17c9018e2c6819500250156589827f17a1013e01b8a4a800f00dc0118005000e0134593400780b6064c027816511d62d345718c2d066201046d68821103e045408e87830f2e1f643c68a4b17423d147d291f705fa08740eb80550b4a1634221800680ab14bc078404f8326016c027889f15822cbc1eb8f9d23a23e94410882b039a13643cb87ab23c60bcc0a085850afe2c4c009857112a6230c56a40519b5a38b402583310d0a0de43d58e0107d60f5c8fb811f23c63f5c26c82f3039a17b412f80b301fe3b9a027c04f0326016c52580411042207c41587830f2e1e343d58b151c4a012c1a78051172228c459f405188020ffc02d868501ca3d141bc81c905de06d45e38be500d20fac26c8140809f016c15f83cb14960104410881f10561e0c3cb8fa10f1a1eac58a83ff046e0c3417082af220a2cfc4678be5023e01947a240418f46502201bd37f00da08dc0ef8041038200da020c03700824dfc036823700e2077c027806d046e077c3d188210f0601446e68ec9170a2dbc1ce857f0025014603682371c5a26e2027ce2d1721010600c924b00321bac1e1803703be01c401185cd0d8e09bc0018013046e010433f804f13fe3e5c4f8404f80321bac1e186c7000608dc2e6803703be37347168b6e8083289c65f8055193100de1d581df0ad20eac0ef802307860eb45959011104220a43ec87fb006e027457f92a503d2408a01bc01907861ba44e8801303be173457f904f1615005695280228027004c00a9255006e010431c85550a9a427454e4041802a004c92a80370c6e01042c2854d18f1010602793ad00261ecc02740158026067c00a80130082336c2a68e0a808315540094015806e4954009c04f002600dc02d801111a6106a009c051009e1b2400a843b00d6426c0208051002a018c009804f0d9210ec5bf8bd50672306c1eb939b055e36941dc406986620f5c2c28ddd23ee0fac08a84d901dd01961308146802b006400980510b8a013c02280b90835004e02880eb10561eac413880110421e5c09e836b0cfe018c027819300ca01bc531887f14a6165c8528013039a0bcc26c8069016a18d439e80150442060496e406f80a203ac02786c9087618e4035c8210f06018c60d800517aa2c6c033d091066601e2032c0650a4626cc5ea40658a460144075882b0f56209c40088210f2e1e0c09e836b0cfe013c0c980670b2e429400981cd061a0bcc26c8069055e211411b909100c9019e031806680cb0014032406987aa49fc1de865d067e0cf40c08743206e1fcc05680cf0c8201ac2f840658a46452c58d4063a6fe013a028cc8900d2043a027c05100c6013c03980510b01018e2aa804e80c3113401140518106016c031807500a203ac01b8077075e019403080eb00de208203bc065142a18dc4f74051827a01d4041805113ae0d7c0b24063809e014c0314075809e001403b807481071544027407990561eac4108797214a420493f407580a62c6a039c05319c501be0968bc280cb014c027c04f000a019492a8037013a16142a68b1080cb0194027819f00de285466d8ed316fe495401b8dd70236015c2a48caa80df013c769806f0f061e943c0878d1f42013c92a803700ca18e4039833107ae)) (q (ReplayFast.packedGroup 6 0x9603d80030052152400d800d004a0e740098005004e2f042c68bb4804f004c0018549006a2c142c68af8804b01b411b813d180e2e649318add078e050a00dc00d000600a4002807115ba234c01a8b98801b006c0068003004a00a200dc00d0036000c0148045005a234c36d80271385003600d800d1781006e00680e90006152428a801b066600d40c98033126a320c0488683031e3274805881f0b5e150402586ff0472140407d80d50e52048201ac07b00da17e407540338052234c001401b801a006c002800300522c14012c1eb11a601ea00dc00d000600a402280eb10561eac0028b05013a04c4469899a801b03a40018549001a006c2a88005013a161457c401ba1360ccc03c9262801b000c2a8802d068a000e0148051000a0034001805b0c6e006c0198b04803703ac4108035000608dc09e87ff003618dc012879700662b3415d808b0ba900ce09e80eb104208dc0308dba804b00a456e812d0082274a00dc0eb1042000c11b80350f0618dc00d8add21222e6200dc003046e03ac410863700b61e0c00d8b0521222f0200dc003001a006c00182370c6e03ac41587ab10421e0c0798025159a26ec4cd402581d620843c1813d2122056a00dc13d01d620843ff82370c6e20a43fd87d90f0600a41e580f3006600e484883511b761824462832f066e0cd422884470226006c3ea80250afe07a400985710246070c50e82d7189100e6075882b0f562b342bf90a5258e065c009400d800608dc31b80eb10421e0c57b90911765000e07588210fb2016c35480230072004c86d8003001a18dc2bf8c76800700d407588210fb2008c01c801321b6059402d8005005201b41e587970f0604f4001863715ee31dc02f8bb280731aa4014806d079601d488b832105d20b840508557056e1bba01ac02301d620843ec87830ffe04f40028035046e00fc2ea8885007100fe0449091019500e66dd8eee806711340bf4029800a18e4255802903be03ac41087830066269201ad37f00d900ce848937f035900be2b18012805300d431c83c9045a00bc07580290066134a01ac733005d00ce3c185c50666424403c815c805f171401b40298b8a20840758036803f0bcc05240018a96257401b8001074a09cc944830502e20f9a000c001003e2b7c017895d24d200dc0028549027a01b40d0935d02ae0e941b5873500520a047808ecd1c2e3cac166845b007e42c2017c95d003e000456f9269056a00da00fc03701be007c000802f049a01b2017c037074615243528001005e00d42878349004611840b8806d23520a0489d8622805f00dc01780390a1a07fc105840901b611d48d4402f821a007e0028001006600bc00f825b00d900ee6c08b2e8067152401b81570d4a04f4000806d08c60e9401980170c3601fc011803b0a6e1ed4140808e807700dc00091a908fe44ec76a8210800300dc00088f9040a027401685490012026c07588210fb21e5c3c1813d0406016c01d863700c616949d68bff00be324a031c7830ba603ca01dc205000207a42a4820300b60262000c1e90a92080c04d809f01d620ac3d588290ff620843ec805b0a52167c265803b000225f4616840308020bc40ec80d10fea16642d284bd1931000604d81e9040a152407588290ff61aa42cf84cb06d615fc2c480130a164ac42b88953245a05cc0b59283034e178c26f82df05d609dc0578000807703ac41487fb03d2152410286a90b3e04f426588270f7a028c2bf85890026494428592b10ae224b44a9922d02d64a0c21981a700c6008c23384df05be00e4226849d05d600ec09540a38406152402d88f901d620840f4863910521fec2cf84cb10561eac3ec878306d614a40518a3b111629ac201840105e20764067879f0fe20f7c2cc91572121028e10082030a92081402d81570d5207e4051850b256215c40b992830aca48b426f81a7003a09dc21e838e814703ac41087d90026436c011409f827a059404f805b020a200c31b8bb2813f059402d8cbf149a35fa04dc203040a152402d81e90d8a002c0d4809f0c72026c55380a714c9027e02d80990137254c009857f02b9026661080a719dd02560cf8cea80ef1124011406f80de01dc6158b41029101be676809b19f202ac0118be3012a01bc04d899319f101be0378a250a9232f40e8822a80ef025404d8077184a2f8c04d807700260fec67c854b0132289409a8e468133026c2a5809919f1026e02d809b11a6052204dc09f013630ac0028b2d17c60ccc05183cd079e1e4c34f8b8e8147026c09a8005165a30ac20080b5219d027e2a886c90165026e0a48323078625ec5c48243034a24849b1821b01c64c2a03bc3fb19f22f8c088807719a6027c344806f144a001459680a325e605e404d40a380de28945968313066613d42828661197a4c543c090730575026e04d8551197901de67c83fb17c6044404a83fb00de02d4a0a8f1702f24c7c09a406f8292028c03b8c2b079601bc36d8cf900820262051c0a319f21b6c03783cb0291028e66980a317c60014596833300ee30ac1ea81930ab2164c05c87830f2e0d4c1a8927f077603dc025821703021cfc3ad8241057e052205cc5930b2201dc61583d50b361a240c989750f4a20dc20083ff0d9a0bcc0a040778ae201da05aca25023632f405a855119d902d651280b5023632f477b81ef17c6) (ReplayFast.packedGroup 6 0x1a94012834104ae01cc094806d02b101262de939b106a0abc9328006806700140194029804a00b40178013008600c40144033879e01440088019000e148c000808d0c6e00d4016804100d60214012802f0026010c0bc803120ea0c5c11b80ac8033009c00c8017802e007631b8523000100660088019003e007431b806f0002001c3138049224a45f4028800f087e08dc02d92cb037a0abc16b81131be2370a00cc019009618dc00080530afe002200cc57f000a001c00c86370002012402980590065006601d803907aa1b9c00c8251006901be31b800104b24daa032c24f0001018e025811b0069016e00880590aea00b401c857f003d016631b81870001013e0028006809b018448940238936008a022c46b0045004e2b28012808712b400940318306004a016c571002500ae2b68012804b142c0094015812a017a006c05b197d001e00680310022005402186370002014c2db8627013a016400381ef0b6e013c01580630b0a0544026802d0049001e02280110876001a031c06300250036013800d0c724dbc00040638afe0274029804580de000201ec191007d004639992550022015c0138321171200f484384a302a500f62aa80530002011401381eb1bde017c2d786db003200148578063007a004c021803f007600d402384ff002e0cc4348817d079e4852022d0af00c600f4009855500a600040028043007e1ccc02284ff008e08ec92485550d36017c9e381ba80c71554032405d89ca008a02ac03b00c6128401a402796820c8c3748653004e0ecc3748b07078617f49bf805d00aa4bc409f85790aae257462c40278dd20f0c02e8f13160e17f40b183231b2a4dcc87e802680bb0e7403a85490b9a0f9402e4075a7020f0c37485351b4e01542d181a5183d01c631b801e80df18dc021406d830a004a035c01f0072019e2c2803e80cb014c31b8001800201ba031c0010289017e00083c080bb0004099405780020522028c00101a5013e00088a8809b000458b404b800231d2023c00116cd01160008a8880870004581403f8002320201dc001180900e60008c90806f00044984035800227d2019c001143d00c60008ae48057000456c402580022b1200fc001193d00760008cc2802f00045df401580022cca007c001145500360008a38800f00044d340038c22008a000c00d00da003c0008037000203ac0018733002d00063139125000621ec00080470bae08dc07588210f06007c1a8832f0c4e04f41d28503068647ac00680031da23a6400a892b066e0d5c011845706d6092422c80070a2a2774484814f019a3c040128f4104221f8c56f801d01022ada012c19b0822205a00fc0010bae00340018ed1008e189c22b8011027a092422c8005013a48445008083074a3a6404b858503190056000862708ae092490881268007011c3998001001a01b4127824d048a000c185845f02c1000e007800100060034036824f0029003602387330002011c0758187002e0dec00681190192030200bc003000e005c019815d006216ca00bc003035d001e9bf801f00264dbc00280470652001c000806d002e25c402780c6803f4dbc2ac800f00e2000400180158a92015a007c5510001001e023937f035a2d0429180eb10421e0c000854900e2001400180f3000e4244589858500b9001e29180010a9201c40018bd10b0a2f92000c02b0a4600040038037003e008c0128237002a03ac40f813d0056016c0019117006a1124007867f193100d601586a9130600d42ab400f800611240078bba806b062c009400f801e047408a802b057e000c22184490a2e24a499882190161009607588210fb21e0c007800306a2424432f851908922eea00fc007008200aa003c001000e00dc0078e71027a000c02d8005005600ec01289c8800f00040078003000e007c075803513b600c44e44035827a0d7c007401f809a003c0018b24800f003c02d800314b10006015852300b6000c65f8941000e00046078a4d027a19fc01582bf0882462c38084d9039a007a000c02b07862d045148001204500ae02380eb10421e0c01a802b001e1aa42db9211036600e411b824906a20cbc035855680734dac015403580a600ae1b080370056003c02d803f00724dfc01a403f800617ea01cc0eb006200ca01ac0030b6500ce00189ac806320843c180668057003c00280030b82005408d8358802b3774007c033000606bc01887a3000600cc002800f15c620a43fd80370dd200140018633005607a457f80150139003e15f8005000600cc007805b07f6010c5608aff004603ac41087d9027a003c002800300661a8c01880352012152c589403580060014571889f0cfe027441785890b0e48f46fc83d9014900ce291800f00da0924313801a8063016c00192fd00b9003e00785750dce0214001800f00a6001451b8053000a000c29c400fa6fe001402d8003001e10ec56a400f800a016c0c980030062003c02e4031800a016c001803108762b8a018c67f000a016c04e800307aa1614357857f1f4a208441585890b0e004c3cb87ab0ae24294179843b113e2c4c0528953058a00c2016d2c300c900a618b80ac804f19b49414025a13620843cb8003000a268c93182370151006e43580931fa24b2a006c66d278205da001c637003600340018029004a0f2c2a4810b180e2fec1bf858517fd))) (q (q (ReplayFast.packedGroup 4 0x6600c8c22809f0064043404b80320592024c01907e1011e00c8c2080830064573403f80322d2a01ec01916a100ee00c8c2c807300646174037876a000201accd7000100ce8bd8000805701dc02e93371fe24a8a014c0010dc2067c67780290c1a000c6788695202d00a600c80011da618ac1ad83f100f90036082800c804f153400040258abe0002010c3310d1e01842d78902803f3b4c000401d8042002200dc5550001006605b8000802f154c000400f8c560002005c1010001001e0cf8001800e148c00040078002189c2dd801a8003004400080710002001c2a48637007e16142a88038800f001c97e8056800f005c007819300320afc008801d004a4dac00086370096007c1ea8005000e018c096800b0b6a1e9411c906d2149009600e800f0032004411b824f000218dc025801f009e002e1ea8193004e0ccc1a8805524ca1e0401582af00d24e6c2fa800b007a017a00ec0270039003e01391f3001e007600e803a801f0064008800f26d6000431b801f006a00b40208085007200a4033400f8066004411b8025006a003c31b806f0002001c2db92ce804b00640088041004a00dc0354025804a00de31b8064804b009411b82bf002200dc00f804707aa012402f868700a2001c19990750f0a49942d88833038e0bb431e80a480a3) (ReplayFast.packedGroup 3 0x15fc2c28c7d03ce00ac54c8a0b005a014a004c0270036005c00680090022161465240118c7216140128a8c801b0044006800100a23212006c017001a2e4431b8b68801b003401e80390036376c08d83310076011429480010cd201344c08a27005200b402a8033002600bc0d48031008601241958108807b0014a078b2e8077004401a8005172633dc5988017004e33040c484f700c214643f0878b1d96009455840398072013c0288000807300d4002803d002200e4020803b066216bc00b804b00c20f4a01ec0110079015e5c28ddb199901563c3802e805315ec2c6802880033fe400040538f660002028c6970001)) (q (ReplayFast.packedGroup 2 0x4c5238b870dfa002c00184e10045004e7d093c7023d004631b8c7a801f00240008061001a003c0138017006a16140c48003041d00060068027003600045bb8585170900060068027003600141b2800d07ae00043348009004e006c00b86c9006a0044666801500ae1964022801d005a01540248f6a8023) (q (ReplayFast.packedGroup 1 0xe0028585013900060068027003600140008003013a161431b8af8800700240008061001a009c00d8035001e004427b8fd50fba1f5c3f086390f7a) (ReplayFast.packedGroup 0 0xdc00f8007001200d400680270036000402780030b0a00640238021007d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29950 : (runProg 6 (evenMask 217) (s29950,get4 s29950 0) p29950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h47 h54 h64 h76 h84 h93 h100 h102 h108 h117 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u111 := (R u47 Z2401 47)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z795 76),Z5016,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5602 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u119 119),Z6831,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4227,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1000 84),(R Z5260 u102 102),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1815 u100 100),(R Z5723 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z3020 57),(R Z6961 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4479 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),(R Z5368 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2097 57),Z5962,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3333,(R Z7255 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z621,Z4692,Z621,Z621⟩,⟨Z1374,Z5486,Z1374,Z1374⟩,⟨(R u47 Z2405 47),Z6714,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3563,(R Z7754 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z828 1),Z5041,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1658,Z5632,Z1658,Z1658⟩,⟨(R u120 (R u84 Z2699 84) 120),Z6851,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨Z287,Z4291,Z287,Z287⟩,⟨(R u84 Z1016 84),Z5290,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1844 u44 44),Z5753,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u121 Z3058 121),(R Z7026 u119 119),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4518 u102 102),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5396,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u108 Z2164 108),Z6110,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3385,(R Z7343 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4945,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1425 84),(R Z5515 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2491 108),Z6743,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3931 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),(R Z5210 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1713,(R Z5664 u100 100),Z1713,Z1713⟩,⟨(R (R Z2848 u53 53) u56 56),Z6887,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4371 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,Z5321,Z1077,Z1077⟩,⟨(R u54 Z1940 54),Z5782,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u126 Z3205 126),Z7120,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z493,Z4565,Z493,Z493⟩,⟨(R u121 Z1265 121),(R Z5429 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2230,Z6342,Z2230,Z2230⟩,⟨Z3446,(R Z7451 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z703,(R (R Z4967 u93 93) u100 100),Z703,Z703⟩,⟨(R u126 Z1539 126),(R (R Z5541 u93 93) u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6772,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3661⟩⟩,⟨⟨⟨Z87,Z4089,Z87,Z87⟩,⟨Z935,Z5238,Z935,Z935⟩,⟨(R Z1762 u100 100),(R Z5691 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6911,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4431,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1124 u118 118),Z5344,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2030,Z5823,Z2030,Z2030⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7189,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4647,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1336,(R Z5457 u102 102),Z1336,Z1336⟩,⟨Z2339,(R Z6538 u28 28),Z2339,Z2339⟩,⟨Z3501,Z7613,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),Z4990,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1584,(R Z5572 u93 93),Z1584,Z1584⟩,⟨(R Z2612 u118 118),Z6801,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3821,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z800,Z5022,Z800,Z800⟩,⟨Z1637,Z5608,Z1637,Z1637⟩,⟨(R Z2664 u119 119),Z6837,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4247,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5266 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1821,(R Z5730 u102 102),Z1821,Z1821⟩,⟨(R u57 Z3030 57),Z6976,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4489 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),Z5375,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R Z5990 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3351,Z7273,Z3351,Z3351⟩⟩,⟨⟨(R Z646 u93 93),(R Z4925 u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1379,Z5492,Z1379,Z1379⟩,⟨(R u47 Z2411 47),(R Z6721 u28 28),(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3569,Z7771,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z5050,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),Z5638,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u84 Z2707 84),Z6858,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R Z296 u102 102),Z4308,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u84 Z1020 84),Z5298,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1897 u53 53),Z5761,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3071,Z7059,Z3071,Z3071⟩⟩,⟨⟨Z472,(R Z4529 u102 102),Z472,Z472⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5402,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2189,Z6142,Z2189,Z2189⟩,⟨Z3412,(R Z7357 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z681,Z4951,Z681,Z681⟩,⟨(R u76 Z1430 76),(R (R Z5524 u93 93) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2500,Z6750,Z2500,Z2500⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3955,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z894 84),Z5216,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1723,(R Z5670 u100 100),Z1723,Z1723⟩,⟨(R u120 Z2923 120),(R Z6891 u28 28),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4383 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1088,(R Z5327 u93 93),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z5794,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3211,(R Z7130 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z518 u12 12),Z4583,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1277 121),Z5435,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6374,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3454,(R Z7491 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z710 7),(R Z4973 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1545 126),(R Z5549 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u54 Z2566 54),(R Z6783 u28 28),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4099,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z5242,Z943,Z943⟩,⟨Z1770,(R Z5697 u100 100),Z1770,Z1770⟩,⟨(R u121 Z2956 121),Z6920,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4443,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1128 u118 118),(R (R Z5352 u100 100) u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5837,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7194,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4655,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1340,(R Z5463 u102 102),Z1340,Z1340⟩,⟨(R Z2346 u125 125),(R (R Z6566 u28 28) u119 119),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3517,(R Z7733 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z758,(R Z4995 u100 100),Z758,Z758⟩,⟨Z1589,(R (R Z5587 u100 100) u102 102),Z1589,Z1589⟩,⟨Z2620,Z6809,Z2620,Z2620⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z808,Z5028,Z808,Z808⟩,⟨Z1646,Z5615,Z1646,Z1646⟩,⟨Z2669,(R Z6841 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4263,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1008 84),Z5270,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1828,(R Z5736 u102 102),Z1828,Z1828⟩,⟨(R u57 Z3034 57),(R Z6993 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z436,(R Z4493 u100 100),Z436,Z436⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),Z5382,(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,⟨(R u121 Z2126 121),Z6022,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,(R Z7297 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z651 u93 93),Z4932,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1389,Z5498,Z1389,Z1389⟩,⟨(R u47 Z2418 47),Z6731,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3575,(R Z7802 u119 119),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z5199,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),Z5652,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),Z6867,(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4322 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1025,Z5306,Z1025,Z1025⟩,⟨(R Z1919 u102 102),Z5767,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7073,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4545 u102 102),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1239 57),Z5411,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2207 47),(R Z6194 u28 28),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3424,Z7404,Z3424,Z3424⟩⟩,⟨⟨Z692,(R Z4955 u102 102),Z692,Z692⟩,⟨(R u84 Z1435 84),(R (R Z5531 u93 93) u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2521 57),Z6756,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4067 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z904 84),(R (R Z5224 u93 93) u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1732,(R Z5678 u100 100),Z1732,Z1732⟩,⟨(R u120 (R (R Z2927 u118 118) u119 119) 120),Z6895,(R u120 (R (R Z2927 u118 118) u119 119) 120),(R u120 (R (R Z2927 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4399 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,(R Z5332 u93 93),Z1103,Z1103⟩,⟨(R u47 (R u7 Z1992 7) 47),Z5802,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R (R Z3259 u119 119) u125 125),Z7145,(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z523 76),Z4595,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5442,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6418,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3471,(R Z7588 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),(R Z4979 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1555,(R Z5553 u93 93),Z1555,Z1555⟩,⟨Z2576,Z6787,Z2576,Z2576⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4195,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),(R Z5249 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1790,(R Z5711 u102 102),Z1790,Z1790⟩,⟨(R u121 Z2963 121),Z6925,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z386,Z4461,Z386,Z386⟩,⟨(R u7 Z1137 7),(R Z5356 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2076 120),Z5846,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3319,Z7210,Z3319,Z3319⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4674,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1361,Z5471,Z1361,Z1361⟩,⟨(R u126 Z2384 126),(R Z6626 u119 119),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3524,(R Z7741 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R Z5006 u102 102),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R Z1601 u93 93),(R Z5591 u100 100),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2637,Z6813,Z2637,Z2637⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3840,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z821 1),Z5035,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1654,Z5625,Z1654,Z1654⟩,⟨(R u120 Z2693 120),(R (R Z6847 u28 28) u119 119),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R Z268 u8 8),Z4275,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 Z1012 84),Z5279,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1837,(R Z5742 u102 102),Z1837,Z1837⟩,⟨(R u121 Z3048 121),(R Z6999 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z458,(R Z4509 u100 100),Z458,Z458⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5390,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6070,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3375,(R Z7310 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z657,(R Z4940 u100 100),Z657,Z657⟩,⟨Z1421,(R (R Z5510 u93 93) u102 102),Z1421,Z1421⟩,⟨(R u47 Z2427 47),Z6737,(R u47 Z2427 47),(R u47 Z2427 47)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z873,Z5206,Z873,Z873⟩,⟨(R u65 Z1703 65),(R (R Z5657 u100 100) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6883 u119 119),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4347,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u117 Z1056 117),(R Z5316 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,Z5773,Z1931,Z1931⟩,⟨Z3119,Z7099,Z3119,Z3119⟩⟩,⟨⟨Z484,Z4555,Z484,Z484⟩,⟨(R u57 Z1248 57),(R Z5421 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2219 108),Z6294,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3430,Z7437,Z3430,Z3430⟩⟩,⟨⟨Z699,Z4960,Z699,Z699⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5535 u93 93) u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R Z6763 u119 119),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4079 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,(R Z5234 u93 93),Z908,Z908⟩,⟨Z1758,(R Z5685 u100 100),Z1758,Z1758⟩,⟨(R u57 Z2941 57),Z6902,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4422 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1110,(R Z5338 u93 93),Z1110,Z1110⟩,⟨(R u47 (R u7 Z1997 7) 47),Z5816,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R u126 Z3291 126),Z7156,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z535,Z4623,Z535,Z535⟩,⟨Z1319,(R Z5453 u100 100),Z1319,Z1319⟩,⟨Z2295,(R Z6494 u28 28),Z2295,Z2295⟩,⟨Z3489,(R Z7592 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),Z4984,(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1562,(R Z5566 u93 93),Z1562,Z1562⟩,⟨Z2602,Z6795,Z2602,Z2602⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4211 u102 102),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z969,(R Z5256 u100 100),Z969,Z969⟩,⟨Z1805,(R Z5717 u102 102),Z1805,Z1805⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6936 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4470 u100 100) u102 102),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1145 7),(R Z5364 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z5862,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3323,Z7243,Z3323,Z3323⟩⟩,⟨⟨Z599,Z4687,Z599,Z599⟩,⟨(R Z1365 u28 28),Z5476,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2396 u102 102),(R Z6670 u119 119),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3546,(R (R Z7747 u28 28) u119 119),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z785 76),Z5012,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1605 u93 93),(R Z5598 u102 102),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2648,Z6822,Z2648,Z2648⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z796 76),Z5019,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5603 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u119 119),Z6832,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨Z194,Z4232,Z194,Z194⟩,⟨(R u84 Z1001 84),(R Z5261 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1816 u100 100),(R Z5724 u102 102),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u57 Z3021 57),Z6965,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4482 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),(R Z5371 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2112 121),Z5970,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3337,Z7258,Z3337,Z3337⟩⟩,⟨⟨Z629,Z4702,Z629,Z629⟩,⟨Z1375,Z5487,Z1375,Z1375⟩,⟨(R u47 Z2406 47),Z6715,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3564,(R (R Z7758 u28 28) u119 119),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z5042,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,Z5633,Z1659,Z1659⟩,⟨(R u84 Z2701 84),Z6854,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z290,Z4295,Z290,Z290⟩,⟨(R u84 Z1017 84),Z5291,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1871,Z5754,Z1871,Z1871⟩,⟨(R u121 Z3059 121),(R Z7043 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4523 u102 102),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u120 Z1223 120),Z5397,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 Z2173 108),Z6126,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3386,(R Z7353 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4946,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u76 Z1426 76),(R Z5519 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2495,Z6746,Z2495,Z2495⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3935,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z890 u20 20),(R Z5211 u102 102),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1714,(R Z5665 u100 100),Z1714,Z1714⟩,⟨(R (R Z2849 u53 53) u56 56),Z6888,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4374 u93 93) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,Z5322,Z1079,Z1079⟩,⟨(R Z1946 u46 46),Z5788,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u126 Z3206 126),Z7121,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4566,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1270 121),(R Z5431 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2241 u111 111),(R Z6346 u119 119),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3447,Z7461,Z3447,Z3447⟩⟩,⟨⟨Z704,(R (R Z4968 u93 93) u102 102),Z704,Z704⟩,⟨(R u126 Z1541 126),(R Z5543 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6779,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3663⟩⟩,⟨⟨⟨Z88,Z4091,Z88,Z88⟩,⟨(R Z938 u20 20),Z5239,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1763 u102 102),(R Z5692 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2949 121),Z6912,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4432,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1125 u118 118),Z5346,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2035,Z5826,Z2035,Z2035⟩,⟨(R u126 Z3302 126),Z7191,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4650,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1337,(R Z5458 u102 102),Z1337,Z1337⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z6542 u28 28),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3503,(R Z7645 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4991 u100 100) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1585,(R Z5575 u93 93),Z1585,Z1585⟩,⟨Z2613,Z6804,Z2613,Z2613⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u76 Z801 76),Z5023,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1640,Z5609,Z1640,Z1640⟩,⟨(R Z2665 u119 119),(R Z6838 u119 119),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4249,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1005 84),(R Z5267 u102 102),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1822,(R Z5731 u102 102),Z1822,Z1822⟩,⟨(R u57 Z3031 57),(R Z6981 u119 119),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4490 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),Z5376,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),Z5998,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3352,Z7276,Z3352,Z3352⟩⟩,⟨⟨Z647,(R Z4926 u102 102),Z647,Z647⟩,⟨Z1384,Z5493,Z1384,Z1384⟩,⟨(R u47 Z2412 47),Z6723,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3570,Z7774,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z5056,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z5641,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u84 Z2710 84) 120),Z6861,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨(R Z297 u102 102),Z4311,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u84 Z1021 84),Z5301,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u117 Z1909 117),Z5762,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7060,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z476,(R Z4530 u102 102),Z476,Z476⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5403,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u47 Z2200 47),(R Z6166 u119 119),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3413,(R Z7360 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z684,(R Z4952 u93 93),Z684,Z684⟩,⟨(R u84 Z1431 84),(R (R Z5525 u93 93) u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2504 u111 111),Z6751,(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4055,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z901 84),Z5221,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1724,(R Z5671 u100 100),Z1724,Z1724⟩,⟨(R u120 Z2924 120),Z6892,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4387 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u54 Z1089 54),(R (R Z5328 u93 93) u100 100),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u47 (R u7 Z1986 7) 47),Z5795,(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R u47 Z3231 47),(R Z7132 u28 28),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨Z519,Z4587,Z519,Z519⟩,⟨(R Z1282 u93 93),Z5436,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6394,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3456,(R Z7512 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z713 7),(R Z4974 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1546 126),(R Z5550 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u54 Z2567 54),Z6784,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4103,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),Z5246,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1773,(R Z5701 u100 100),Z1773,Z1773⟩,⟨(R u121 Z2957 121),(R Z6922 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4445,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1129,(R Z5353 u100 100),Z1129,Z1129⟩,⟨(R (R Z2054 u8 8) u56 56),Z5838,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u126 Z3306 126),Z7195,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4666,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1341,Z5465,Z1341,Z1341⟩,⟨(R (R Z2347 u111 111) u125 125),Z6602,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3519,(R Z7734 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z761,(R Z4996 u100 100),Z761,Z761⟩,⟨Z1597,(R Z5588 u100 100),Z1597,Z1597⟩,⟨Z2623,Z6810,Z2623,Z2623⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,Z5029,Z811,Z811⟩,⟨Z1650,Z5616,Z1650,Z1650⟩,⟨Z2674,(R Z6842 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4266 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1009 84),Z5271,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1830,(R Z5737 u102 102),Z1830,Z1830⟩,⟨(R u121 Z3045 121),(R Z6994 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z440,(R Z4494 u100 100),Z440,Z440⟩,⟨(R (R Z1206 u8 8) u56 56),Z5384,(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨(R u121 Z2128 121),(R Z6026 u119 119),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,Z7298,Z3359,Z3359⟩⟩,⟨⟨Z652,Z4937,Z652,Z652⟩,⟨Z1390,Z5502,Z1390,Z1390⟩,⟨(R u47 Z2420 47),Z6732,(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z5200,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),(R (R Z5653 u100 100) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R Z6868 u119 119),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4327 u102 102),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1046 u53 53),(R Z5313 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1925,Z5768,Z1925,Z1925⟩,⟨(R u108 Z3105 108),Z7074,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4547 u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1242 57),Z5417,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2208 47),Z6202,(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨Z3425,(R Z7413 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z693,Z4956,Z693,Z693⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5532 u93 93) u102 102),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u57 Z2522 57),Z6757,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4071,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z905 84),(R Z5227 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1734,(R Z5679 u100 100),Z1734,Z1734⟩,⟨(R u120 (R (R Z2928 u118 118) u119 119) 120),Z6896,(R u120 (R (R Z2928 u118 118) u119 119) 120),(R u120 (R (R Z2928 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4403 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,(R Z5333 u93 93),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5805,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3260 u111 111) u125 125),Z7147,(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u76 Z525 76),Z4603,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5443 u100 100) u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6422,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3472,(R Z7589 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R Z4980 u102 102),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1556,(R Z5554 u93 93),Z1556,Z1556⟩,⟨(R u54 Z2579 54),Z6788,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3694⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4199 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),(R Z5250 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1791,(R Z5712 u102 102),Z1791,Z1791⟩,⟨(R (R u121 Z2964 121) u125 125),Z6926,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z387,Z4463,Z387,Z387⟩,⟨(R u7 Z1139 7),(R Z5357 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5852,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3320,(R Z7217 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4675,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R Z1362 u28 28),Z5472,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2386 126),Z6634,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3525,(R Z7742 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z5007 u102 102),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R Z1602 u93 93),(R Z5592 u100 100),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2642,Z6816,Z2642,Z2642⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3841,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z5036,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1655,Z5626,Z1655,Z1655⟩,⟨Z2694,Z6848,Z2694,Z2694⟩⟩,⟨⟨(R Z269 u8 8),Z4279,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u84 Z1013 84),Z5280,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1839 u44 44),(R Z5745 u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u121 Z3055 121),Z7002,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z459,(R Z4510 u100 100),Z459,Z459⟩,⟨(R u120 Z1217 120),Z5391,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6074,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3380,(R Z7322 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z663,(R Z4941 u102 102),Z663,Z663⟩,⟨(R u84 Z1422 84),(R Z5511 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2454,(R Z6738 u28 28),Z2454,Z2454⟩,Z3595⟩⟩,⟨⟨⟨Z35,Z3915,Z35,Z35⟩,⟨Z882,Z5207,Z882,Z882⟩,⟨(R u65 Z1704 65),(R (R Z5658 u100 100) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6884,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4351,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1062 117),Z5317,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u54 Z1934 54),Z5774,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u126 Z3200 126),Z7100,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z485,Z4559,Z485,Z485⟩,⟨(R u57 Z1250 57),(R Z5423 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2223 108),Z6306,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3441,(R Z7444 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z700,Z4964,Z700,Z700⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5536 u93 93) u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6764,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4082,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,(R Z5235 u100 100),Z915,Z915⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5686 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u57 Z2945 57),(R Z6907 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4423 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1114,(R Z5339 u93 93),Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z5817,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7165,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z538,Z4627,Z538,Z538⟩,⟨Z1320,(R Z5454 u102 102),Z1320,Z1320⟩,⟨(R u47 Z2310 47),Z6502,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3491,(R Z7595 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z733 71),Z4985,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1564,(R Z5567 u93 93),Z1564,Z1564⟩,⟨(R Z2607 u118 118),(R Z6796 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4212 u102 102),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z997 84),(R Z5257 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1808,(R Z5718 u102 102),Z1808,Z1808⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6937,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4474 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1146 7),(R Z5365 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2091 57),Z5868,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3325,(R Z7249 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z605,Z4688,Z605,Z605⟩,⟨(R Z1366 u28 28),Z5480,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u47 Z2402 47),Z6682,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3547,(R Z7749 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z787,Z5013,Z787,Z787⟩,⟨Z1606,(R Z5599 u102 102),Z1606,Z1606⟩,⟨Z2649,Z6824,Z2649,Z2649⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z797 76),Z5020,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1633,(R Z5606 u102 102),Z1633,Z1633⟩,⟨(R Z2662 u119 119),Z6833,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4235,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5262 u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1817,(R Z5725 u102 102),Z1817,Z1817⟩,⟨(R u57 Z3022 57),(R Z6972 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4483 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),(R Z5372 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),Z5978,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3339,Z7265,Z3339,Z3339⟩⟩,⟨⟨Z632,Z4703,Z632,Z632⟩,⟨Z1376,Z5488,Z1376,Z1376⟩,⟨(R u47 Z2407 47),Z6716,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3566,(R Z7761 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z5045,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z5636,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2703 120),(R Z6855 u119 119),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z294,Z4306,Z294,Z294⟩,⟨(R u84 Z1018 84),Z5292,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1893,Z5755,Z1893,Z1893⟩,⟨(R u121 Z3060 121),Z7045,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4525 u102 102),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u120 Z1224 120),Z5398,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2177 108),(R Z6130 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3388,(R Z7355 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z679,Z4947,Z679,Z679⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R (R Z5521 u93 93) u100 100) u102 102),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u108 Z2497 108),(R Z6747 u119 119),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3939,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),Z5214,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1715,(R Z5666 u100 100),Z1715,Z1715⟩,⟨(R Z2850 u56 56),Z6889,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4377 u93 93) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u54 Z1080 54),Z5325,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1977,Z5789,Z1977,Z1977⟩,⟨(R u126 Z3209 126),(R Z7128 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4567,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1271 121),(R Z5432 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2269 108),(R Z6362 u28 28),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3451,Z7469,Z3451,Z3451⟩⟩,⟨⟨Z705,(R Z4969 u93 93),Z705,Z705⟩,⟨(R u126 Z1542 126),(R Z5544 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2560,Z6780,Z2560,Z2560⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4095,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),Z5240,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5693 u100 100),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u121 Z2951 121),(R Z6916 u119 119),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4435,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1126 u118 118),Z5350,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2041,Z5827,Z2041,Z2041⟩,⟨(R u126 Z3303 126),(R Z7192 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4651,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1338,(R Z5459 u102 102),Z1338,Z1338⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z6550 u28 28),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3505,(R Z7689 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R Z4992 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1586,(R Z5576 u93 93),Z1586,Z1586⟩,⟨Z2616,Z6807,Z2616,Z2616⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3824,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u76 Z803 76),Z5024,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1642,Z5610,Z1642,Z1642⟩,⟨Z2666,(R Z6839 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4255,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1006 84),Z5268,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1824,(R Z5732 u102 102),Z1824,Z1824⟩,⟨(R u57 Z3032 57),(R Z6982 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4491 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,Z5380,Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z6002,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3353,Z7285,Z3353,Z3353⟩⟩,⟨⟨(R Z649 u93 93),Z4927,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1385,Z5494,Z1385,Z1385⟩,⟨(R u47 Z2413 47),Z6724,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3572,Z7777,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z5196 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z5642,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2764 117),(R Z6862 u119 119),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4315 u93 93),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u84 Z1022 84),Z5302,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u117 Z1911 117),Z5763,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7061,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4532 u102 102),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u120 Z1228 120),Z5406,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u47 Z2202 47),Z6174,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3415,Z7364,Z3415,Z3415⟩⟩,⟨⟨Z686,Z4953,Z686,Z686⟩,⟨(R u76 Z1432 76),(R (R Z5526 u93 93) u100 100),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2507,Z6753,Z2507,Z2507⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4059,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),(R Z5222 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1726,(R Z5674 u100 100),Z1726,Z1726⟩,⟨(R u120 (R (R Z2925 u118 118) u119 119) 120),Z6893,(R u120 (R (R Z2925 u118 118) u119 119) 120),(R u120 (R (R Z2925 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4391 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u54 Z1092 54),(R (R Z5329 u93 93) u102 102),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u7 Z1987 7),Z5796,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7135 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z520 76),Z4591,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1288,Z5437,Z1288,Z1288⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6406,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3469,(R Z7568 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z4977 u93 93),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1553,(R Z5551 u93 93),Z1553,Z1553⟩,⟨(R u54 Z2572 54),Z6785,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4115,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),(R (R Z5247 u100 100) u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1787,(R Z5707 u100 100),Z1787,Z1787⟩,⟨(R u121 Z2961 121),Z6923,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4447,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1132 7),(R Z5354 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5841,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3317,Z7197,Z3317,Z3317⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4667,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1355,Z5466,Z1355,Z1355⟩,⟨(R u126 Z2377 126),Z6610,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3521,(R Z7735 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z768,(R Z5001 u100 100),Z768,Z768⟩,⟨Z1598,(R Z5589 u100 100),Z1598,Z1598⟩,⟨Z2626,Z6811,Z2626,Z2626⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z5030,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1652,Z5617,Z1652,Z1652⟩,⟨Z2680,(R Z6843 u28 28),Z2680,Z2680⟩⟩,⟨⟨Z247,(R Z4269 u102 102),Z247,Z247⟩,⟨(R u84 Z1010 84),Z5275,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1831,(R Z5738 u102 102),Z1831,Z1831⟩,⟨(R u121 Z3046 121),(R Z6995 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z450,(R Z4495 u100 100),Z450,Z450⟩,⟨(R (R (R Z1207 u8 8) u20 20) u56 56),Z5385,(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R (R Z1207 u8 8) u20 20) u56 56)⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨Z3372,Z7299,Z3372,Z3372⟩⟩,⟨⟨Z653,(R Z4938 u93 93),Z653,Z653⟩,⟨Z1391,Z5508,Z1391,Z1391⟩,⟨(R u47 Z2423 47),Z6733,(R u47 Z2423 47),(R u47 Z2423 47)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,Z5201,Z859,Z859⟩,⟨(R u65 Z1700 65),(R (R Z5655 u100 100) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6873 u119 119),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z312 7),Z4342,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1049 u53 53),Z5314,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1928,Z5769,Z1928,Z1928⟩,⟨(R u108 Z3107 108),Z7075,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4549 u102 102),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1244 57),(R (R Z5419 u93 93) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2213 u44 44),Z6226,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3427,Z7416,Z3427,Z3427⟩⟩,⟨⟨Z695,Z4958,Z695,Z695⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5533 u93 93) u102 102),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u121 Z2535 121),Z6759,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4074 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z906 84),(R Z5228 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1735,(R Z5680 u100 100),Z1735,Z1735⟩,⟨(R u120 (R Z2930 u118 118) 120),Z6899,(R u120 (R Z2930 u118 118) 120),(R u120 (R Z2930 u118 118) 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4415 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1107,(R Z5334 u93 93),Z1107,Z1107⟩,⟨(R u47 (R u7 Z1995 7) 47),Z5806,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R (R (R Z3261 u111 111) u119 119) u125 125),Z7150,(R (R (R Z3261 u111 111) u119 119) u125 125),(R (R (R Z3261 u111 111) u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z526 76),Z4615,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5447 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6442,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3473,(R Z7590 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z722 7),Z4981,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1557,(R Z5560 u93 93),Z1557,Z1557⟩,⟨(R Z2584 u58 58),Z6791,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3696⟩⟩,⟨⟨⟨Z141,(R Z4206 u100 100),Z141,Z141⟩,⟨Z958,(R Z5251 u100 100),Z958,Z958⟩,⟨Z1802,(R Z5715 u102 102),Z1802,Z1802⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6930,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4467,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),(R Z5362 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z5855,Z2083,Z2083⟩,⟨Z3321,Z7220,Z3321,Z3321⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4685,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R Z1363 u28 28),Z5474,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2390 126),Z6646,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3531,(R Z7743 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z782 u8 8),(R Z5010 u102 102),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R Z1603 u93 93),(R Z5593 u100 100),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2643,(R Z6819 u28 28),Z2643,Z2643⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),Z5037,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1656,Z5630,Z1656,Z1656⟩,⟨(R u84 Z2696 84),Z6849,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R Z270 u8 8),Z4283,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u84 Z1014 84),Z5285,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1842 u44 44),(R Z5746 u102 102),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u121 Z3056 121),Z7003,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z460,(R Z4514 u102 102),Z460,Z460⟩,⟨(R u84 Z1219 84),Z5392,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6082,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3382,(R Z7333 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4942,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u76 Z1423 76),(R Z5513 u93 93),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u47 Z2463 47),Z6740,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3923,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z884,(R Z5208 u93 93),Z884,Z884⟩,⟨Z1706,(R (R Z5661 u100 100) u102 102),Z1706,Z1706⟩,⟨Z2842,Z6885,Z2842,Z2842⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4363,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R Z1070 u93 93),Z5319,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u54 Z1936 54),Z5777,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u126 Z3202 126),(R Z7106 u119 119),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z486,Z4561,Z486,Z486⟩,⟨(R u57 Z1253 57),(R Z5424 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2224 108),Z6318,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3443,(R Z7445 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z701,Z4965,Z701,Z701⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5537 u93 93) u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6769 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4083,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,(R Z5236 u102 102),Z917,Z917⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5687 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u57 Z2946 57),Z6908,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4427 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1116,(R Z5341 u102 102),Z1116,Z1116⟩,⟨(R u71 Z2010 71),Z5818,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3293 126),(R Z7178 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z545,Z4631,Z545,Z545⟩,⟨Z1322,(R Z5455 u102 102),Z1322,Z1322⟩,⟨(R (R Z2320 u46 46) u61 61),Z6526,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3495,(R (R Z7596 u28 28) u119 119),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z736 71),Z4986,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1566,(R Z5570 u93 93),Z1566,Z1566⟩,⟨(R Z2608 u118 118),Z6797,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3712⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4215,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z998 84),(R Z5258 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1813 u100 100),(R Z5719 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z3018,Z6938,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),(R Z4477 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R Z5366 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),Z5954,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3326,(R Z7250 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z609,Z4689,Z609,Z609⟩,⟨Z1368,Z5481,Z1368,Z1368⟩,⟨(R u47 Z2403 47),(R Z6710 u119 119),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3550,(R Z7752 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z788,Z5014,Z788,Z788⟩,⟨Z1614,(R Z5600 u102 102),Z1614,Z1614⟩,⟨Z2655,(R Z6829 u28 28),Z2655,Z2655⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z798,Z5021,Z798,Z798⟩,⟨Z1635,(R Z5607 u102 102),Z1635,Z1635⟩,⟨Z2663,Z6834,Z2663,Z2663⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4246,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1003 84),(R Z5263 u102 102),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1819,(R Z5726 u102 102),Z1819,Z1819⟩,⟨(R u57 Z3029 57),Z6973,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4486 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),Z5374,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z5986,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3341,Z7267,Z3341,Z3341⟩⟩,⟨⟨Z638,Z4707,Z638,Z638⟩,⟨Z1378,Z5489,Z1378,Z1378⟩,⟨(R u47 Z2409 47),Z6719,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3568,Z7769,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z5046,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),Z5637,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u84 Z2705 84) 120),Z6856,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨(R Z295 u102 102),Z4307,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u84 Z1019 84),Z5297,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1894 u53 53),Z5759,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z3069,Z7046,Z3069,Z3069⟩⟩,⟨⟨(R u76 Z470 76),(R Z4527 u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1225 84),Z5401,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2187,Z6138,Z2187,Z2187⟩,⟨Z3390,(R Z7356 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z680,Z4950,Z680,Z680⟩,⟨(R u84 Z1429 84),(R (R Z5523 u93 93) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2498 108),Z6749,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3947,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),Z5215,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1720,(R Z5667 u100 100),Z1720,Z1720⟩,⟨(R u120 Z2921 120),Z6890,(R u120 Z2921 120),(R u120 Z2921 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4379 u93 93) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u54 Z1083 54),Z5326,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1981 7),Z5790,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7129 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z517 u12 12),Z4571,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1276 121),Z5433,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2271 108),Z6370,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3452,Z7472,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z707 7),(R Z4971 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1544 126),(R Z5545 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u54 Z2561 54),Z6782,(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4097,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),Z5241,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1765,(R Z5696 u100 100),Z1765,Z1765⟩,⟨(R u121 Z2955 121),Z6919,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4439,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1127 u118 118),Z5351,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2052 u8 8),Z5831,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7193,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4654,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1339,(R Z5462 u102 102),Z1339,Z1339⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6562 u28 28),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3506,(R Z7690 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z754 u111 111),(R Z4994 u100 100),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1588,(R Z5586 u93 93),Z1588,Z1588⟩,⟨Z2619,(R Z6808 u28 28),Z2619,Z2619⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3825,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z804,Z5027,Z804,Z804⟩,⟨Z1643,Z5611,Z1643,Z1643⟩,⟨Z2668,(R Z6840 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4259 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1007 84),Z5269,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1825,(R Z5733 u102 102),Z1825,Z1825⟩,⟨(R u57 Z3033 57),(R Z6992 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4492 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1184,Z5381,Z1184,Z1184⟩,⟨(R u121 Z2125 121),Z6010,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3355,Z7295,Z3355,Z3355⟩⟩,⟨⟨(R Z650 u93 93),Z4931,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1388,Z5497,Z1388,Z1388⟩,⟨(R u47 Z2415 47),Z6726,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3574,Z7780,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R Z5197 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),Z5646,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),Z6864,(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z4319,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1023,Z5305,Z1023,Z1023⟩,⟨(R u117 Z1914 117),Z5766,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7072 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4535 u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1235,Z5407,Z1235,Z1235⟩,⟨(R u47 Z2206 47),Z6190,(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨Z3422,(R Z7401 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z687,(R Z4954 u100 100),Z687,Z687⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z5527 u93 93) u100 100),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u57 Z2509 57),(R Z6754 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4063,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z903 84),(R (R Z5223 u93 93) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1729,(R Z5675 u100 100),Z1729,Z1729⟩,⟨(R u120 (R (R Z2926 u118 118) u119 119) 120),Z6894,(R u120 (R (R Z2926 u118 118) u119 119) 120),(R u120 (R (R Z2926 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4397 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1097 u30 30),(R Z5330 u93 93),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1990 7),Z5800,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3258 u111 111) u119 119) u125 125),Z7138,(R (R (R Z3258 u111 111) u119 119) u125 125),(R (R (R Z3258 u111 111) u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z522 76),Z4594,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1296,Z5441,Z1296,Z1296⟩,⟨(R u108 Z2280 108),(R Z6410 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3470,(R Z7578 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),(R Z4978 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,(R Z5552 u93 93),Z1554,Z1554⟩,⟨(R u54 Z2573 54),Z6786,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4191,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),(R Z5248 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1788,(R Z5710 u102 102),Z1788,Z1788⟩,⟨(R u121 Z2962 121),Z6924,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4451,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),(R Z5355 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2064 120),Z5842,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3318,Z7200,Z3318,Z3318⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4671,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1358,Z5467,Z1358,Z1358⟩,⟨(R u126 Z2380 126),Z6622,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3522,(R Z7739 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z774,(R Z5004 u102 102),Z774,Z774⟩,⟨(R Z1600 u93 93),(R Z5590 u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2632,Z6812,Z2632,Z2632⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z5034,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1653,Z5619,Z1653,Z1653⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6846 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z267,(R Z4271 u102 102),Z267,Z267⟩,⟨(R u84 Z1011 84),Z5277,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1834,(R Z5741 u102 102),Z1834,Z1834⟩,⟨(R u121 Z3047 121),(R Z6996 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z457,(R Z4506 u100 100),Z457,Z457⟩,⟨(R u120 Z1212 120),Z5388,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2145,(R Z6062 u28 28),Z2145,Z2145⟩,⟨Z3373,Z7300,Z3373,Z3373⟩⟩,⟨⟨Z654,Z4939,Z654,Z654⟩,⟨Z1392,(R (R Z5509 u93 93) u100 100),Z1392,Z1392⟩,⟨(R u47 Z2426 47),Z6735,(R u47 Z2426 47),(R u47 Z2426 47)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,Z5202,Z864,Z864⟩,⟨(R u65 Z1701 65),(R (R Z5656 u100 100) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6876,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4343,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u117 Z1053 117),(R Z5315 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u54 Z1930 54),Z5772,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u108 Z3117 108),(R Z7097 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z483,(R Z4551 u102 102),Z483,Z483⟩,⟨(R u57 Z1245 57),(R (R Z5420 u93 93) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2217 108),(R Z6230 u119 119),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3428,(R Z7424 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z696,Z4959,Z696,Z696⟩,⟨Z1461,(R (R Z5534 u93 93) u102 102),Z1461,Z1461⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6762,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4078 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,(R Z5229 u93 93),Z907,Z907⟩,⟨Z1746,(R Z5681 u100 100),Z1746,Z1746⟩,⟨(R u57 Z2940 57),(R Z6900 u119 119),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4419 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1108,(R Z5335 u93 93),Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z5810,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3263 u111 111) u119 119) u125 125),Z7153,(R (R (R Z3263 u111 111) u119 119) u125 125),(R (R (R Z3263 u111 111) u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z529 76),Z4619,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5448 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6446 u119 119),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3475,(R Z7591 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),Z4983,(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1560,(R Z5564 u93 93),Z1560,Z1560⟩,⟨Z2596,(R Z6792 u119 119),Z2596,Z2596⟩,Z3707⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4209 u102 102),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z961,(R Z5252 u100 100),Z961,Z961⟩,⟨Z1803,(R Z5716 u102 102),Z1803,Z1803⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6931 u119 119),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4469 u100 100) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),(R Z5363 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),Z5856,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3322,Z7222,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z593 76),Z4686,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1364 u28 28),Z5475,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2393 126),(R Z6650 u119 119),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3545,(R Z7746 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R Z5011 u102 102),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z1604,(R Z5597 u100 100),Z1604,Z1604⟩,⟨Z2647,Z6821,Z2647,Z2647⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),Z5040,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1657,Z5631,Z1657,Z1657⟩,⟨(R u120 Z2697 120),Z6850,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R Z271 u8 8),Z4289,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u84 Z1015 84),Z5286,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1843 u44 44),(R Z5752 u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u121 Z3057 121),(R Z7021 u119 119),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4515 u102 102),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1220 84),Z5395,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6094,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3384,Z7338,Z3384,Z3384⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4944,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1424,(R Z5514 u93 93),Z1424,Z1424⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6741,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3927 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),Z5209,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1712,(R (R Z5662 u100 100) u102 102),Z1712,Z1712⟩,⟨Z2843,Z6886,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z318 71),Z4367,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1076,Z5320,Z1076,Z1076⟩,⟨Z1937,Z5778,Z1937,Z1937⟩,⟨(R u126 Z3203 126),(R Z7118 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z491,Z4563,Z491,Z491⟩,⟨(R u57 Z1254 57),(R Z5425 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2225 108),Z6322,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3445,(R Z7446 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z702,(R Z4966 u93 93),Z702,Z702⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5540 u93 93) u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z6771,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4087,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,Z5237,Z932,Z932⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5688 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u57 Z2947 57),Z6909,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4428 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1119,Z5342,Z1119,Z1119⟩,⟨(R u71 Z2016 71),Z5821,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3294 126),Z7188,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u76 Z573 76),Z4643,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1331,(R Z5456 u102 102),Z1331,Z1331⟩,⟨Z2330,(R Z6530 u119 119),Z2330,Z2330⟩,⟨Z3498,Z7605,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z739 71),Z4989,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1579,(R Z5571 u93 93),Z1579,Z1579⟩,⟨(R Z2611 u118 118),Z6798,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3713⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4221,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z999 84),(R Z5259 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1814 u100 100),(R Z5720 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z3019 57),Z6939,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4478 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1149 7),(R Z5367 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z5958,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3327,(R Z7252 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z620,Z4691,Z620,Z620⟩,⟨Z1369,Z5482,Z1369,Z1369⟩,⟨(R u47 Z2404 47),Z6713,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3551,(R (R Z7753 u28 28) u119 119),Z3551,Z3551⟩⟩,⟨⟨(R u76 Z790 76),Z5015,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5601 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2659,Z6830,Z2659,Z2659⟩,Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29950 ok29950)
