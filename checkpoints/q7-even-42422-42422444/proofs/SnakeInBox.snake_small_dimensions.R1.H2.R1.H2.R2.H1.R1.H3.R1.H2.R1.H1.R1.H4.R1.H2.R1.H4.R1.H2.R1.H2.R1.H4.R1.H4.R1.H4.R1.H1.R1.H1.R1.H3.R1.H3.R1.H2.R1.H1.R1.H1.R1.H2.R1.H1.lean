import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s32307 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7379562404179991855128) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 126455917625396) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 1035953265735155812) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 675616915825278988) (lf 1859763) (lf 1859763))) (node (node (lf 11543879812) (lf 94568469331996) (lf 11543879812) (lf 11543879812)) (node (lf 130304007577765) (lf 900825483422728250) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901283135817486237712) (lf 1130493676490096662) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3178765) (lf 1071957876451164182) (lf 3178765) (lf 3178765))) (node (node (lf 12282159251) (lf 8486466129995403804700) (lf 12282159251) (lf 12282159251)) (node (lf 30239992635415) (lf 12885639232) (lf 30239992635415) (lf 30239992635415)) (node (lf 1567305452923486236) (lf 138001058709546) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3350935) (lf 1071957877524906022) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413179532) (lf 123156845821996) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691421873) (lf 1080989262411497548) (lf 106115691421873) (lf 106115691421873)) (node (lf 66527500755045) (lf 7010429355525432049672) (lf 66527500755045) (lf 66527500755045)) (node (lf 3416479) (lf 891820484265033796) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 963853888912982040) (lf 1597603) (lf 1597603)) (node (lf 12282290339) (lf 7379562420672666271798) (lf 12282290339) (lf 12282290339)) (node (lf 57729259970569) (lf 16643981418) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117028512710705334) (lf 855785093665898508) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5436088337) (lf 819740900128636956) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 117653784674362) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 1130496975293464602) (lf 14430134467) (lf 14430134467)) (node (lf 3162391) (lf 855768597501820954) (lf 3162391) (lf 3162391))) (node (node (lf 10330573011789929414664) (lf 8486529180390187106332) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416639157) (lf 963880277192048712) (lf 12416639157) (lf 12416639157)) (node (lf 141302345375905) (lf 138000521297968) (lf 141302345375905) (lf 141302345375905)) (node (lf 3342663) (lf 7231979454286396899370) (lf 3342663) (lf 3342663))) (node (node (lf 53330676293661) (lf 8855256909476329340980) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933327044768) (lf 117654858448982) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16175177901) (lf 693629116385280008) (lf 16175177901) (lf 16175177901)) (node (lf 126450683035659) (lf 6980042826) (lf 126450683035659) (lf 126450683035659)))) (node (node (node (lf 13221568645) (lf 1008889885857890328) (lf 13221568645) (lf 13221568645)) (node (lf 101166882275492) (lf 1080963973643862070) (lf 101166882275492) (lf 101166882275492)) (node (lf 58829979623499) (lf 137997836812296) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941693) (lf 693635712381304852) (lf 1941693) (lf 1941693))) (node (node (lf 29138736029715) (lf 10469457948) (lf 29138736029715) (lf 29138736029715)) (node (lf 131954281685164) (lf 15301640250) (lf 131954281685164) (lf 131954281685164)) (node (lf 122609976533143) (lf 138001058627616) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293473) (lf 891800693055733792) (lf 3293473) (lf 3293473))) (node (node (lf 828750302635278472) (lf 8486322023603420708908) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9150449853405433594008) (lf 123158724870216) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1876069) (lf 1130534361105285182) (lf 1876069) (lf 1876069)) (node (lf 3162463) (lf 107764488273988) (lf 3162463) (lf 3162463))) (node (node (lf 123705863938201) (lf 8855301945472603127860) (lf 123705863938201) (lf 123705863938201)) (node (lf 55530236715075) (lf 14362165334) (lf 55530236715075) (lf 55530236715075)) (node (lf 16108085478) (lf 7305703361494888349704) (lf 16108085478) (lf 16108085478)) (lf 8855139800492854706200))) (node (node (node (lf 9740205143287027277830) (lf 125354526933016) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1409195) (lf 8855446061760190873654) (lf 1409195) (lf 1409195)) (node (lf 5436465227) (lf 1130525561656688652) (lf 5436465227) (lf 5436465227)) (node (lf 3293443) (lf 720658409657204758) (lf 3293443) (lf 3293443))) (node (node (lf 99516339626117) (lf 8486403079600620503068) (lf 99516339626117) (lf 99516339626117)) (node (lf 169328347856932) (lf 1008911876090331200) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426767385) (lf 137999715745828) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244337) (lf 999900283352629284) (lf 3244337) (lf 3244337))) (node (node (lf 15944730714125) (lf 900814488574951468) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244527) (lf 1080981565829988428) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029942616135) (lf 1130534362313244752) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309935) (lf 130854232637544) (lf 3309935) (lf 3309935))) (node (node (lf 12013887651) (lf 12080218164) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 15435874394) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153054011731837104) (lf 7305793433487435923464) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 98966247473176)))) (node (node (node (node (lf 155655) (lf 8412580072309605793816) (lf 155655) (lf 155655)) (node (lf 99517413499013) (lf 131953475846196) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 1080989262411546724) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147495) (lf 828752500785184780) (lf 8121147495) (lf 8121147495))) (node (node (lf 385041) (lf 810733699934355484) (lf 385041) (lf 385041)) (node (lf 8707709976289488486564) (lf 105560230330426) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15034097864) (lf 138001058545686) (lf 15034097864) (lf 15034097864)) (node (lf 3293453) (lf 855766399552307222) (lf 3293453) (lf 3293453))) (node (node (lf 1253401) (lf 1008892084881145884) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578646) (lf 9150593972437638709312) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1576312652513886286) (lf 1130517867088445482) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3522881) (lf 891803991590617126) (lf 3522881) (lf 3522881))) (node (node (lf 1826977) (lf 125355869110316) (lf 1826977) (lf 1826977)) (node (lf 106115691323553) (lf 1080990361923141708) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500755017) (lf 8191020976244990836744) (lf 66527500755017) (lf 66527500755017)) (node (lf 94565113888779) (lf 107759119564868) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 1409359877) (lf 1035911484024651800) (lf 1409359877) (lf 1409359877)) (node (lf 126456052375714) (lf 105565330604086) (lf 126456052375714) (lf 126456052375714)) (node (lf 57730333745161) (lf 1130485978969063432) (lf 57730333745161) (lf 57730333745161)) (node (lf 206716307161176) (lf 101164465848332) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812111379) (lf 819740901202378780) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605713) (lf 14362001466) (lf 35737416605713) (lf 35737416605713)) (node (lf 1720468) (lf 1130511268944838682) (lf 1720468) (lf 1720468)) (node (lf 3293463) (lf 6272640670563140157472) (lf 3293463) (lf 3293463))) (node (node (lf 84122774184073) (lf 1035913683316555804) (lf 84122774184073) (lf 84122774184073)) (node (lf 136902151184567) (lf 1035937872303718472) (lf 136902151184567) (lf 136902151184567)) (node (lf 1153045214564843680) (lf 16845832266) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178833) (lf 855785096081817648) (lf 3178833) (lf 3178833))) (node (node (lf 10625756950164750401552) (lf 900818886352912436) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5033730115) (lf 8412724221582542372950) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929895) (lf 6272631650169745866760) (lf 62129856929895) (lf 62129856929895)) (node (lf 6641530511643681980440) (lf 999913473465630800) (lf 6641530511643681980440) (lf 6641530511643681980440)))) (node (node (node (lf 11074183301) (lf 1116976278525394968) (lf 11074183301) (lf 11074183301)) (node (lf 101166882259080) (lf 8412679167994082541622) (lf 101166882259080) (lf 101166882259080)) (node (lf 99740291179273090748661770) (lf 1130484879725854732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17249018049) (lf 828753600833699860) (lf 17249018049) (lf 17249018049))) (node (node (lf 83417800140907063963435012) (lf 864776896402423836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187603) (lf 131948912394298) (lf 3557187603) (lf 3557187603)) (node (lf 1108003719927611542) (lf 137999447310368) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162407) (lf 87967910264864) (lf 3162407) (lf 3162407))) (node (node (lf 50029725442067) (lf 100067101294636) (lf 50029725442067) (lf 50029725442067)) (node (lf 1414164371814629402) (lf 125357748158536) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603338648727339044) (lf 138001997447238) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3514795) (lf 108864000032838) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 8486403092794760036404) (lf 1335331) (lf 1335331)) (node (lf 11953832472922519257092) (lf 1035951066443415642) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129856913457) (lf 891813890416492552) (lf 62129856913457) (lf 62129856913457)) (lf 8855211858086892765208))) (node (node (node (lf 106507) (lf 1080947480969691160) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 1026920777712959542) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 1130491477332590612) (lf 6375989323) (lf 6375989323)) (node (lf 3416479) (lf 738672808166719510) (lf 3416479) (lf 3416479))) (node (node (lf 6641530511650192507012) (lf 963856087936237596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973740181) (lf 1080969471202000960) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691900403601495359512) (lf 1130496976098770982) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3391797) (lf 90166933520420) (lf 3391797) (lf 3391797))) (node (node (lf 2214830101) (lf 1116987273641558060) (lf 2214830101) (lf 2214830101)) (node (lf 1432179870104240174) (lf 126450683035724) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 61029808136231) (lf 1130534363252768862) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391859) (lf 8191246185913173721150) (lf 3391859) (lf 3391859))) (node (node (lf 55528894275619) (lf 8486466143189543338036) (lf 55528894275619) (lf 55528894275619)) (node (lf 98530627489893313900199942) (lf 16643981402) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974899) (lf 7674737322161552801800) (lf 974899) (lf 974899)) (lf 8412535036313332006936)))) (node (node (node (node (lf 548883) (lf 105563317338136) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 963870381587251254) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745223) (lf 136354743648356) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798647) (lf 747674509863337996) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 8486313007608072929308) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488437388) (lf 117653516156986) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 1130517865746268182) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 8781587010278994346006) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768329) (lf 1080949679992815644) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802102669479) (lf 8855464081656258527296) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 1130534359763107882) (lf 1843297) (lf 1843297)) (node (lf 3227973) (lf 8781650069469870669862) (lf 3227973) (lf 3227973))) (node (node (lf 1564823) (lf 9150666019036560490540) (lf 1564823) (lf 1564823)) (node (lf 106115557105825) (lf 136347495776332) (lf 106115557105825) (lf 106115557105825)) (node (lf 66528037642313) (lf 6493929528659879837704) (lf 66528037642313) (lf 66528037642313)) (node (lf 1035933474257108999) (lf 108858631077958) (lf 1035933474257108999) (lf 1035933474257108999)))) (node (node (node (lf 2483134469) (lf 10201169944) (lf 2483134469) (lf 2483134469)) (node (lf 12416589991) (lf 8855337975369133785142) (lf 12416589991) (lf 12416589991)) (node (lf 114912455614601) (lf 1130494775062216712) (lf 114912455614601) (lf 114912455614601)) (node (lf 140754200477880) (lf 891789699013197836) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10134659219) (lf 85767007715356) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 131948912263226) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775721031) (lf 137999044771866) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162395) (lf 936849888300892192) (lf 3162395) (lf 3162395))) (node (node (lf 88520954912905) (lf 10469851164) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526453) (lf 13422395464) (lf 12953526453) (lf 12953526453)) (node (lf 6778806339) (lf 138004682702958) (lf 6778806339) (lf 6778806339)) (node (lf 3342673) (lf 891817192172601406) (lf 3342673) (lf 3342673))) (node (node (lf 87046201075363972785569808) (lf 1080962874132086836) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 6644392003) (lf 8486529212276024311894) (lf 6644392003) (lf 6644392003)) (node (lf 61030076833871) (lf 6494001586253917896712) (lf 61030076833871) (lf 61030076833871)) (lf 7379400274593406222360))) (node (node (node (lf 188423) (lf 1008889886529028120) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 1008906378532306998) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436448843) (lf 1130493675819008012) (lf 5436448843) (lf 5436448843)) (node (lf 3162371) (lf 855765298966937620) (lf 3162371) (lf 3162371))) (node (node (lf 99516339626131) (lf 864776897476165660) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959840787) (lf 16643981370) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769431) (lf 137999447556128) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309863) (lf 765702102512386084) (lf 3309863) (lf 3309863))) (node (node (lf 10404368996933625331722) (lf 94565114003500) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12953559213) (lf 13422641224) (lf 12953559213) (lf 12953559213)) (node (lf 130307497435301) (lf 1130534361642156102) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539301) (lf 114361558040656) (lf 3539301) (lf 3539301))) (node (node (lf 3422871587) (lf 963869282075770932) (lf 3422871587) (lf 3422871587)) (node (lf 125907571876035) (lf 15033172058) (lf 125907571876035) (lf 125907571876035)) (node (lf 1657386792662138928) (lf 999900281473581064) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 7084360455804573614104))) (node (node (node (lf 1155085) (lf 7379472334386467536924) (lf 1155085) (lf 1155085)) (node (lf 1351106279510458380) (lf 1035927976967716918) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449862223) (lf 1130500273425743892) (lf 7449862223) (lf 7449862223)) (node (lf 3547567) (lf 765694404991467542) (lf 3547567) (lf 3547567))) (node (node (lf 10256777027746147745798) (lf 1035913683047907356) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716973625493) (lf 8412679173491640680512) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107521051) (lf 1130512369261789222) (lf 6107521051) (lf 6107521051)) (node (lf 3522871) (lf 855785095410728998) (lf 3522871) (lf 3522871))) (node (node (lf 86322065875085) (lf 8855401020266358947884) (lf 86322065875085) (lf 86322065875085)) (node (lf 12886466742) (lf 737356) (lf 12886466742) (lf 12886466742)) (node (lf 131407143297191) (lf 6272523563778688778248) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408249) (lf 104460584566846) (lf 3408249) (lf 3408249))) (node (node (lf 11611185315) (lf 98963160776756) (lf 11611185315) (lf 11611185315)) (node (lf 127007083520195) (lf 125359358771296) (lf 127007083520195) (lf 127007083520195)) (node (lf 2056439) (lf 936823495189987336) (lf 2056439) (lf 2056439)) (lf 100065759117336)))) (node (node (node (node (lf 1335429) (lf 8265042148516679974936) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 100062672142390) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 131956831289446) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712130743) (lf 765688909446594572) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731785) (lf 7084369465202851627036) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 126450682921018) (lf 7449485359) (lf 7449485359)) (node (lf 12470404365078690807826) (lf 1130534358420930582) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3195157) (lf 828753601236353050) (lf 3195157) (lf 3195157))) (node (node (lf 48930482233365) (lf 1008892085552283676) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653869361651925142) (lf 1080969471202246720) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332689952801) (lf 1130512369932877872) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211591) (lf 855785095679164458) (lf 3211591) (lf 3211591))) (node (node (lf 1318945) (lf 7896026217641687826484) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 16643981388) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1630363545429098570) (lf 675614717875765256) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 12885426187) (lf 1071965570348023878) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 4630814725) (lf 963853890255241240) (lf 4630814725) (lf 4630814725)) (node (lf 11879620745) (lf 1008906378532192310) (lf 11879620745) (lf 11879620745)) (node (lf 114362699792520) (lf 1130507969201946632) (lf 114362699792520) (lf 114362699792520)) (node (lf 2056429) (lf 675621312932266004) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 1026906483658801180) (lf 14161207443) (lf 14161207443)) (node (lf 12953460909) (lf 15033172026) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151126) (lf 1130493677161185312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178785) (lf 7674701306558673305632) (lf 3178785) (lf 3178785))) (node (node (lf 6789122479188201341064) (lf 98967589650476) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622837) (lf 117661166649416) (lf 16711622837) (lf 16711622837)) (node (lf 15369789635) (lf 1130517868430622782) (lf 15369789635) (lf 15369789635)) (node (lf 3227993) (lf 104465953521726) (lf 3227993) (lf 3227993))) (node (node (lf 12953329817) (lf 864790090541957172) (lf 12953329817) (lf 12953329817)) (node (lf 14161600707) (lf 8855473100950141190230) (lf 14161600707) (lf 14161600707)) (node (lf 16108085478) (lf 7305676339897124077576) (lf 16108085478) (lf 16108085478)) (lf 8264843990133075312664))) (node (node (node (lf 9739988966106397196292) (lf 8486529178191163850776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884532267570048622602) (lf 1080963973643976758) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5167996941) (lf 138001058463756) (lf 5167996941) (lf 5167996941)) (node (lf 3227907) (lf 81370840498196) (lf 3227907) (lf 3227907))) (node (node (lf 99516339658901) (lf 7896107269240841109532) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388643) (lf 900825485704495168) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882073) (lf 1130500274499485732) (lf 66526426882073) (lf 66526426882073)) (node (lf 3309867) (lf 792723701350400036) (lf 3309867) (lf 3309867))) (node (node (lf 1286173) (lf 7896071249239915102252) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 1008923970718318668) (lf 12684992669) (lf 12684992669)) (node (lf 1062975421309026468) (lf 16845176906) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3441003) (lf 122058139484248) (lf 3441003) (lf 3441003))) (node (node (lf 15235063971) (lf 1035926877187440692) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 15301640282) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507191877809) (lf 7305766411889671651336) (lf 132507191877809) (lf 132507191877809)) (lf 8412526029114077249560))) (node (node (node (lf 81000834017446539126980612) (lf 8412490002516081475612) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 1116992771199942710) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 1130525562193559572) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227913) (lf 855785094336987158) (lf 3227913) (lf 3227913))) (node (node (lf 100615582834835) (lf 10469605404) (lf 100615582834835) (lf 100615582834835)) (node (lf 828761849185206420) (lf 1008911876090445888) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 745501) (lf 1130525563401519142) (lf 745501) (lf 745501)) (node (lf 3162431) (lf 936849888703545382) (lf 3162431) (lf 3162431))) (node (node (lf 720662262378037388) (lf 1116987273641672748) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926223028272) (lf 1080987063388209228) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108012517094375590) (lf 630578721601978376) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506553) (lf 104460584681534) (lf 3506553) (lf 3506553))) (node (node (lf 125905692565667) (lf 123157382692916) (lf 125905692565667) (lf 125905692565667)) (node (lf 126457260597442) (lf 15033253984) (lf 126457260597442) (lf 126457260597442)) (node (lf 2056419) (lf 7010429357724455305228) (lf 2056419) (lf 2056419)) (lf 1035911484024504344))))) (node (node (node (node (node (lf 155653) (lf 864774696439644184) (lf 155653) (lf 155653)) (node (lf 12148056197) (lf 1080962874132480052) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453701) (lf 8855473108646722584676) (lf 44535120453701) (lf 44535120453701)) (node (lf 1728691) (lf 7010456379322219577356) (lf 1728691) (lf 1728691))) (node (node (lf 11544002701) (lf 6715425576528734748700) (lf 11544002701) (lf 11544002701)) (node (lf 130304007577741) (lf 105558217064506) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298454544) (lf 1130494776001740822) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3195149) (lf 7305766419586253045782) (lf 3195149) (lf 3195149))) (node (node (lf 118209782145171) (lf 963856089278496796) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 8412724209487914467392) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 1130507971483648042) (lf 1826911) (lf 1826911)) (node (lf 3375425) (lf 7305766428382346068006) (lf 3375425) (lf 3375425))) (node (node (lf 1319067) (lf 8486529189186280128556) (lf 1319067) (lf 1319067)) (node (lf 106115691389105) (lf 1117018059967332428) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273498697) (lf 7305577260705321746440) (lf 57731273498697) (lf 57731273498697)) (node (lf 3383707) (lf 891820485338775620) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106663500726404) (lf 83568924131352) (lf 106663500726404) (lf 106663500726404)) (node (lf 15503515811) (lf 864791189114060854) (lf 15503515811) (lf 15503515811)) (node (lf 57730333810761) (lf 136355548954736) (lf 57730333810761) (lf 57730333810761)) (node (lf 2039929) (lf 936849886958714892) (lf 2039929) (lf 2039929))) (node (node (lf 5436219409) (lf 8264961085922410414108) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 1008923970718318650) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 1130500273828397082) (lf 14430134419) (lf 14430134419)) (node (lf 3211543) (lf 855768598575562778) (lf 3211543) (lf 3211543))) (node (node (lf 10330573015638421454856) (lf 1026906484061798428) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 101717107974297) (lf 109957203198024) (lf 101717107974297) (lf 101717107974297)) (node (lf 140752589668560) (lf 1130534360165761072) (lf 140752589668560) (lf 140752589668560)) (node (lf 3457353) (lf 855777392655319082) (lf 3457353) (lf 3457353))) (node (node (lf 35736342700049) (lf 9150404814656219037748) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602263833815416992) (lf 1080981565830021206) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15906676909) (lf 828750301493461000) (lf 15906676909) (lf 15906676909)) (node (lf 737287) (lf 999913472794493008) (lf 737287) (lf 737287)))) (node (node (node (lf 10000375941) (lf 1026904284635807768) (lf 10000375941) (lf 10000375941)) (node (lf 96768164659336) (lf 1116992771199696950) (lf 96768164659336) (lf 96768164659336)) (node (lf 58829979639883) (lf 1130525561388253192) (lf 58829979639883) (lf 58829979639883)) (node (lf 140754267504828) (lf 828750302298767380) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 29139004465171) (lf 7379562406379015110684) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 126450951569466) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 1130507970812559392) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3326241) (lf 891800694129475616) (lf 3326241) (lf 3326241))) (node (node (lf 828750302635262088) (lf 819749697295401004) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 34638576050203) (lf 8486529204579442917448) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731139264549) (lf 138001863229508) (lf 57731139264549) (lf 57731139264549)) (node (lf 3211615) (lf 107764488405060) (lf 3211615) (lf 3211615))) (node (node (lf 123708011454621) (lf 105565196386356) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530505150531) (lf 131955757547606) (lf 55530505150531) (lf 55530505150531)) (node (lf 1958118) (lf 792708306174345224) (lf 1958118) (lf 1958118)) (lf 9150287705672744402968))) (node (node (node (lf 10268778629) (lf 1035911484293300248) (lf 10268778629) (lf 10268778629)) (node (lf 11544125602) (lf 9150593966940080570422) (lf 11544125602) (lf 11544125602)) (node (lf 5436465223) (lf 1130534357749841932) (lf 5436465223) (lf 5436465223)) (node (lf 3318163) (lf 720658410730946582) (lf 3318163) (lf 3318163))) (node (node (lf 10537312389) (lf 900805694495195164) (lf 10537312389) (lf 10537312389)) (node (lf 169328347856916) (lf 1026926274868248640) (lf 169328347856916) (lf 169328347856916)) (node (lf 12691900407449987498056) (lf 1130525563267301412) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260721) (lf 101166076461092) (lf 3260721) (lf 3260721))) (node (node (lf 1946378261) (lf 7896107278036934131756) (lf 1946378261) (lf 1946378261)) (node (lf 35738356211759) (lf 1117010363385823308) (lf 35738356211759) (lf 35738356211759)) (node (lf 61029942616103) (lf 138003608223832) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457393) (lf 7305793463174249873470) (lf 3457393) (lf 3457393))) (node (node (lf 15235113123) (lf 963869282344288308) (lf 15235113123) (lf 15235113123)) (node (lf 56630151028807) (lf 136347495776346) (lf 56630151028807) (lf 56630151028807)) (node (lf 9445818464107209818288) (lf 7674728314962298044424) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 819738698957897752)))) (node (node (node (node (lf 286727) (lf 8486367048604578218008) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 136351522422836) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852103) (lf 15301689444) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121147479) (lf 738667310608580620) (lf 8121147479) (lf 8121147479))) (node (node (lf 385035) (lf 7896017197248293535772) (lf 385035) (lf 385035)) (node (lf 8707655931444491223180) (lf 12885426234) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16107839688) (lf 1130507970141470742) (lf 16107839688) (lf 16107839688)) (node (lf 3162383) (lf 891795195497594902) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768341) (lf 1026906483659063324) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512780695877238806) (lf 123158187999296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1576312102422495310) (lf 138000118513706) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3547567) (lf 8191246172719034187814) (lf 3547567) (lf 3547567))) (node (node (lf 1269911) (lf 1080958476085968940) (lf 1269911) (lf 1269911)) (node (lf 141300197744817) (lf 1117019159478976588) (lf 141300197744817) (lf 141300197744817)) (node (lf 66528037642341) (lf 5682272789415183171592) (lf 66528037642341) (lf 66528037642341)) (node (lf 864791188308672523) (lf 936857579513528390) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 2483101701) (lf 83569997873176) (lf 2483101701) (lf 2483101701)) (node (lf 11879637157) (lf 900819986133090358) (lf 11879637157) (lf 11879637157)) (node (lf 99135754527527676485877828) (lf 1130488177992351752) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 206716307046488) (lf 7231979437793722482700) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5570207763) (lf 8855256896282189807644) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446957) (lf 123151745499194) (lf 62126769446957) (lf 62126769446957)) (node (lf 14094467220) (lf 1130512368456482842) (lf 14094467220) (lf 14094467220)) (node (lf 3326231) (lf 828753601639006240) (lf 3326231) (lf 3326231))) (node (node (lf 101715094462613) (lf 8855473069064303984668) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639129) (lf 109958276939848) (lf 12416639129) (lf 12416639129)) (node (lf 140752589553824) (lf 16845832280) (lf 140752589553824) (lf 140752589553824)) (node (lf 3211601) (lf 936849889374634032) (lf 3211601) (lf 3211601))) (node (node (lf 10625756967207516209176) (lf 98962086772788) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 5570601027) (lf 8855446079352376918102) (lf 5570601027) (lf 5570601027)) (node (lf 62129856929871) (lf 6493992579054663139336) (lf 62129856929871) (lf 62129856929871)) (node (lf 6715317487938654404632) (lf 122052770775128) (lf 6715317487938654404632) (lf 6715317487938654404632)))) (node (node (node (lf 13221666949) (lf 10201284632) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 8486466144289054965814) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 1130485979237498892) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17248952545) (lf 855785094202769428) (lf 17248952545) (lf 17248952545))) (node (node (lf 10182728842672787832836) (lf 8265006121918684200988) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3959873587) (lf 136347495776314) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568553853078) (lf 1130517866417356832) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211559) (lf 999887085186564128) (lf 3211559) (lf 3211559))) (node (node (lf 50031738724379) (lf 864785690750566444) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814563866) (lf 8855473093253559795784) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1603336999258325028) (lf 1130517868967493702) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375461) (lf 1071965575314260038) (lf 3375461) (lf 3375461))) (node (node (lf 2617548835) (lf 8855337974269622157364) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 123152416637018) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129856716849) (lf 101164197167112) (lf 62129856716849) (lf 62129856716849)) (lf 9150359763266782461976))) (node (node (node (lf 221195) (lf 10201415704) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 8855464076158700388406) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1130493676355878932) (lf 7449731147) (lf 7449731147)) (node (lf 3449251) (lf 828753600967917590) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 85767947386908) (lf 1237015) (lf 1237015)) (node (lf 103915996995733) (lf 1116998268757835840) (lf 103915996995733) (lf 103915996995733)) (node (lf 6376087635) (lf 1130500274633703462) (lf 6376087635) (lf 6376087635)) (node (lf 3473717) (lf 828755801064947750) (lf 3473717) (lf 3473717))) (node (node (lf 2214830093) (lf 11543347244) (lf 2214830093) (lf 2214830093)) (node (lf 1432179870104207406) (lf 7114276940) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 108203214782563847118798918) (lf 138004682096744) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424627) (lf 891817186803892286) (lf 3424627) (lf 3424627))) (node (node (lf 55528894341157) (lf 8855401024664405458996) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 8486529217773582450784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 891787498916200456) (lf 811059) (lf 811059)) (lf 8486322012608304431128)))) (node (node (node (node (lf 548899) (lf 900803493458673688) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 100061598400566) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 1080990361923174502) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986667575) (lf 828755799320117260) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731789) (lf 8855247889082935050268) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 6040420410) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 137998776336406) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 82470352125974) (lf 3293455) (lf 3293455))) (node (node (lf 48930482233367) (lf 10469720092) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642742935) (lf 125357211287616) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338081) (lf 138001058758704) (lf 6510338081) (lf 6510338081)) (node (lf 3260741) (lf 828759099868315690) (lf 3260741) (lf 3260741))) (node (node (lf 1826967) (lf 131952938975276) (lf 1826967) (lf 1826967)) (node (lf 106115288670369) (lf 868428) (lf 106115288670369) (lf 106115288670369)) (node (lf 13282196226605860044900) (lf 828744803935240200) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 105560230330375) (lf 936857580050448454) (lf 105560230330375) (lf 105560230330375)))) (node (node (node (lf 4630618117) (lf 8265105198911463276568) (lf 4630618117) (lf 4630618117)) (node (lf 11879637129) (lf 109963377180726) (lf 11879637129) (lf 11879637129)) (node (lf 114912455598217) (lf 1130496974085505032) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712122552) (lf 76972793987084) (lf 16712122552) (lf 16712122552))) (node (node (lf 10403094675) (lf 963856087936090140) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645491191824) (lf 737338) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232775720983) (lf 1130525562596212762) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195163) (lf 101165807894560) (lf 3195163) (lf 3195163))) (node (node (lf 101715631349909) (lf 131951865233436) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288703129) (lf 8265105225299742343240) (lf 106115288703129) (lf 106115288703129)) (node (lf 7181492323) (lf 1130511271360757822) (lf 7181492323) (lf 7181492323)) (node (lf 3277139) (lf 104465953275966) (lf 3277139) (lf 3277139))) (node (node (lf 10805813401) (lf 12080070708) (lf 10805813401) (lf 10805813401)) (node (lf 13356277955) (lf 8855464093750886432854) (lf 13356277955) (lf 13356277955)) (node (lf 61030076833839) (lf 828753600028393480) (lf 61030076833839) (lf 61030076833839)) (lf 702645109854011416))) (node (node (node (lf 319495) (lf 8855446045267516456984) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 1026920777310224438) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921869) (lf 1130494775330652172) (lf 44535388921869) (lf 44535388921869)) (node (lf 3187075) (lf 891794095046443028) (lf 3187075) (lf 3187075))) (node (node (lf 10537312403) (lf 8855301932278463594524) (lf 10537312403) (lf 10537312403)) (node (lf 12282405043) (lf 900825483691229248) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348761) (lf 1130534359092019232) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162411) (lf 765702103586127908) (lf 3162411) (lf 3162411))) (node (node (lf 10404369013426366930954) (lf 1080958476085575724) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12953559197) (lf 9150666034429723279432) (lf 12953559197) (lf 12953559197)) (node (lf 129757741859012) (lf 138002668585034) (lf 129757741859012) (lf 129757741859012)) (node (lf 3457383) (lf 999913478834339920) (lf 3457383) (lf 3457383))) (node (node (lf 11208532131) (lf 98962086920244) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 1035953265466703962) (lf 15369543875) (lf 15369543875)) (node (lf 1657386792259289136) (lf 101164197412872) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 7379508360984463310872))) (node (node (node (lf 42334217805837) (lf 774704902915325980) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 8855473083357955145782) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 1130507970007253012) (lf 1712209) (lf 1712209)) (node (lf 3383707) (lf 765694405930991638) (lf 3383707) (lf 3383707))) (node (node (lf 10256777044238889312274) (lf 85769021128732) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 103915996881045) (lf 8486466149786613104704) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232909840411) (lf 137999849963558) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359035) (lf 882806693175001126) (lf 3359035) (lf 3359035))) (node (node (lf 88521223348365) (lf 117659287601196) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 1026943867054456908) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846534) (lf 6493884492663606050824) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424633) (lf 936853182003937342) (lf 3424633) (lf 3424633))) (node (node (lf 12148056227) (lf 1080962874132348980) (lf 12148056227) (lf 12148056227)) (node (lf 127008023060679) (lf 8855473106447699329120) (lf 127008023060679) (lf 127008023060679)) (node (lf 2023651) (lf 936823496263729160) (lf 2023651) (lf 2023651)) (lf 83567984459800)))) (node (node (node (node (lf 1597573) (lf 900803495471939608) (lf 1597573) (lf 1597573)) (node (lf 10847144912192639614982) (lf 1080963973643714614) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 136354877866086) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781975) (lf 828759097855049740) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288473609) (lf 7379517370382741323804) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 7114162234) (lf 3154468903) (lf 3154468903)) (node (lf 1761491) (lf 1130491477735243802) (lf 1761491) (lf 1761491)) (node (lf 3227925) (lf 936849887898239002) (lf 3227925) (lf 3227925))) (node (node (lf 48929945329673) (lf 8855446047466539712540) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076626847213796245654) (lf 12885770304) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287299617) (lf 138000521052208) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227975) (lf 101166478983210) (lf 3227975) (lf 3227975))) (node (node (lf 18143888220177) (lf 8412535051706494795828) (lf 18143888220177) (lf 18143888220177)) (node (lf 9445602264933595545776) (lf 1008923970718351446) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1630363545429098538) (lf 6493947543058389352456) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 126450682920971) (lf 999907975907491910) (lf 126450682920971) (lf 126450682920971)))) (node (node (node (lf 9463472261) (lf 8855401009271242670104) (lf 9463472261) (lf 9463472261)) (node (lf 12416491657) (lf 1026920777310109750) (lf 12416491657) (lf 12416491657)) (node (lf 114362699776136) (lf 1130512367248523272) (lf 114362699776136) (lf 114362699776136)) (node (lf 2056381) (lf 675621313871790100) (lf 2056381) (lf 2056381))) (node (node (lf 7748434236364146507923) (lf 1035913683047759900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 1035953265466703930) (lf 16174686381) (lf 16174686381)) (node (lf 103367511405016791359471638) (lf 1130494776672829472) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211553) (lf 855771896036704288) (lf 3211553) (lf 3211553))) (node (node (lf 720660063086346376) (lf 7896026213243641315372) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526425) (lf 1008916274136957000) (lf 12953526425) (lf 12953526425)) (node (lf 15369789603) (lf 138001460691006) (lf 15369789603) (lf 15369789603)) (node (lf 3277145) (lf 1071961177267748926) (lf 3277145) (lf 3277145))) (node (node (lf 15100813465) (lf 8412580087702768582708) (lf 15100813465) (lf 15100813465)) (node (lf 15235342531) (lf 126458199326806) (lf 15235342531) (lf 15235342531)) (node (lf 16108085478) (lf 7674611221371986198536) (lf 16108085478) (lf 16108085478)) (lf 8412417942723020161048))) (node (node (node (lf 79791760533807327459983364) (lf 1026904285038542872) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 12214550582) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 1130507969470382092) (lf 44535388872717) (lf 44535388872717)) (node (lf 3252619) (lf 999880488116797460) (lf 3252619) (lf 3252619))) (node (node (lf 10537345173) (lf 900805693421453340) (lf 10537345173) (lf 10537345173)) (node (lf 12282388627) (lf 109964048269376) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 138001058660388) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391789) (lf 855785095276511268) (lf 3391789) (lf 3391789))) (node (node (lf 18143888236565) (lf 864785692495446060) (lf 18143888236565) (lf 18143888236565)) (node (lf 864795044384964764) (lf 1026938369496236108) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 129757741613220) (lf 138004682096714) (lf 129757741613220) (lf 129757741613220)) (node (lf 3457387) (lf 12348883032) (lf 3457387) (lf 3457387))) (node (node (lf 11476983971) (lf 98963160662068) (lf 11476983971) (lf 11476983971)) (node (lf 15369543813) (lf 126450951569498) (lf 15369543813) (lf 15369543813)) (node (lf 132507057660081) (lf 855758701897170952) (lf 132507057660081) (lf 132507057660081)) (lf 8486313005409049673752))) (node (node (node (lf 95118293049477) (lf 8486276978811053899804) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125925) (lf 12214681654) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192781) (lf 1130534358286712852) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260681) (lf 936849887629803542) (lf 3260681) (lf 3260681))) (node (node (lf 118207768879251) (lf 963856088204754972) (lf 118207768879251) (lf 118207768879251)) (node (lf 846776247694688404) (lf 1026926274868363328) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 794701) (lf 137999850209318) (lf 794701) (lf 794701)) (node (lf 3244351) (lf 101166210547750) (lf 3244351) (lf 3244351))) (node (node (lf 846764701413228692) (lf 11543461932) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 175926223028256) (lf 1117015860944044108) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108016365720617126) (lf 5534689829625983565832) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539321) (lf 999903577860980798) (lf 3539321) (lf 3539321))) (node (node (lf 125906229436579) (lf 8486529193584326639668) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035945575462789314) (lf 9150666047623862812768) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2056403) (lf 6051207673089068548108) (lf 2056403) (lf 2056403)) (lf 83569997725720))))) (node (node (node (node (node (lf 286725) (lf 7896071238244798824472) (lf 286725) (lf 286725)) (node (lf 15369412773) (lf 12080463924) (lf 15369412773) (lf 15369412773)) (node (lf 48933166964805) (lf 9150621013826612281444) (lf 48933166964805) (lf 48933166964805)) (node (lf 1126035161941164210) (lf 7010483400919983849484) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 94568470126724) (lf 810733698726395932) (lf 94568470126724) (lf 94568470126724)) (node (lf 130303739076749) (lf 963875879145439290) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353737) (lf 1130496975025029142) (lf 132506252353737) (lf 132506252353737)) (node (lf 3244301) (lf 855766398478565398) (lf 3244301) (lf 3244301))) (node (node (lf 14429905047) (lf 8855401011470265925660) (lf 14429905047) (lf 14429905047)) (node (lf 65424633159703) (lf 1008911876761583680) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690034775) (lf 1130512369530224682) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408193) (lf 855775195645329446) (lf 3408193) (lf 3408193))) (node (node (lf 1319063) (lf 1026915280154820652) (lf 1319063) (lf 1319063)) (node (lf 106115691389089) (lf 15301640268) (lf 106115691389089) (lf 106115691389089)) (node (lf 66528037642343) (lf 666607516607741960) (lf 66528037642343) (lf 66528037642343)) (node (lf 83568923705351) (lf 936856480538820676) (lf 83568923705351) (lf 83568923705351)))) (node (node (node (lf 1089541) (lf 1008889885857775640) (lf 1089541) (lf 1089541)) (node (lf 15503646887) (lf 864791191127326774) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852041) (lf 1130480481410842632) (lf 48933703852041) (lf 48933703852041)) (node (lf 1693419988264484952) (lf 101164465717260) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1204243) (lf 8412535038512355262492) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 117654858416186) (lf 7449600047) (lf 7449600047)) (node (lf 14161584277) (lf 138001058578458) (lf 14161584277) (lf 14161584277)) (node (lf 3227927) (lf 891797395594592282) (lf 3227927) (lf 3227927))) (node (node (lf 10330573015638421438472) (lf 8855464061865049227292) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12953526455) (lf 1008916274136842312) (lf 12953526455) (lf 12953526455)) (node (lf 123709957996704) (lf 138001461477438) (lf 123709957996704) (lf 123709957996704)) (node (lf 3490121) (lf 891806191687614506) (lf 3490121) (lf 3490121))) (node (node (lf 53330676293657) (lf 100067638165556) (lf 53330676293657) (lf 53330676293657)) (node (lf 1597507) (lf 1117010363385856086) (lf 1597507) (lf 1597507)) (node (lf 131957302001836) (lf 720650713075810312) (lf 131957302001836) (lf 131957302001836)) (node (lf 737291) (lf 114356189331536) (lf 737291) (lf 737291)))) (node (node (node (lf 11074117765) (lf 83569997987864) (lf 11074117765) (lf 11074117765)) (node (lf 101166211170440) (lf 12214435894) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829979607107) (lf 137997836943368) (lf 58829979607107) (lf 58829979607107)) (node (lf 17249018097) (lf 7010483405318030360596) (lf 17249018097) (lf 17249018097))) (node (node (lf 29139004497941) (lf 864776895462899740) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 1080990361923141690) (lf 3691421747) (lf 3691421747)) (node (lf 999917328870719638) (lf 1130511269347491872) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3227941) (lf 87966836408352) (lf 3227941) (lf 3227941))) (node (node (lf 1269787) (lf 8855256905078282829868) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 8855464086054305038408) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731139018789) (lf 1130525565414785092) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277151) (lf 936857586492899398) (lf 3277151) (lf 3277151))) (node (node (lf 123708011454617) (lf 7896107282434980642868) (lf 123708011454617) (lf 123708011454617)) (node (lf 55530505183301) (lf 136353804124246) (lf 55530505183301) (lf 55530505183301)) (node (lf 1974385) (lf 792708307113869320) (lf 1974385) (lf 1974385)) (lf 6641602569237720039448))) (node (node (node (lf 13490135177) (lf 8855473066865280729112) (lf 13490135177) (lf 13490135177)) (node (lf 1400994) (lf 123157516910646) (lf 1400994) (lf 1400994)) (node (lf 6376005711) (lf 1130485979774369812) (lf 6376005711) (lf 6376005711)) (node (lf 3326211) (lf 6272631657866327261206) (lf 3326211) (lf 3326211))) (node (node (lf 12147990677) (lf 8855337961075482624028) (lf 12147990677) (lf 12147990677)) (node (lf 1387137825643986964) (lf 1035933474257207360) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12691792317210438467608) (lf 137999715991588) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3309873) (lf 7231979450987862016036) (lf 3309873) (lf 3309873))) (node (node (lf 1946378253) (lf 1026915279751970860) (lf 1946378253) (lf 1946378253)) (node (lf 34638576148527) (lf 14362001484) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731273252903) (lf 138004682096728) (lf 57731273252903) (lf 57731273252903)) (node (lf 3482023) (lf 882809986475393086) (lf 3482023) (lf 3482023))) (node (node (lf 8338730055520019054755) (lf 8265105214304626065460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 868442) (lf 56630687899719) (lf 56630687899719)) (node (lf 1153054011597390000) (lf 882780299661443080) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 819738700165857304)))) (node (node (node (node (lf 286731) (lf 864774698452910104) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 864791188308705334) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874311) (lf 9150666049822886068324) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121147447) (lf 738667311682322444) (lf 8121147447) (lf 8121147447))) (node (node (lf 647175) (lf 8264952078723155656732) (lf 647175) (lf 647175)) (node (lf 8707709976289488486540) (lf 1080973869248479290) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16107962577) (lf 1130512368188047382) (lf 16107962577) (lf 16107962577)) (node (lf 3211535) (lf 891795196571336726) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 1035913683048022044) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091751) (lf 8486529200181396406336) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321431) (lf 1130525563669954602) (lf 15101321431) (lf 15101321431)) (node (lf 3178821) (lf 91266445148198) (lf 3178821) (lf 3178821))) (node (node (lf 1564827) (lf 1116987273641803820) (lf 1564827) (lf 1564827)) (node (lf 106115557171377) (lf 15435874380) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129454227529) (lf 6051207670890045292552) (lf 62129454227529) (lf 62129454227529)) (node (lf 1080963973643681803) (lf 108857557336134) (lf 1080963973643681803) (lf 1080963973643681803)))) (node (node (node (lf 4630585349) (lf 1080947480969445400) (lf 4630585349) (lf 4630585349)) (node (lf 12416508069) (lf 8265042165009354391606) (lf 12416508069) (lf 12416508069)) (node (lf 114912455614661) (lf 1130491476527284232) (lf 114912455614661) (lf 114912455614661)) (node (lf 17181909238) (lf 855760900920426508) (lf 17181909238) (lf 17181909238))) (node (node (lf 1812127763) (lf 100066027552796) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672337) (lf 125351037190202) (lf 62125695672337) (lf 62125695672337)) (node (lf 1605780) (lf 137999044657178) (lf 1605780) (lf 1605780)) (node (lf 3408153) (lf 792721501253402656) (lf 3408153) (lf 3408153))) (node (node (lf 88520954929289) (lf 126454307012636) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622839) (lf 1080973869248512072) (lf 16711622839) (lf 16711622839)) (node (lf 6913040483) (lf 138003608961118) (lf 6913040483) (lf 6913040483)) (node (lf 3244369) (lf 101166881636400) (lf 3244369) (lf 3244369))) (node (node (lf 10625756967207516209168) (lf 1026919677798334516) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5033746499) (lf 9150593984532266614870) (lf 5033746499) (lf 5033746499)) (node (lf 62129856929839) (lf 738665111585325064) (lf 62129856929839) (lf 62129856929839)) (node (lf 702645108646051864) (lf 130849266532440) (lf 702645108646051864) (lf 702645108646051864)))) (node (node (node (lf 13221798021) (lf 8412724187497681911832) (lf 13221798021) (lf 13221798021)) (node (lf 32438747504683) (lf 8855401025763917086774) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385788735498) (lf 1130488178260787212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248952513) (lf 936849887495585812) (lf 17248952513) (lf 17248952513))) (node (node (lf 86321931657363) (lf 8412580074508629049372) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691405347) (lf 868410) (lf 3691405347) (lf 3691405347)) (node (lf 9076798001593970114710) (lf 137999447425056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227943) (lf 828753601907441700) (lf 3227943) (lf 3227943))) (node (node (lf 50031738707987) (lf 94563100737580) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414162721943142426) (lf 9150620998433449492552) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603338648727093284) (lf 1130525565549002822) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3391845) (lf 114361557975114) (lf 3391845) (lf 3391845))) (node (node (lf 2885984291) (lf 9150485879449511854132) (lf 2885984291) (lf 2885984291)) (node (lf 11953940561512800755716) (lf 1080987063388209242) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 62129454063665) (lf 936849886690279432) (lf 62129454063665) (lf 62129454063665)) (lf 94568200896536))) (node (node (node (lf 352267) (lf 131951596797976) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 9150611981338590085174) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1130494775867523092) (lf 6375989319) (lf 6375989319)) (node (lf 3482023) (lf 7305658333195195957270) (lf 3482023) (lf 3482023))) (node (node (lf 47832447000599) (lf 1008892084881031196) (lf 47832447000599) (lf 47832447000599)) (node (lf 99517816152213) (lf 12885524544) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376087627) (lf 138001058676774) (lf 6376087627) (lf 6376087627)) (node (lf 3522869) (lf 765703201084489766) (lf 3522869) (lf 3522869))) (node (node (lf 88521223397525) (lf 963864884297777196) (lf 88521223397525) (lf 88521223397525)) (node (lf 1432179320012849198) (lf 131948912263244) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 108203214782563847118798886) (lf 5903588682303826657288) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3252619) (lf 8781541996272953114686) (lf 3252619) (lf 3252619))) (node (node (lf 55528894275589) (lf 117659824472116) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768226848774) (lf 8855464099248444571744) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 679987) (lf 891787499989942280) (lf 679987) (lf 679987)) (lf 819738702179123224)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7896107267041817853976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 1026920777309962294) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 15435907174) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712130791) (lf 7010528436916257636364) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 98966515908636) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 123151745384506) (lf 3288719399) (lf 3288719399)) (node (lf 5839151171) (lf 1130525562327777302) (lf 5839151171) (lf 5839151171)) (node (lf 3326223) (lf 1071939182068957206) (lf 3326223) (lf 3326223))) (node (node (lf 48929945346057) (lf 8412724189696705167388) (lf 48929945346057) (lf 48929945346057)) (node (lf 7010591510958326464662) (lf 1035933474525855808) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690018385) (lf 1130507971886301232) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342661) (lf 792726998811541546) (lf 3342661) (lf 3342661))) (node (node (lf 1827007) (lf 136350985551916) (lf 1827007) (lf 1827007)) (node (lf 141300197695665) (lf 1117024657037197388) (lf 141300197695665) (lf 141300197695665)) (node (lf 61030076604459) (lf 7010438362724686807048) (lf 61030076604459) (lf 61030076604459)) (node (lf 1080969471201902599) (lf 936857581124190278) (lf 1080969471201902599) (lf 1080969471201902599)))) (node (node (node (lf 2483200005) (lf 8412679151501408124952) (lf 2483200005) (lf 2483200005)) (node (lf 12416508041) (lf 963870381587398710) (lf 12416508041) (lf 12416508041)) (node (lf 114362699792580) (lf 1130500272620437512) (lf 114362699792580) (lf 114362699792580)) (node (lf 17181909176) (lf 828744804740546580) (lf 17181909176) (lf 17181909176))) (node (node (lf 12013707411) (lf 85767947239452) (lf 12013707411) (lf 12013707411)) (node (lf 11216124835161333678096) (lf 1026943867054456890) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48934106488855) (lf 137999044902938) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244315) (lf 999900283084193824) (lf 3244315) (lf 3244315))) (node (node (lf 101715094446217) (lf 136349911810076) (lf 101715094446217) (lf 101715094446217)) (node (lf 136902151184565) (lf 8855401035659521736776) (lf 136902151184565) (lf 136902151184565)) (node (lf 7181459523) (lf 1130512370872401982) (lf 7181459523) (lf 7181459523)) (node (lf 3359063) (lf 936853188446388286) (lf 3359063) (lf 3359063))) (node (node (lf 12953329821) (lf 864790089602433076) (lf 12953329821) (lf 12953329821)) (node (lf 14161584323) (lf 125358687682646) (lf 14161584323) (lf 14161584323)) (node (lf 13503521126143398363182) (lf 6494019600652427411464) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 7895909108658213191704))) (node (node (node (lf 581639) (lf 9150593950447406153752) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 1035927976699183158) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167996997) (lf 1130496974353940492) (lf 5167996997) (lf 5167996997)) (node (lf 3195139) (lf 81369766641684) (lf 3195139) (lf 3195139))) (node (node (lf 12147925139) (lf 105563585773596) (lf 12147925139) (lf 12147925139)) (node (lf 12148170915) (lf 7896107289032050409536) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882121) (lf 1130494776941264932) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195179) (lf 828759099465662500) (lf 3195179) (lf 3195179))) (node (node (lf 10404369013426299748362) (lf 11543199788) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12685058221) (lf 131954818023496) (lf 12685058221) (lf 12685058221)) (node (lf 129757741858980) (lf 16845045834) (lf 129757741858980) (lf 129757741858980)) (node (lf 3228009) (lf 114361558171728) (lf 3228009) (lf 3228009))) (node (node (lf 11476967587) (lf 1008905279020564532) (lf 11476967587) (lf 11476967587)) (node (lf 15369576645) (lf 1080989262411497562) (lf 15369576645) (lf 15369576645)) (node (lf 132507192107217) (lf 1071957875511640072) (lf 132507192107217) (lf 132507192107217)) (lf 810731500911099928))) (node (node (node (lf 80999653353768227677749252) (lf 7895981168451274506268) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 126456051843126) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434569) (lf 1130512368053829652) (lf 62127843434569) (lf 62127843434569)) (node (lf 3178761) (lf 7305703369191469744150) (lf 3178761) (lf 3178761))) (node (node (lf 10256777044238889312262) (lf 1080949679992700956) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 846777897163571364) (lf 8855401031261475225664) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 794715) (lf 1130517866820010022) (lf 794715) (lf 794715)) (node (lf 3391803) (lf 891813892429758502) (lf 3391803) (lf 3391803))) (node (node (lf 103914654638229) (lf 1026915279752085548) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356162593) (lf 1035951066443415628) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 7305541231908302716936) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3449251) (lf 8191291221909447508030) (lf 3449251) (lf 3449251))) (node (node (lf 15369281699) (lf 12080332852) (lf 15369281699) (lf 15369281699)) (node (lf 127008023044291) (lf 126458870415456) (lf 127008023044291) (lf 127008023044291)) (node (lf 2023635) (lf 74773770731528) (lf 2023635) (lf 2023635)) (lf 83568923983896)))) (node (node (node (node (lf 1335443) (lf 9150485864056349065240) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109417990) (lf 1116992771199549494) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333745221) (lf 1117024657037197418) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781943) (lf 792710506137124876) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957257) (lf 819740899189112860) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 131948912148538) (lf 4228243499) (lf 4228243499)) (node (lf 1728707) (lf 1130493676758532122) (lf 1728707) (lf 1728707)) (node (lf 3277077) (lf 101165405241370) (lf 3277077) (lf 3277077))) (node (node (lf 48930482233353) (lf 9150593952646429409308) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653869361651826838) (lf 131954281152576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345490641) (lf 1130517867491098672) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260743) (lf 999900283755282474) (lf 3260743) (lf 3260743))) (node (node (lf 35736342732825) (lf 8486322028001467220020) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933595545760) (lf 1026938369496268886) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1630361895557480490) (lf 828747002958528520) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 622603) (lf 8781650087062056714310) (lf 622603) (lf 622603)))) (node (node (node (lf 10000343173) (lf 9150548914451132366872) (lf 10000343173) (lf 10000343173)) (node (lf 12416589961) (lf 1035927976699068470) (lf 12416589961) (lf 12416589961)) (node (lf 50033081294923) (lf 137997836697608) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105581) (lf 7010456383720266088468) (lf 2105581) (lf 2105581))) (node (node (lf 1220629) (lf 85769020981276) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 125351439925306) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038939215052822) (lf 1130496975696117792) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3244321) (lf 8191210140623480274976) (lf 3244321) (lf 3244321))) (node (node (lf 828750302635278484) (lf 819749696221659180) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711688377) (lf 13422510152) (lf 16711688377) (lf 16711688377)) (node (lf 15504007363) (lf 1130525565012131902) (lf 15504007363) (lf 15504007363)) (node (lf 3342681) (lf 891820490707484740) (lf 3342681) (lf 3342681))) (node (node (lf 15101075617) (lf 8486367063997741006900) (lf 15101075617) (lf 15101075617)) (node (lf 1017928977795809475) (lf 1080981565830152278) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 16108085478) (lf 765686709349597192) (lf 16108085478) (lf 16108085478)) (lf 8486204919017992585240))) (node (node (node (lf 9740205138888510980100) (lf 8855464059666025971736) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11544125602) (lf 8412724203990356328502) (lf 11544125602) (lf 11544125602)) (node (lf 5436448781) (lf 1130512367516958732) (lf 5436448781) (lf 5436448781)) (node (lf 3260675) (lf 693636811892932630) (lf 3260675) (lf 3260675))) (node (node (lf 10268876933) (lf 8265042150715703230492) (lf 10268876933) (lf 10268876933)) (node (lf 819754100241744018) (lf 963875879145537600) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332287234073) (lf 1130507971080994852) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178801) (lf 936849888569327652) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236557) (lf 864785693569187884) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 1035945568885194828) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 1130525566220091472) (lf 1892455) (lf 1892455)) (node (lf 3244399) (lf 130854232637528) (lf 3244399) (lf 3244399))) (node (node (lf 12013854883) (lf 1080962874132234292) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 1080990361923141722) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141303419117745) (lf 8191210127429340741640) (lf 141303419117745) (lf 141303419117745)) (lf 810731502924365848))) (node (node (node (lf 94568470126724) (lf 8855211860285916020764) (lf 94568470126724) (lf 94568470126724)) (node (lf 130303739125901) (lf 131953610063926) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192777) (lf 1130488178931875862) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293449) (lf 101165136805910) (lf 3293449) (lf 3293449))) (node (node (lf 14429659287) (lf 8265105201110486532124) (lf 14429659287) (lf 14429659287)) (node (lf 846777897163456660) (lf 105560230543424) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 794653) (lf 1130534359494672422) (lf 794653) (lf 794653)) (node (lf 3277119) (lf 999900283486847014) (lf 3277119) (lf 3277119))) (node (node (lf 846764701413228684) (lf 8412724198492798189612) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 175926222913568) (lf 15033172044) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870067985174806694) (lf 5682263782215928414216) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3187075) (lf 1071961172301643838) (lf 3187075) (lf 3187075))) (node (node (lf 12148121765) (lf 125356405981236) (lf 12148121765) (lf 12148121765)) (node (lf 126458200129735) (lf 131956428636256) (lf 126458200129735) (lf 126458200129735)) (node (lf 2056371) (lf 6272568601973985820684) (lf 2056371) (lf 2056371)) (lf 1080947480969297944))))) (node (node (node (node (node (lf 548869) (lf 864774697379168280) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 9150666023434607001652) (lf 15369281669) (lf 15369281669)) (node (lf 57729259987013) (lf 126459138850916) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023543) (lf 720652912099065868) (lf 2023543) (lf 2023543))) (node (node (lf 139271) (lf 7084360458003596869660) (lf 139271) (lf 139271)) (node (lf 6936768500368374268044) (lf 105559156588602) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131956429430984) (lf 1130500273559961622) (lf 131956429430984) (lf 131956429430984)) (node (lf 3260685) (lf 8191210135125922136086) (lf 3260685) (lf 3260685))) (node (node (lf 963870386017198226) (lf 117658213859356) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11437512784544503578662) (lf 8855446067257749012544) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913153249393756520526) (lf 138000118399018) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3440961) (lf 8781505954281794551846) (lf 3440961) (lf 3440961))) (node (node (lf 1564833) (lf 8855464070661142249516) (lf 1564833) (lf 1564833)) (node (lf 141300197744825) (lf 126450951569484) (lf 141300197744825) (lf 141300197744825)) (node (lf 62129454243913) (lf 666607517547266056) (lf 62129454243913) (lf 62129454243913)) (node (lf 94561892663303) (lf 936856481612562500) (lf 94561892663303) (lf 94561892663303)))) (node (node (node (lf 872488965) (lf 1026904284635693080) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 8855301946572114755638) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874249) (lf 1130484879457419272) (lf 57729796874249) (lf 57729796874249)) (node (lf 206716307161192) (lf 999900281742016524) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1543675923) (lf 8486322014807327686684) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 1080981565829988410) (lf 1450033) (lf 1450033)) (node (lf 1720516) (lf 1130507970409906202) (lf 1720516) (lf 1720516)) (node (lf 3277079) (lf 84669375381530) (lf 3277079) (lf 3277079))) (node (node (lf 88520954929301) (lf 125354795368476) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288719513) (lf 1026930672914759752) (lf 106115288719513) (lf 106115288719513)) (node (lf 140752589668512) (lf 138001998348358) (lf 140752589668512) (lf 140752589668512)) (node (lf 3195211) (lf 93465468403754) (lf 3195211) (lf 3195211))) (node (node (lf 10625612834976674545680) (lf 864790088797077556) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 4765294659) (lf 14362034262) (lf 4765294659) (lf 4765294659)) (node (lf 1957999) (lf 720650714149552136) (lf 1957999) (lf 1957999)) (node (lf 6346382606463792283672) (lf 1071971067906162768) (lf 6346382606463792283672) (lf 6346382606463792283672)))) (node (node (node (lf 13221601413) (lf 1080947480969560088) (lf 13221601413) (lf 13221601413)) (node (lf 101166882275464) (lf 963870381855916086) (lf 101166882275464) (lf 101166882275464)) (node (lf 99739700883462732043010058) (lf 1130534357481406472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17249018081) (lf 720657310145576980) (lf 17249018081) (lf 17249018081))) (node (node (lf 29138736029701) (lf 7896071240443822080028) (lf 29138736029701) (lf 29138736029701)) (node (lf 3959857203) (lf 15435874362) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568553951382) (lf 1130512368859136032) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260709) (lf 936836690403262496) (lf 3260709) (lf 3260709))) (node (node (lf 32437539397651) (lf 9150404810258172526636) (lf 32437539397651) (lf 32437539397651)) (node (lf 1414164371814629418) (lf 9150611991234194735176) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603338648727339076) (lf 1130534361507938372) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3318163) (lf 108863999901766) (lf 3318163) (lf 3318163))) (node (node (lf 1008911880453062808) (lf 8265042163909842763828) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 55530236715013) (lf 1026943867054456922) (lf 55530236715013) (lf 55530236715013)) (node (lf 62129856913489) (lf 855785093397463048) (lf 62129856913489) (lf 62129856913489)) (lf 774702703892070424))) (node (node (node (lf 109961364447364) (lf 126454038577176) (lf 109961364447364) (lf 109961364447364)) (node (lf 1417261) (lf 8486529194683838267446) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1130488178797658132) (lf 5302214727) (lf 5302214727)) (node (lf 3350935) (lf 6493992586751244533782) (lf 3350935) (lf 3350935))) (node (node (lf 12147925125) (lf 9150485866255372320796) (lf 12147925125) (lf 12147925125)) (node (lf 169328347742228) (lf 105560230428736) (lf 169328347742228) (lf 169328347742228)) (node (lf 12691900407449987498008) (lf 1130534359360454692) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3375413) (lf 855774095059959844) (lf 3375413) (lf 3375413))) (node (node (lf 18143888187405) (lf 1035922479140929580) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732417495893935570990) (lf 125351037190220) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 65428391780391) (lf 138003608305758) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359091) (lf 891817185730150462) (lf 3359091) (lf 3359091))) (node (node (lf 1351717) (lf 8412679166894570913844) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 16107044954) (lf 56630687948871) (lf 56630687948871)) (node (lf 974947) (lf 882780300735184904) (lf 974947) (lf 974947)) (lf 819738701105381400)))) (node (node (node (node (lf 286739) (lf 8855301930079440338968) (lf 286739) (lf 286739)) (node (lf 125906229436549) (lf 100060658876470) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 131956697071716) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798679) (lf 828753600296828940) (lf 7986798679) (lf 7986798679))) (node (node (lf 9961593105863934033926) (lf 8412526031313100505116) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 8707709974640019669132) (lf 13422362682) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131956429430984) (lf 137998776221718) (lf 131956429430984) (lf 131956429430984)) (node (lf 3244303) (lf 8781541974282720559126) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346069) (lf 85769021243420) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091735) (lf 1026926275271098432) (lf 105015777091735) (lf 105015777091735)) (node (lf 15034212566) (lf 138000118644778) (lf 15034212566) (lf 15034212566)) (node (lf 3195205) (lf 999890383721447462) (lf 3195205) (lf 3195205))) (node (node (lf 1826971) (lf 11543593004) (lf 1826971) (lf 1826971)) (node (lf 106115557171361) (lf 131948912394316) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500738633) (lf 6272568599774962565128) (lf 66527500738633) (lf 66527500738633)) (node (lf 12214255627) (lf 999907975236239430) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 1409392645) (lf 1116976278525280280) (lf 1409392645) (lf 1409392645)) (node (lf 11208532105) (lf 8486403093894271664182) (lf 11208532105) (lf 11208532105)) (node (lf 110514274869385) (lf 1130493675550572552) (lf 110514274869385) (lf 110514274869385)) (node (lf 140754200477880) (lf 891789697939456012) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5570224147) (lf 900805692213379100) (lf 5570224147) (lf 5570224147)) (node (lf 11215908654132681342992) (lf 7114276922) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761367) (lf 1130517866014703642) (lf 1761367) (lf 1761367)) (node (lf 3490073) (lf 855785095008075808) (lf 3490073) (lf 3490073))) (node (node (lf 101715094462601) (lf 1080949679992946716) (lf 101715094462601) (lf 101715094462601)) (node (lf 136901614297241) (lf 1117002666804346952) (lf 136901614297241) (lf 136901614297241)) (node (lf 7181475939) (lf 16845832296) (lf 7181475939) (lf 7181475939)) (node (lf 3260753) (lf 96764003287088) (lf 3260753) (lf 3260753))) (node (node (lf 10625756967207516176400) (lf 1035926877187293236) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 5570650179) (lf 123159664394326) (lf 5570650179) (lf 5570650179)) (node (lf 62129856897103) (lf 6272640657369000624136) (lf 62129856897103) (lf 62129856897103)) (node (lf 7084252369413516525592) (lf 1071978764487688286) (lf 7084252369413516525592) (lf 7084252369413516525592)))) (node (node (node (lf 73735) (lf 8486511163792654336024) (lf 73735) (lf 73735)) (node (lf 58827026571307) (lf 117659958689846) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388921925) (lf 1130491476795719692) (lf 44535388921925) (lf 44535388921925)) (node (lf 17248821441) (lf 7305766418486741418004) (lf 17248821441) (lf 17248821441))) (node (node (lf 10268876947) (lf 8486367050803601473564) (lf 10268876947) (lf 10268876947)) (node (lf 3691405331) (lf 16107044922) (lf 3691405331) (lf 3691405331)) (node (lf 53332287348809) (lf 1130525562998865952) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260711) (lf 828755800930730020) (lf 3260711) (lf 3260711))) (node (node (lf 10404224881745549475850) (lf 94564040261676) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12953559221) (lf 126457259802696) (lf 12953559221) (lf 12953559221)) (node (lf 125909316706469) (lf 138001997692998) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457381) (lf 130854232637514) (lf 3457381) (lf 3457381))) (node (node (lf 2886000675) (lf 109963242962996) (lf 2886000675) (lf 2886000675)) (node (lf 13490495683) (lf 1117015860944044122) (lf 13490495683) (lf 13490495683)) (node (lf 1657386792662138960) (lf 101164197281800) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 810731499703140376))) (node (node (node (lf 614411) (lf 136349643374616) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 125356540198966) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 1130496974890811412) (lf 7449731143) (lf 7449731143)) (node (lf 3514795) (lf 6494019608349008805910) (lf 3514795) (lf 3514795))) (node (node (lf 10256632912558071889926) (lf 1026906483658948636) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103916265447573) (lf 963875879414054976) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376087579) (lf 1130507971215212582) (lf 6376087579) (lf 6376087579)) (node (lf 3359031) (lf 828759099599880230) (lf 3359031) (lf 3359031))) (node (node (lf 88521223397517) (lf 8486466138791496826924) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575607) (lf 136347495645260) (lf 12953575607) (lf 12953575607)) (node (lf 108203214755541699262988326) (lf 6051162634893771505672) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375481) (lf 104459510825022) (lf 3375481) (lf 3375481))) (node (node (lf 10773348923200854310916) (lf 1008905279020679220) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768159698950) (lf 9150612004428334268512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1666396739890462770) (lf 74773770616840) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 8855256894083166552088)))) (node (node (node (node (lf 1204357) (lf 900803494398197784) (lf 1204357) (lf 1204357)) (node (lf 10846928735012479320070) (lf 1035927976698921014) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852101) (lf 9150666050922397696102) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712130775) (lf 765688908372852748) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957261) (lf 819740897981153308) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 125351037075514) (lf 4228259887) (lf 4228259887)) (node (lf 5839151123) (lf 137998776467478) (lf 5839151123) (lf 5839151123)) (node (lf 3178773) (lf 7010483408616565243930) (lf 3178773) (lf 3178773))) (node (node (lf 18143619751945) (lf 8486511165991677591580) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925158) (lf 126456722931776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690018337) (lf 1130511270421233712) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162439) (lf 792726999885283370) (lf 3162439) (lf 3162439))) (node (node (lf 999903581619568790) (lf 819754093328646196) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 141300197630113) (lf 16107044940) (lf 141300197630113) (lf 141300197630113)) (node (lf 58830516477995) (lf 675614716802023432) (lf 58830516477995) (lf 58830516477995)) (node (lf 12885426183) (lf 108858631192646) (lf 12885426183) (lf 12885426183)))) (node (node (node (lf 4630683653) (lf 8486466127796380549144) (lf 4630683653) (lf 4630683653)) (node (lf 12416589989) (lf 100061598548022) (lf 12416589989) (lf 12416589989)) (node (lf 110514207752328) (lf 138001058430984) (lf 110514207752328) (lf 110514207752328)) (node (lf 2105595) (lf 7010438369321756573716) (lf 2105595) (lf 2105595))) (node (node (lf 14161191059) (lf 1008892084880883740) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333661712) (lf 123152416636986) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 52232641372183) (lf 1130534358689366042) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293467) (lf 101165808025632) (lf 3293467) (lf 3293467))) (node (node (lf 101715631349897) (lf 8855247897879028072492) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622745) (lf 9150548940839411433544) (lf 12416622745) (lf 12416622745)) (node (lf 15504023779) (lf 138001460576318) (lf 15504023779) (lf 15504023779)) (node (lf 3178841) (lf 104465953390654) (lf 3178841) (lf 3178841))) (node (node (lf 15100813469) (lf 7896071253637961613364) (lf 15100813469) (lf 15100813469)) (node (lf 15235326147) (lf 1035945569153761366) (lf 15235326147) (lf 15235326147)) (node (lf 13503516619794991923246) (lf 828755799051681800) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 702645110793535512))) (node (node (node (lf 1122313) (lf 123155503644696) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 100062672404534) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 1130500272888872972) (lf 42336231399437) (lf 42336231399437)) (node (lf 3219847) (lf 81370840383508) (lf 3219847) (lf 3219847))) (node (node (lf 86321931657349) (lf 900805692481929244) (lf 86321931657349) (lf 86321931657349)) (node (lf 12148170899) (lf 8412616123096857378880) (lf 12148170899) (lf 12148170899)) (node (lf 48934106505241) (lf 1130496975964553252) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244331) (lf 792723700276658212) (lf 3244331) (lf 3244331))) (node (node (lf 10470252690) (lf 864785691555921964) (lf 10470252690) (lf 10470252690)) (node (lf 12685058205) (lf 117653784674380) (lf 12685058205) (lf 12685058205)) (node (lf 125909249589412) (lf 138003608223818) (lf 125909249589412) (lf 125909249589412)) (node (lf 3391851) (lf 1071971072872398928) (lf 3391851) (lf 3391851))) (node (node (lf 12013838499) (lf 1026919677798481972) (lf 12013838499) (lf 12013838499)) (node (lf 13490495621) (lf 1117018059967332442) (lf 13490495621) (lf 13490495621)) (node (lf 141303419363537) (lf 7231979435594699227144) (lf 141303419363537) (lf 141303419363537)) (lf 810731501850624024))) (node (node (node (lf 81000833945388945089052676) (lf 774704903854850076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460059301) (lf 1080963973644107830) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750395977) (lf 137998642003988) (lf 53331750395977) (lf 53331750395977)) (node (lf 3211529) (lf 792716003695263766) (lf 3211529) (lf 3211529))) (node (node (lf 10256777044238822162438) (lf 1116978477548535836) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 846777897163571348) (lf 117660629778496) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 745549) (lf 137999850078246) (lf 745549) (lf 745549)) (node (lf 3473723) (lf 101166210433062) (lf 3473723) (lf 3473723))) (node (node (lf 103914386137229) (lf 94565114265644) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441187619047604256) (lf 123152416637004) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1071983720075411622) (lf 630578720528236552) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473785) (lf 999903577189843006) (lf 3473785) (lf 3473785))) (node (node (lf 99517413499043) (lf 8855446060660679245876) (lf 99517413499043) (lf 99517413499043)) (node (lf 117661167575234) (lf 1080987063388291168) (lf 117661167575234) (lf 117661167575234)) (node (lf 2023603) (lf 999873891047030792) (lf 2023603) (lf 2023603)) (lf 1026904284635545624)))) (node (node (node (node (lf 1597587) (lf 109961363914776) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 12214288438) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 16107044970) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577650871) (lf 792710507210866700) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288604689) (lf 7896026204447548293148) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 622650) (lf 7449468971) (lf 7449468971)) (node (lf 1728659) (lf 1130494776270176282) (lf 1728659) (lf 1728659)) (node (lf 3326229) (lf 101165405372442) (lf 3326229) (lf 3326229))) (node (node (lf 10330573015638421454868) (lf 123155772080156) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076653868811560468630) (lf 136352327729216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025113761) (lf 1130525564072607792) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293511) (lf 101166479114282) (lf 3293511) (lf 3293511))) (node (node (lf 53328528777241) (lf 819754095341912116) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933595480224) (lf 1035945568885227606) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16175177957) (lf 693629115311538184) (lf 16175177957) (lf 16175177957)) (node (lf 117653784674311) (lf 999913472794427466) (lf 117653784674311) (lf 117653784674311)))) (node (node (node (lf 11074084997) (lf 117657945423896) (lf 11074084997) (lf 11074084997)) (node (lf 828759099600830600) (lf 100062672289846) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 50032947060803) (lf 1130517864806744072) (lf 50032947060803) (lf 50032947060803)) (node (lf 2105533) (lf 7305604288900155785236) (lf 2105533) (lf 2105533))) (node (node (lf 15944596496403) (lf 1080949679992553500) (lf 15944596496403) (lf 15944596496403)) (node (lf 16174817457) (lf 1080989262411497530) (lf 16174817457) (lf 16174817457)) (node (lf 135804653068487) (lf 1130500274231050272) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277089) (lf 855771897110446112) (lf 3277089) (lf 3277089))) (node (node (lf 828746454143238280) (lf 8264961094718503436332) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622809) (lf 9150593976835685220424) (lf 16711622809) (lf 16711622809)) (node (lf 15504007331) (lf 138001460822078) (lf 15504007331) (lf 15504007331)) (node (lf 3178845) (lf 936856486981271620) (lf 3178845) (lf 3178845))) (node (node (lf 106113677893785) (lf 864790091615698996) (lf 106113677893785) (lf 106113677893785)) (node (lf 1613893) (lf 1117010363385987158) (lf 1613893) (lf 1613893)) (node (lf 1966319) (lf 765686710423339016) (lf 1966319) (lf 1966319)) (lf 702645111867277336))) (node (node (node (lf 9740205143286557491204) (lf 9150611964845915668504) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11544125602) (lf 8486511180285328752694) (lf 11544125602) (lf 11544125602)) (node (lf 5167947789) (lf 137998105133068) (lf 5167947789) (lf 5167947789)) (node (lf 3285391) (lf 828750302432985110) (lf 3285391) (lf 3285391))) (node (node (lf 12147957909) (lf 8412616103305648078876) (lf 12147957909) (lf 12147957909)) (node (lf 1482805) (lf 105559156686912) (lf 1482805) (lf 1482805)) (node (lf 66526963769369) (lf 1130512369127571492) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211569) (lf 101166076330020) (lf 3211569) (lf 3211569))) (node (node (lf 2214830107) (lf 105564659515436) (lf 2214830107) (lf 2214830107)) (node (lf 35738356244535) (lf 117654858416204) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731273482279) (lf 138002668781648) (lf 57731273482279) (lf 57731273482279)) (node (lf 3285391) (lf 1071978769453793374) (lf 3285391) (lf 3285391))) (node (node (lf 15235080355) (lf 1116991671688069172) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 1117019159478976602) (lf 1630279) (lf 1630279)) (node (lf 1153054011731837136) (lf 855758702970912776) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 8855247886883911794712))) (node (node (node (lf 10470137988) (lf 9150359765465805717532) (lf 10470137988) (lf 10470137988)) (node (lf 97318390243469) (lf 136351656640566) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553310987325458780586000) (lf 1130491477466808342) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326217) (lf 101165136936982) (lf 3326217) (lf 3326217))) (node (node (lf 118209782161559) (lf 8412679153700431380508) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 1080969471202115648) (lf 1499191) (lf 1499191)) (node (lf 630813) (lf 1130500274902138922) (lf 630813) (lf 630813)) (node (lf 3309887) (lf 101166210678822) (lf 3309887) (lf 3309887))) (node (node (lf 846763051944411276) (lf 9150593961442522431532) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421881) (lf 1035953265466703948) (lf 106115691421881) (lf 106115691421881)) (node (lf 62129454243941) (lf 828743704423596040) (lf 62129454243941) (lf 62129454243941)) (node (lf 3219847) (lf 7674737355146901635140) (lf 3219847) (lf 3219847))) (node (node (lf 11611185285) (lf 8855473082258443518004) (lf 11611185285) (lf 11611185285)) (node (lf 126458200121538) (lf 136354475212896) (lf 126458200121538) (lf 126458200121538)) (node (lf 1859795) (lf 6493929530858903093260) (lf 1859795) (lf 1859795)) (lf 10201022488))))))
set_option maxRecDepth 524288 in
private def p32307 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23a845c6830efe1b7a043c087045a021c84186f10c7618dc0ca8191031a061c1d1837105fe08bc644908b1a25428e84f808ea11742548454ff19fe2023a850c76d0d49427e352909d8eda1a3a845cc3700a20a6404d8cc1194a422c08880ad1fe31a447f880eea1371a4c15990998cc61b92369c00707d5002e14c82af20961b7400580510ca632143698257212f1654647509580d601b46505091a122336a849c173207d42461348d00a11f1df435040878c7618e484182890de206540c8818d030e421c036829f010e33646408c9d1972338c04f8471211a197c0888cdb046a30ba846c15902b601f40218c6a810f1bc48419087053e01b40c38191032a021c65f8c871a3e11c4844908d1869197e028865ea11b08d4689508980a200ac04c8111208b01644bbc08f208a19d2043c6f12106421c0e6829f00da061c0c68191032a18ec31c828904d2021c844830d06e20dcc15786dd0ca61b4c12b8595191e014443b4087810e027c4bb8cc8a1173224696805108e2023a844cc8900a225dc6945087830e06340c8819519fe32846428d0d197a0a64035805108e2027c047868b0ca61b746808299061a0dc41b982b5210317246874977853e01b4235859512ee095c36a86570d1a023c04f8c9b09e6333a82cc289010121de14f806d1a3633846648d5704d2027c238904a8de318ec31c88770de2416484090858512420e0ed8264a103416483e8d30a0ff10b41ee507d870641c61868370a0b333f483e8d2320fe21dc83882751a220a6c0368053032a35a481e808f0d1e196c366904d05fe416283fd07d1a46061c6698099188e064483f9059a0b20dc283fc5fd0be208f418d507d8de2339c67e81cb10ee099c0c68cb700d641f483d809f030e334a83ed03d032a35a283dc29500a6023c825868f06e6196c1b886cd05fe085a378d07110ee099c13c827f1a22348c0368293032a06440c38d691932334c81e8051013e023c347865b0d9a1bc467e904b209a41e61b982ff06e11bc6838887704f23444036827f1a460a4c0ca8d69207a064464c8051030e334c04f808f0d16194c36e8267055e0dcc3788370a09f412c81e904ea0ef1df43645075864a0e8a838cc6310ee41bc0c38cd3012601a431d863920e234441478195032206346b48c99196e057483b811120e941de028903d08ea023c14d822b19f941d611c8c46a0e71dfc359507198c621dc837818719a6024c034826704e6339c018818d196e057403a86810ca61ac40ca81911ad232646ad80ad09e60542837c63b0c7241b6146906b852241a60ea8264a0cf1df438b487790ee34c2832c6b9035111d6056805108e921de1308d11030e334c43b8d2307060dc417f830f061a326467e8051039e0a6c11b823d042e339c62386c9005602640888d478ca619d402c487784c2344443b826919ce09ac631804519a608ec6238d4702b201f26a3c04f013e0a4c0368195032206346b48c99196e40f4088865f815a023c23ac68b0d1a1a3c32986570cb61ae435986a50352054428280f087c7027c02981a70d721af435f86530cb6197c34586c90cf21b8c047821900c2016415a855d07c611d40168d511ac23f7c6a35063842e4186353875f0d9d417e07780590d421df433a505d8d76416e3bf869890ef06540c681871ad221dc6ad5059870634c282bc03b010141562798d5a8eaf1e043ab50538da2414604786630d25413e0c48d68a09b073c10b504b855e412604790478dba41163be868a90ef32dc6698c7b0c7613cc43b904382fa41060bd8043010131ee0ac815b02ba31ec631903f808601f281ec4691ab51d8e196862e8cdb19b43b1503b87aa129a81cc20520111bc61868d308ce3170c2f041df8ce21bc20eec1dd03be181281bc0ff0635404e80986f2a06b0b1c819c62920630b8c817c771205b1e04374466b8ee619ac3838378a05702f417143298c3219241948630a0531914316502783b2008a339c6730e05409624d902381ca12a2810c6730e060dea80fc7030ddf1e0c377501d81b605ea80dc49b2033036c2545017858a0b8a80ac06508712596076830890f325f427d89648ed713f443c46af8ed617ba337c66f0d5d404e3c1876ea023070c29547358f061cd2807c61309a603b425c500d8c8e18b2805c2ed016a03a2804c331200f0d3c17a5005816203a25c0cb812007400c2bf858b1715400e5ca858117112e065c18b810b0a2dfa6f4cde91be210346f550018c8e18d26f4cff91be610446f44fff85623ff6364877d0db91be63be86f89ff70d443214ff98846102c6f64ff787f2186c1fb4ff58262019a7f9c71d1fe31d7c35341d983ae07643024fef8c5a185430b83fe9fdb192431a4feb8c2a18ca7f4c1891fc91d063be8740899717c42638aa4898b132c2fa84c49fcf1484321451d8a3a190a7f2cc3d09e6310a7f1c2050ab53f8626384c50c363f7e2168fdd87660fe27edc43107f13f6621980669faf10c41fb4fd5841e07ec0114fd386b2190a7e8c3530c853f3e0ed825c9f9b189c2a48fcb8ee21d363c0874c9f93180c2fa832b044a0c6a7e3c6030bea062c0c683189f8b182c26c86289f87191c7e0c32f0c613efe30686289f7b127424f80229f7716ac2d6808e9f730aac2e94fb785960d7c1a34fb583b608a2516c4d109aa28b27d9c47908fa2dea7d8c3e50855) (ReplayFast.packedGroup 6 0x9b41358cdd04563452064d10118e603240ac8157002e01f2881c0270052316c6399101816605c40ab50ff809e01b40c68191032a061c63e8cb31936026408880ef0d4e1d7c348808f21fb11a4656499f864a0cc44cf50fb8d321dfc33b50f9994216546564fe59fca30aa87bc5e50b7d0ade15b82a70c7618dc87b90e306e143de15b90c90bfa17c487ac191063543ce2fc85f121e315e42e150ef85260a5467450e9854e091a864c2a7055a18ec31b90c921c7061c1d150c986e208942e142b784c20a9c86482ad030e06440c681950b8616fc84a85c521c608d411285710ace0dc41b982b70dc21db433c90ef190a30a464a8293009e43a482450ef8ace01448758cbd199e331c149846d209143ae02890ed052641248748d4d188643ac6b350ed80a230cc6878d0521d7044420a8060a1d311b4872c4691a91438e6418ce9197633e40288293013e4124633c46919e531268718c671892056c6264c6782ce057463350e398d2326c0b08c4ea19341ec86450e1813e313a864d0e31fea061c10982610bf217c487080950146027c2e18c4f199643242bc4c6b98d6042c64050e39fea061c130856721c30a5402981950b7e17140c6909521c2412468384691a19438614a80530b8616fc2ae85c51ffe198a7fac2a70559350e6a18ff518a9437e08880589a8709bc1358cd698271af4564c76d0cf1195e0298ac88ca701ac32b4313815a195a156c087055a33cc0c8808721be0ab40c886f10626021c31c86370bf217c483d8653047617842ba8c8f187a35642e4856310ca04440c38cc88cd31e0c3794653855a0c4c04386f10c7218dc2fc85f10bc215d467085f90c721554121907b1826072c029829921b6356433482190b921b2432986dd030e0ac404f8cc89827356433485c90ac6264c601906f0a8a00ec6a1842f00cd19a613382690cb709846834657831a327a2b3c09f013630b2156c313010e1bc433490e1182616542b3809f055a0e1432d42ad8ace19a460981cf0de21654029806f06260a6431c863706e20bfc82686cb0cae1b5412b82a9055a178458c45678de2304c2ca90e521c219a4235806f0ace0c4a83dc33b06560dc232dc6390c6e17e42f885e10aea438c6684567839e014c14c907b011e09a4347865b0d9a198c82685670ac60bfc1808371067a0cc45028c2105c2439e817862698274394870866900a61bc4235806f06260a64609826121ce061c65e808f0d1e196c36690e9186608ec6878cd70ac6072c10c50e980a6023c347865b0d9a1a2c3298675022201640028d0f0ac60862873c26101360254619905718a9304e870866900a61bc4235806f06260a6431d863904ce304c144823b1a1e30cc2e4809b2091304e13386690de211ac0378313010e18e431b85f90be209940c381c920f6027c2f0857519a217242b18bdd182611045c450e58cd21bc4235806f03220c4c04390e5190a0984132818704ce072463f809f20f543962ca86390c6e17e42f885e10aea325c871c5c90ac6304a870c0870322437e0c390aca1bb12cc5d0503182b205427fac26918a1307601e8ff48cd3021c3348cec959300a402c46698de2021c189819121ba33a42ca835d21be32ec1c28371065a0c843344a03a062189a334c6390c6e17e42f885e10aea33ec2e48c13159230745018b1d0b020b1c1bd8c090e0a155433481e70dd20b8286fc6f1010e0c4c0c890dd19d21654641805108d601bc14c86390c6e027c047868b0ca61b742f08cfb0b92412415a826906e633541b8823b065630c40888868a1bb320c028846b00de0a641308267030e32ec04f90490b9233ea86dccf30ad2352286cc77f0d05412682482b0a1af33c42b08cfaa1ab15a42b18d4ea1a7027c0c48cbaa1a33f7c25350cf877e129a866c04500f9432e0368053039e198c12b86cb0efe1b52864c03b0862019a84ed09d0d99431e0e183a2a18b014c33150c3808a0202860c15d011e01dc85fc68b0efa1a0285ec03b00f904b631d90bb00ce04b4094817aa17718ec01d803d02fd42e6235846f1a91199e390808f0cce1a5285bc68f011d42d6047868b0d1e194c32d86750e361b4e369805ca167023c1f5868f21631db438d471f8da21d1c38f50afa1320ac2843c05300aa33c268ec1c904c9198e0e7821886270644643908706261bc4186808719d60a8c2fc85f1032a061c68f8cbf0142026468e8c35215a08ec2ba8d210ac6198a856c63b0c6e17f42f8831b07460dc2331c03b00a618ec31c8cd90396086436886630e3e42b4010826520b142b67ed8d1b1a320fbe1d684b707dd421e378830d010e33ac1518053031a328c035808f0d1e196c3668d210ac608640e481cf04ca33fa189c6f1061a021c67582a300a641bc62b826119fe0c4c0e782a300a61a3c32d86cd043221de2b18d20862701a40c3808f012632fa186c46b1a3502362ca83ad09e61132043c6f1210e021c0c3863b0c6e02341d1837106260654689829f00da316413580951a5a32242388051011e1a2c32986dd05621724697408d853e01b48378261045a0c3411a837106e606540c8808d10ee002c6278c4b18a242246124877997e336461a9089190d002e036826b012a002a046c08d08d621da843c08720de098484386f0a1571a9407750a988e2062468650a7815a063465050a580b2000c077509ba136)) (q (ReplayFast.packedGroup 6 0x1df433a910118ca00a408b8058a28b01b40348c85228744c4625514188d2323a045c183031a013c18191031986026408880590cea19dc3be877f0d161a0c89e808b052a0a6c68a8d0304c244c4132826718b6007403a913f82b2055a89ec18d0306330c04c818f1a7a013c69b806f08d2023a89dcd150606321a89cc0ad00da0d0c181814f223a428435a46d98d2609543a386d8a0d333648348cfea26f0c3c8105135a26a32da139c1d504e544d61a18d108e231db438851338d2a0fb4390c7010e4144c613a8260a17f42fc047512f8d1a023a896c099030632ea895c0a9014e327c0c58c82a25333fc1a18d14a24f1c1c1be512582b205748878c5884e709cc1315113821a444a882cc13034d33368828ccca2470d0c0a75121809e024403a805b223f2b24342511d815a03ba88dc06d04a94466349808f222f11a466446f58f021bd288ac04f0132069c07790a10d79444e08b8c7ea2231d1c344510f84fe4332886c1c50a551c1e3b98706a2171b6400a91098e8e1982883c75f0d2144168828c7f023a30a2882c115022630b2666cc93199a044462041278c7618dc0958127073943ee2ec85bea0430e0c1b846f3a0421bca3b9c7750ee5262e349808e8e07329c0c58c8a8d2f042c1714673858e0b8a064c0c90ce61c0c4c5818b0d2e345464580510306330c04f818f1a7a43ec681908319de0a5469b806f08d241242e285bf219343246a050fb813e01b414990fb1a8216fc2e185c50aba4124865846d19de15c469a50fb88e20a4c036809f209243262e48d3e9fff08b46924b1984ca340a34bc18b0c7618dc34b8b19221229e258cc63b0bfa17c431c831f0632420c1168289131d1a5e31d85fd0be218e44c78943063e0c64841869692870dcc4a18acc933f0b8c05e84a893171c0c6538673019218ec31b8b19193e262c1cd839f064a267a58cd0830c7618e44c78289045a329253cc9431511267e0c28c7d060629ea4c6c053209a085c68e8ca093171c0c4c6898b030a326a4c6cc9f194e17f42f88c7d063e0c0c4a18a18931719cc6518703194e0dd458d47038ce60324156818d19461c0c64f8053052a262c1b885c305fe061c2ae85bf193608742e2809f1ffd262e33980c9031a328c3818373193e0a540298187032a326c659809f195a01bc234904a8e070adc31d86392106432434bc22d051119ce06486730bfa17e42f88639131e0aec15c8c1f06e206340c886970e060c6a339cacd0bfa17e42f886390ce6329c4c782bb0572250c60f8697062e1c0e1158225196a155460a857f18151a5e2fc8639046e0cb465a85551842162c6054673959a17f42f8818b0d2e08c418f86730e06250e53d835f163519ce2fc8697046e18e42aa818b0bfa17c4118831f0c6e34fc4c58673128629a415d8a770b1618b453c4673959a0a9c16586730691262e2fc82370c7215544c582310be2257458782bb163215fc1a58b148ce70de433986f293170ae419e82bf131626142c5898c8d2f062c34b87038572263a34bcb1b0bfa17c418c8acd1a4a0d7c53d434b8b7e15d2064c0c915990b4681782e0849b070c1cf40c98192063465280c904ce098483d81870322063464d8c7d19424414615811110d50326064834b05a21bcc3c18703049a345434b823719ba0de44cf469786963492126c0c90696329c0c58c8b04ce0984681824d05a21bcc3c186e704d209ac62d910118e6029c34b87dd858e0b82064c34b05a21bcc3c186e704ce0b2c3ee818d04c2340c12680c919de3396692822d046233741348d148193063413382611a0601b40c58c8b1a4a03241348d15047a30e40c781831a7a330c8448a0588d234da4dfcd3708d63502064cd2504ce3374170823b046e30e468a80c918b609ac681865783aa098a064c09b2206062c645910118e6029c086865721f603223eec2cb05fe0d2c16886f30f061b9c1338ca704c20dc46508191030e31f464d8ca520f60cc41c19105194630ac134811105c21f721a5c267137e0d2c1af8b1b144a0d7413385fd221a402450282610bf218e48838cd6869726fc1ae834a85a30b441ae89bf069a0b2c1a5cce503160d2a672c267144b098465049bf99ca443c885499f8bf218e42aa89bf144a29a40f5899e937f0c9419089bf03d62c3a885c5f90c7229ec8888c9d22260c8488551138c7617f42fc863905ea442a888cca504ce4442887cce504ce0d7c58d910f194a444611b8ca304d6430c626510f8bfa17e431c8c9d2012442e502910783d615546054ce586ba18ec2fe85f90c6e18e4885835f163644348048a05220e0cf46108183073e0afc60f8555181607ac2c58ce4a20f18ec31b9106a21b18ec31b91070c7618dc11b9108a217062c1ae834aa213060c1cf510783060e7287fc42f094d0d2e2fe85f90be218e453d8319063e0cb4190822d044a30845028555182a182460581eb0a5a16047e642d186920d2c16882cb058e093434b5093a1260e8a34bd0ff0d2e06346158ca5220b08f411d8ca304d2327234bc267194e30e40c58c8b220a316c85e910102de31cc661810b0316322c8808c7300a203bc35086a70efa1d7c34b86cf0192413401a8cef045e3372882c26d04d6337411c8d14a1ff43fc65391050306330a882c18b191602640889103009e099c02c86750cee1df43bf86c90d32413467780c918b6) (ReplayFast.packedGroup 6 0x44404c800d0f1e0a5414d8ca32262328207ac00d02b2044404c80eb009e327c03580ad223a1a9c352875f0eda1a4435a814f02a233cc03585fd0be213cc67c8195063e33bc4a183610886023a006c5fd0be2062c0c6818f030600343c5824f04a60c7c8968cef19f232ec88c915919d209841328267003a055c0ac8cf300de31941ba8a5b19d603d4898875f18a61a1c03a4c658222446489681a7222a1afc895875f18da1a1c880807518a5094e8418c6518d2437c1294c6980da01bc683425398ca420c127878b0306063c0c6818b009e094c6818cbd0132044466b808f0d1e31a43b680032155335e8418cbd0be218dc2fd82a5052e344467f85c30b7e17642b885291a1213346828519096e2eba634c78b0306420c65e81110132351a129c78b030606340c5804f19ae094c88981111982330c8448c69053a009c059808f02ae1a2c0ac877d0d0201d41358d3084a7335c127878b031a013c1298003220603bc14e90a299af060c02b80990ace335c65f42538306015c129914f031a094c551804f20892a8e14e82931a29094e632878b028a03240c1818f031a062c02785f10c6e17ec66b8d47011e0a7414f8253198635042e185bf0bb215c42948d39099a34d428c84b71545351e0278d46a113313c8808c6899af05140648183013202746658cd719913196841824f0f16060c0c7818d009e34f46678d0d013201b414e9089011e1a2c347877d0eda1ae43528c6506ea34b41188d1ea113063c8b0424f8f1600340c1818f031a093c67c8d3d199e420c6868d2d00da0a741168ce3211245866ab915f88ce11ac6a68d6922bb15c42e1515b9ad21a0e2ca8d56849f1e2c0068183031a013c127912d19de32ec0888c6722324564674826104ca099c00e815702b233cc037915b0efe1a0c03a8c53226233ac1ba82972095456e34686bb011e0d8c0d35159801a4464633878b030632ec088818d19de44b4027806d053a411288cc0270052314c8808c6ca1d7013c016842100b5093e12790df88d211c4236903d0b8615c46a4424f8f16060c0c6804f22321c5c3be8675049e00ac87590df198543ae127802b22321c5c3be867521061e2c0c1804f21d632f486fc09921bd44f61528d10a1d7446438d876d0d1e060c027805700da0a748ad808f0132159c698c231197d335e2ca90fb19a5093e88c871b0eda1a3c0c1818d009e093c1168cd719ba32e4036829d22b1093e88c871b0eda1a3c8418183031a3404127806d22b63372127c18d0f16420c68091190e361db434787170efa19d417f81450192060c0c7805703a608a41158d2900de165469885bf0ae217148ad8cc3227a345404c824f21d5456e027829d1982456604c808ea2af420c31b86390b8a17842b88d051a32331c69a829d0136451e1ba82b4a23344648a38ce1045a34a266bd0831a0208b466b5147831a446469b90831a0e01b488c878b03060a748448cc8a233420c3c581450192060c0c6806f223216546818cbd054a34041169145a112335a88cc2ff0f16013c88c91450aba0fbc698857119be08b46934d3199ce08b469851458452170c0e98ce6a23301bc841878b030606348a285c300de420c027855d07de15c469a8cc7223234128a2cd4119a6344488cc29d21111e2e00681450192060c0c7818d0316013c6418c7f19163254841809922823214036829d011e1a2c347877d0eda19d438d8c8f0b2a3264369c04f0b8615c42ae8c8d192e1054369408b8a32120a006c183031e06340c5804f0116003463f8c8b192a026415091410f164514047868f0eda1b3468ed04d042e3474642478b831606340068c8b0542060c63f8099011617f42f88213063e0514064804f0c7618dc1cf8c8706ea1e2c8a3400d8306015c0069119229f02642b38cbea233022c0c1818f0316013c8a782a10f1e444c0888c69199e4404627806922aa1b443a39118a2ab413410b905f9a3a32f23c7c04f214a1d1c3688217001e001482f400d8116060c0c7804f229e0a843c7800d199e044485287470da2413410b91539a3a3432852c04f0cfa1aa4852478fa29e0a840458183009e02640488c4f220244c46348cbd021a029c826906101dd00368a782a10116013c3c7875f0d221b3c10b821d001a157404785c322a311c481e478fa29e0a84045818b031a17f42f88213063e05140648183009e454407a878f22a60aec2df8a7d19a616a47dd909da13a08728a9ca1f04c225241288cbca2a3022c0c5818d0bfa17c4109831f14b5453e045818b031a17f42f88213063e060c0c7804f2206330c69e80990222016433d875f14b603d635f86a7009e044407780f5014a14140ab815903514536047836b0d2245263af86fca27f32f41398cb898cb013c08880ef034e029489f408b811605140648183031a062c027863b0c6e31fc6458099054231941cf913b06ea1e648a3c18b030631fc0c68c8b06ea063c64a91412096099c1308c8504a22a2a632c18b031e32548a0818d19160a840c18c7f01320514064804f228a023c345877d0d02451c62580272292444c63280b302ae056403b807504ce09846478c8508a616548a5cc9121f632628a4c18b228e312c013818f192a45040c68c8b0542060c63f8099009e45148224d479a8e1a2a8a3c18b031e32548a0818d19160a840c18c7f0132013c8a2808f0d16))) (q (q (ReplayFast.packedGroup 6 0x287c0a588ad036e29942828313898e293a07ac00101d600342fe85f1193e32ec0c38189063e33bc67c80f506260f8652d835f156503d60008cbb031233e4633818719de003464f806b009e03d467e85bf0b8a0f84674826104ce33cc2798b01057a33ac04d829721350f860008cbb031233e40c38cef001a327c1a183e106262a1a1f0c0011976061c677829d01ea33f42df85c5031233e463381b507c233ac1f1c39319d90f860068c9f00d6013c04d909b04ce09ac1348c53219a335207ac0011976062467c818719de003464f80f519d20d0c559831389e633ca07ac0011976062467c818719de0a94633800d193e01ac027826104ce33cc2798b0119da0e4c675809b2095000607a83e100020f8c18982ff204233b2189c3e301ea0f84000819519f2319c1898653001a327c0888099009e447488a86a10d4e05743be875f18a61ae43489131035e023c6748519053e33d487d8cfc87c70f840ca80f5000233e4189811101320664075804f215a33ec10d8061085233da10dc6750cf21df43b686a10d7a03c463681ae800306540888099009e11d4512821b0d7a1afc3b6875f0cf21a9436686910dc60164088804f000603c425781110132013c0308401000241a468f829b0cc612dc2ae83fd1a31000601380050002009404c804f052a449415a808f043205642e285af0b7e0f8a10dc4750222026402781a702b2086c35086a70efa1d7c33a86dd0d221b3c02c8025000200140138d2b224b0a5415782b5011e086413385c50b5e01f42df8c629a5701fc62b421b813204440d38159035e289431b821b05fe0dc431d819908ea0e8c0ca800d009e34ac056815d01e231b46308ce32147011403f4d2b9966145c6584a258c6e086c17f83710c76066423a83a302220264006804f18d219d433c877d0eda1a8435e86e1035e069c6958ca3052a0abc1338269144934ae0ac8195015a056c0ae80f118da347c6308c79052a0abc133903e98db141483d884a88eb086c17f819502220264006804f2042329469680ad08ea336c63486750efa1a8407884b31a5511d60068ca500d6044404c804f04e6449468084750536023c2348d2898d3013c63443e181ea044404c800d009e0f846368c652146329c68a80ad223a4454350815902ba1df48528c5b0cea016c887802b19b9428e1f08c6d02220264150878e98db0f840cc80eb001a065c07a81110132013c64f8cef015a447485191150d4a314c0ac815b0eda31b437d903f229e33a4889c29d06860d9a1f0c19901d600340cb80f50222026402783e1193e33bc03580ad2146314c889815902b631b481f8267229e33a414e834322b2443c66a802b039a33dc12a86d70daa1db43bf86790d4a1aec02d80f1099e06ba8acc00d193e33bc67483430c7618dc1cf8a8aa29f099c027913104f233ac66a829700560abc02c912d95921b82889d0a318a6003464f80f50222026402781a70f161afc1b283430ebe33a437182612262099c1578ceaa147003464f806b01ea044404c804f02ba069c3c586bf06861d7c674868704c2099c01380748f1702b403586b5029d0f860cc800d02220264027863b0c6e0c0c6538d25163201ac056878b02b205f485181a7073e1af435f91310eda1d7c68186590cf21a94348829b01e2023c257911300b6005420083e1074a0fdc69a5113805608dc66e478b8606444a07ac37301ea0bfc1b8878b0606428c889512b801a329c056819901d6065c0888099009e18dc02d86750efa1a8407884af0a56143a889d0a5001a329c056819901d6065c0888099009e446402d86750efa1a8407884af0a1e14448895119804a009c03f8c5aa22700346538099009e016c33c876d0d7a440c0d44b198392073c58c50a58802444c69c90a51a66107c69d5113884a34ea852c00d194e02b40888099009e429407886a10efa1ae488181a90a221222881c15b02ba31cc1278c5aa14b12bc69d84b5215634d2851c00d05fe0dc41818ca7015a044404c804f02b242940d486bd0eda19e435290a301e210042578d3b096a107c69a8d3321570ecc1fb50a58332003417f83710606329c05680eb032e044402785110a1e12bc07886a10efa19d48518d3b0802144428d84891a71428e08890458132407602780608d6b1ad4359876d0efe1a9435d80f11a8f06a4698c4af0a22143a3c5c37301ea0bfc1b881110332003431d8cef06be1ffc80e800d193e23040ad815d18da314c127c04300fd03d6088809901d6003402780f50436327c035911d0d421a9c3be875f0cea1a44127808f0f163354634c02b00b11e2e04c804f00b200940138c53221e01f4675827921dd0d860138c68849f17f42f88c6719f2065418f8cef14b6250c2218cf28437044404c800d18ca093c651821b193a09cc1b08ca08437044404c800d009e072c3c790a505461d1c65b86d10435093e632824f02220264027911d0d421df433a878b18ae009c02c4c658222026414a878e8f17013c088911d0d4e1d7c36786a10efa19d404c878b0f1e016415180050056319410dc21b19af15742e14c6982ba01d2632cd1104e6339a3c5c11101320d8614d878e84a7170c69140f581ea18ec0cc800d02fa093e0278111049e4474350877d0cea1a9c3af86cf02220264027878f00b20a5414d82a3000a00ac834821b226215742e18d10849f) (ReplayFast.packedGroup 6 0x332427983e09a3b15742388d371a6a340c279826500420ffc257850a99ef29e41ba879907c129e60358471160233dc3ccc4f31a351bee31b863b060a06440c2839f08e2003464f8ca71936328c650837504ca1e640e48cf681eb18dc31d8305032206141b0839f08e2003403680f5193e329c64d8ca3039e0dd467b436188e21a2400683610192327c87c800d009e09948988021039231340348027011e16bc345855d0ad21df465583778cea0dda1b0c4710d120c140c2804f00d6023c345868f0d221df43b6875f0cea1b343a280f506c232ec6648cbd227e13cc1328c690a1600748aa8109095e0bfc083436188e21a24027806b011e03d4348875f0e8a1a2c3be86750d021bec2798d0704c244c4133836118bd1bee3448305030a142428b86fb1a1526362ba83fc8df7003431d913104e605f4489819f02ba31a4628451389e6144c28444ef9a0e13cc5f040f588e21a24027806b011e1a343bf87270d660c140c2819100d611c418984ef1a6e13cc2ca80f489df0d0c2778ab286270c4c66146a18b2a2aba344c305030a0644005800d0132026c0488c9b1986333c6698cbf189e44c465e831399920d0c2ca84f3155d0c160058001001a013c63e8c83192a01ac18291410626321413280210d12326415186a10b5e026c0489143190d1a862f885fb0aba15a464684c707fd1a26000800d18fa002c64a8313190a320c1309141060a01ac02785c30b7e15741b385af052a0aec64345afa0a60862189c001001632548a08c83060a003463e806b009e0a6c1898c990b8616fc2ae82190da21d1c349808f06cf026c04e8c870bb23242189c001001632540068c7d191e13cc2ca8be481eb1134008815f02a1002e000819319060c140068c7d00d6065464582a1031231fc04c85fd0be20c7c027800b06ea250c1f08c8701ea32642e185bf0aba176410c8c910da21d1c647869308c2023a07ac305001a31f403582a10132013c07a86d10e8e1a4c0478443191d03d615082190ac6325a005c0010326320c182800d18fa01ac0ca8c8b0542062463f80990bfa17c418f804f001608642ae83130b86321c64c8c8f08d6023c345868d0efa1dfc34086d501ea32141a1859504b50c4e182800d18fa01ac63f80991916013c31d8637054e0e7c53c8a25193216c467b43058392073c1328c848017013c0008193032a322c0068c7d1906062463f8099001601ac15085fd0be20c7c31d86370da21b243a3877d0d261b74182913b073e0ad453c85c51f7616fc64c4305832600040068c7d1906065464582a10da21d1c366876d0df61a2407a8c8506860da207ac00d032631f4035818918fe0264130913104ce0d84625400b80d60a8468e86d10d921b343a3877d0eda1a4c36e86fb011e0d9c1a18c8504c2099c1578c8f190e11ac230914a800317f42f880eb000203d4182800b06ba0c7c2d78303131a0a841ae80eb001a013c35081970626072c1d782169a5711ac66445af800203d4182800b060603ac2fe85f106ba0c7c4c682a1009e026c3c785af0d4234ac6b446a186061a844c64d2b80d60a846958d0d143f0d0c50f4d2b84c2099c8258c6d88d6355a2d7c04f05420c0c04d878f131a01ac00685af143e31b4238914c98db413c89a826704c11e3e2e185bf0aba17143c7821c931b0a84006898d075f1b343b686fb06d50c4e50f834320d20c4c1c98a28862734041398cda801700341898ca70002330c07a8b1901d60ec43718305009e31b4692800b075e3504695913b01362892695c5bf1a6e13cc5438afd057609844ad82511a050ebe0068ca700d62c64075804f054611c467b913b075e086436887470d26023c0488d3718b613cc8988afd0b2a340a67bc2a3009e026c047868b0d1e1df43b686dd0d9a0ad410c85a91635002e0068ca700d62c6402781b5072644ec04d8295144a3504238904b04ce0984681800b04d2316c8668cdc944b0a542e185bf0aba171410c878f9ffa0ad2189c001060a03d4006818719362894189829505360a8c65f8cbd19a6098415e85be8627013c6608383197e026c1898cd30b8616fc2ae85c5056a1b843b686cd0432198c82f46b784ca32f2189c5a705590c16000800d06260ec41828ca7030e326a1d8c189032a330a182c0eb00020c4c371837301ea28946368305052a0a6c151878f22750dde1fc840100b90c16636830506022c64056804f0762086436887471a6e11a42798376876315742e18d41075f158c69f437780d6013c34986610d6e023c0a8809b02b244641bb80150e0a0ebc1d887698f021da42f74c6d9632013c63682170da21d1c354911d022a34ea636c29505360a8c68a878f9a061e3c6a04a2581ea00040c3837105fe16bc14a829b054632fc65e8cd30f1f098415d85be8b5f013c07580570b5d1b8e69e8187199d0c4e07a800101d6003431d85fd0be218e41ae82a106060c7c52d831308ea1a840cb86e31a3e026c3c7810d18f2287c1a1814b1a1a22b4132826102e6075414846e38606287c03582a1009e0d0c0a58d0d04ca098489881c904ce318410b8091004e01d488886d08d430c0c15080eb009e015c0c485af999a16bc88e465384ce09522d7c6a70ebe1b3c8aa44759966062464d4313860611d40068313096632c2189c50301d617c42fd831288eb0d74075800d0a06065c52d85f10bf6)) (q (ReplayFast.packedGroup 6 0x44ca333c00b07621b4c00085c30ae215740069083212a013c0c2818719160c1469f8d351a7a105425b846d0cce0fb2238c46b08e11b4e0009083010e0c14005800d212a013c369894b196e334c89a8185031232646b480ad207a023c346877f0d6641540aa494b809e0034000800b010e420c18286d3163a33942ca847119ee32b2238cd2b08e2252a67bc3431566002c006800121064254027808f0d1a1dfc3598cf7030a323c7ddc0ad09f2053a67bd0830c7618e4660822d19720a24134895499cb425465e8ca1215206140c4808f190a343434686910efe1d7c35987451a0e31b605684f302a213f42844b1d81922c7465e81891a1a2f94633c4f31a0d2c761a18acc929706246ab46e189e22aba369d083212a0ec46618ca71a82340c69e8185140a322c04780ad0d1a1dfc35987271a6e16542798151089713fc22546898002420c681800d212a073412b867d8b2a34da005c001001616fc043867d0d120dd48644689801600042df80870c6e18ec0cc839f0cfa1a248418305001a425402786e10da644d45438a892096110c6ad46d3801a00048419095009e1b4a370c00d0002420c84a804f1a821b4e82585ab16351a262df90c905562c6c1558a8b0b7e00340009083226a0944840467d8c6e18ec0cc8001001616fc043839f0cfa2c74841837519ca340a33ec0012106002c2df8087060a18dc31d8199073e2c741ba8d410cfa11ac69b467d801a00048419095009e4122005c6370c72002c2f042b3a17235442338d5a81eb34f40c98c8a801703d400680012106425402785c30ae20acc133867d052609a413586d3001606546b386890cea355c3be915f0dbf1a2c04746d380021b4c0c98ce3045a34b2005c2b30cfa09ac13380010b8615c42e2800d2106425402786df0d12353c00584671ab11b7e33e82930002170c2e28199001a420c84a804f0cea19e43be876d0d161b840479157228e119c69b46d3822232041168c888d13013c0308059082a00940408c5c8cfb00042e1857101ea171484180571a1a06540c983051a0632148a3912d21d90ace00085c30ae203d42e2800d2106425402782b31a1a3414683819508ce0c1482442b38002420c2e1857101ea17140069095009e0a4c34481950cfa0acc1ba8cab195a119c84d46898002170c2b8800d210642540278d4d1aae119c82442b3852618dc000863b2106170c2b880f50b8a06640069095009e0e7c33e83750686426c1598a8715121b8436f84430eda1dfc6ac8d490cf21b5420a8255000a017233ec0010b8615c40278d3d1a7e34d40c9841519160ac408886e500c21d1c33e468386ea0d0c4a540f58002437c2e286370c72178400680012106425402780f5060a023c10d868b0efa1b748a38ffe860b2a8c14b8d028437023c824868b0efa1b748a38d0304d2337207ac0010b8615c40069083212a013c07a907106e6086c1498689011d086e000907106e60644841804f00ae32148538111043643b207ac00103220664841863b0c6e0e8c1b882ff01ea0a4c68040f5801a00048419095009e023c345868f0efa1db433a871b0d4a1b4c088911d1949002e8418d0f0526023c345877d0dba451c15a8d3f06e641c46974001801a013c00583050322061407a85bf0b8a1a0c0008c9f197633bc67c8c6700d60264047868b0efa1b74636914719d531b61828185000232ec04c800d193e01ac341804f001633e4633808f0d161df439480f50b7e17142ec8cfb19ea1c0e28c84270905000634180f50b86157418281850016003402780010e0632cc667806b013233dc6b28d1f06ea28940e481cf18d935962df85d91aba34762308d5699ef023c347876d0d9a16bc331915298db099468647038d0603d42e1855d060a0614006804f0e06326c04c90fd163209940e485af00de32b258cd0951942073c2d747038d0603d42e1855d0b7e0c140c2804f00d61c0c35b8a79222e16ba53cc09b013a32fc2ec8cca8d6f07240e786b68e0701ac000868301ea170c2ae85bf009e026438181c9001e00140e782651a0e11a4279808f0d161a34348877d0efe1d7c33a86b30e8a01640a8819f0a111c0e2e285af0432119423486c91aa61df42ec86dd228e346a37dc08f06ea1a2682382b480031a0c07a85c30aba0c140c2819100160004027870319862c6469e806b013228142d7468381ea16fc18281910d060a8414a829b1a060ddc68a468381ea16fc182819119de0a7414b8ce919d60dde15d826081eb0c140c880f506c30d8415182a519dd0d8667e82a11a8103d63448305030a0644005800d009e03d467e8cb719a635046b4903d00d6023c345877d0cea0d84688826503aa339c634811d1ac90d860068cb700d6013c81e808f0d1a1dfc36a86b30686073c12a826718f641540a940f58d120c140c8800b001a03d467c8d3d19660d84686834318da0d8468681cf001a32cc035804f011e1a343bf86d50d06096a1b0c00d196601ac0278265004207240ea8ce31aae00ac23585af011e15742b4868b1a9a1df41bb40f58d120c140c281910c7618dc1b0839f01ea1bec53c8cbb19de33cc67b8cea94f329e431b863b032206141cf81c903962c641329069197a341c67bc37509e62c0253cc471009e01ac04786910ebe1d14347876d0d9a18dc31d8191030a0e7c2d782170ad20bfc68e8cf714f2) (q (ReplayFast.packedGroup 6 0x165467046d3811e1a2c3be867500b9194e0438ce48a2732f40ad8c6e8a1707343294449809e04440784005801a000484190950d4e013c04386e3011e1a443af87450d1e1db4352868b0efa1ae467280051a0e142c65e8b1d0a260004841815902b6093c6374005810e3394006800121064254353804f0dc6023c346877f0daa0d0c002825504ce1122002c087001a000484190950d4e013c371808f0d161df433a800b000a1e2c20a805c889311240438ce50686000400586d3082a1e2e1188d2e8da700340009083212a1a9c02780870dc6023c346877f0d661a2c3be8675001608ac02e8003004e00ac0a78cb9211a3142224c08719ca0d0c006800121064254353804f0dc6023c346877f0e4e1b54359818503121b4c67b8d45192a35a46ab83a9015a16540a7825908920564133807301063182369c189030a021c6728343001a000484190950d4e013c371808f0d1a1dfc35986d30096011c67b8c9518f231840568161029d1b4e0c48185010e33941a1800d0002420c84a86a7009e1b8c047868d0efe1b5436981c904b6456c1a18cf68da706240c2808719ca0d0c67b808719ca0d0c006800121064254353804f0dc6023c346877f0d661b4c01180a5029e056403f87270daa1e2c6ab8c61075a34aa369c08719ca00340009083212a1a9c02786e3011e1a343bf87270daa1acc00d83a518b20d0c650878b0da606140c48c95015a053c27c81548da70d0c369819307de355a369c343001a0d740cb86d307de323a369c343001a00048419095009e023c346877f0e4e1b5435980ad029e056403f86d3189e3324695c59504b201cc22446d38016000402781110da51e2e1a1800b0002013c6b481890326334c64c81110da61e2c0ac807e99430d0c650818519ef17ec28185f107be13345598aa909e612dc6474ce58002420c0068ccb819243e465b4ca186ba32840ac807f199605741898cd29997317c63184f3089b16542264ca1868618ec0a7800f04aa099c4608c97810205f262cc01b001a000484190950d4e013c04386e3011e1a443af87450d1e1db4352868b0efa1ae46508d070a1632f458e807f02b2144e4a585131a19252e006800121063284027894a963b00048418cbd001a3284027863b18aa05f40ae87171a1a252e0c98c85022244743c5835f034d1c5e27989128a1706140c48c851a1a12dc279850a8dc70a7489e46d386861e2c0ae823118b11a9e04383df056503de088878a810f002c2df85d9010e119c2318d52810f002c2df85d90b861574000800d21064254027808701ee343c6af829d081e023c347876d0e360fac1d68d5881ef021c2e1855d001a0004841804f082a1b8c36980f707da0fac25b83ad191e061466440f7a12a1c6c38e876d0ebe1a3c353808f053a32f46508185190a02b425b80f71a0e0d942798ab28da7013c0009083001a42542e1855d010e1054369800b0b7e17642e2894b0312343438b8d5c92971b8c02780012106003484a85c30aba021c20a86d3001616fc2ec85c5197a332c38bc29d0906023c28886950e42252a371c04f0002420c00690950b86157404384150da616fc2e287170dc6120c288894b0e361c743b6875f0d1e1a9c047829d194234340c9850f190a12bc08880ad01e1252e02783ed07d612bc1d6850f1aad1b8e20a8087001616fc2ec85c30aba00340009083212a1b8a38bc04f0002420c00690950b86157404384150da6002c2df85d90b8a022c371cd09053a252a369c72d0e621db4380871b0d2a0fac04783ad053a341a043c00b000200340438ca720fa3292043c00b0b7e17642e1855d0da634fc6af8187032206542078cd1192e021c6b346d3801616fc2ec85c50b86157400680012106425402784150da61b843718cc31a72061464580ad096e0fb438b87190e3a1df43bf875f0e521acc353848301e214440848d251a6e0e4c2799031038d1b8e005800120fa061c66046e187621b8a369c415001616fc2ec85c50b86157402786d30a06065407a8d39022202b437083eb0e2e1c743be875f0e521a9c2418d3101e11b86003912a8da7002c00086d31a7a41f469646d3882a002c2df85d90b8a170c2ae804f0dc206443698087815a021a370cd390a32120c396876d0e360fac1d68d368da706640058001001a065c333d07d1911094e564872c810f013c088866680170004006804f0016328c1298d15030e06440ca8087197e321c68f85c322ba0444056855d1a42346420a846d0ccf12dc0788ff307d9094e000800b04a60c34691915d1a32119c68d42538002420c0058cff001a328c1a182531a32346c8ae8d2307df16543704013853a0d0c008801302aa111412d4253801a00048419095001633fc14e804f011e1a3c3b6871b1a42105412983eb075a346a129c55d0ac2094a005c00d0002420c84a804f0da6170c2ae85710cce0a5c005818503122c74047868f0eda1c6c6728cf71ace325c1f78d5899ef10544a54ce5801a00048419095052e013c047868d0efe1acc6558d4d1a0a32341a180ad02aa13cc6a44b1d963a43946a64b1d88da119c6ab400b8cce0a5c36980010b8615c42ae800b001a420c84a8cd1198e10544a584671991252e02790b48ccf1b4c00085c30ae21574005800d2106425402783b10cce32f46618cd1198e333c1498191082a11b463f808f096e) (ReplayFast.packedGroup 6 0x2340ca8193029a0184003812702921acc3bf868d028e023a0a4c15102a602b41a18c8a824f00040028195029a00348419095009e0ec432f808e800f0184046819501ea05640938007028f0da44df400782b2049c0308001000a02340ca814d032603d40069083212a013c047868b0d1a1df43bf86750d661b543938147002602b40aa8343198634dc8528111089a001c02d40139916323c009844c824f01840008005011a06540a6819321060ec40a44061800200140468195029a064c841915d1a0a194c69a834300c102360009083024e0234002814d0de20a7c005907d1a01049e04680010016001412c80f5001a420c84a804f011e049c83e81910de200340009083212a013c047868d0efe1c9c07a8471074a0044056844d191d0e962898471198200340009083212a013c047868f0eda1a94346877f0e4e1a2c3be867501ea32242248111095e0e942268d28874b013c1d2800707ee100402d4513800a349a238c00121063402093c6910ebe1d14346877f0e4e1acc84a8197024e054c0a8801108e20d0c6a0844d1a6d11c6348875f0e8a32f468685090a2e342a093c159024e0da48818cc286d30d0c559414799a6350463d834304ce05540078254824f32f42898d0d0a1206840cf8b01024e212a046c0010016001412c800d21064254027808d06d21cc40c88701029a1a5404740f5800a002c00680012106425402780f5030a061c0c48087029a319c12c8343011e1a343bf86b31f7603aa07bd0551ad103d60028001028e06540c984f9029a03d4333865322ba26fc1a1867901ee11c233ccc9908d6323a07bc04f01ed194e0c98195000a00340009083212a013c6638c8d0ca602b408886b48ccf420c682915d076105360a6829d053e34d48ae8d40829b420c6818d0522ba1b8a07ac4f9028e064c0ca8005001a00048419095009e023c346877f0d661b54329915d0cbe03d40a7800f015a096c84b8c9881eb051c27c865f0d1e1db4352868b0efa1ae40ca8503029a0d0c07a8cc28cbf1a3c3b686a50d161df435c81950002420c681894b1979194e6468d051a6a02b4891447188e2334a285c76d0cb10ec6683846b1a210186002800b001a00048419095009e16fc8ae85d91a9e331c6468d051a96109c08883b10dae1db403043b182b2331c0ad815d18ea3174887903f0a16337a0a4c00d0002420c84a804f011e1a3c3b686a50d161df435c800b1a06341c65e8c85163a443c8a24147800a002c0068001210642540278c6704b2051c0cb83690de20a7c047868b0d1e1df43b686b90d4a05241d88c9519ce333a1d8c1490002420c0028c67001a051c0cb83690de20a7c0058259212a13cc6648c8f0222197a0a4c00d0002420c84a800b000a09640278c67028e065c1b486f1053e023c346877f0daa05640a5814902960564006800121064254005800504b2013c6338147032e0da4378829f011e1a343bf86d509e633240ad815d18ee317c887903f04ce31421b4c00b000200340cb907d000a457469340618cf201820a3c0010016001412c908318ce003484a804f0322021c1a1829d011e051c345868d0efa1dfc39486b30daa02340a78003001e095412d826722b600340009083212a013c04786930e8e1d84348875f0dfa1a2c3be8675001617e431c84f31ab60da41b982c104561e2c2e2805d0aaa16d42c18ac084b309648a8916084b316fc8ae85d91a9a11946a5414782b200048418c670322021c14e8343001a4254027808f0d161a34348877d0efe1d7c39486d50dfa02340a38d690293333c0ad815d1aae31e46308595207e099c12c4147810e0a741a184f31ab60da418986370342149c55c408d800a002c00085bf22ba17142ec8d4d198e353c3818d4a810f34f42798d36800b194c33381471566199c0a3808d000a013c0a48087032a0ec407b8c8a810f199c04686a7010e00340009083212a013c3448d45011d1b860568c848d1305243338ca08293199c046808702921a240ca8d4518b1199e0468005010e0f7c00090830be217ec0cc818703121b846818d411916133425b8d370b2a13cc5d04147828e023400286a7010e00340009083212a013c6958667011e351c1ef85f10bf613340cb8c730de1199e0468005001600340009083212a1a343bf86b302a202b43338c8a9a57051c04680050d4e021c006800121064254027814d1a56023c6a28d47832a340c14f8d409a8b0004841800d032e1bc414f8c6798ce3432695c0050d161a3c3be876d0d721a946508503032a0ec407ac0f50222351c2244ca18d1e1db4352868b0efa1ae4046800b00020034027819720fa33046508ce78222069c83c911c99430234075cc9509e6323a046c0050d4e021c00680012106425402780eb032203d46818d41053e023c346877f0e4e023469b4147800a021c1ef8001210617c42fd814b028e32840cc8185030e06243708c8b099a340c33ecd41096e19f45d04ca18d12065404386890de206441ef8001210617c42fd84cd18b231ce14f8c5b990a343425b8ba698b31a240c8800b000241f4353800d21064254027808f0d1e1db43528cc11912112425b8d2c8d13056400286a7010e002c0068001210642540278d031a82330c14f815b02ba023c6398c5b0d1a443c81f877f19ba099c36a868898a300340009083212a095412c81cd19ce))))) (q (q (q (ReplayFast.packedGroup 6 0x64c87d818500d61c9c07a84cd06860acc2858cf9039e13ba285c1850c7618dc27986fd047a0e72277c053032606142e1855d21f635946678aa31ab9133631b85291a1232f46338d0d087f14645e843a582ba114c45842b38c6e14a40008fe5188630fc61685191555051e50c8c59142503d60c985fd0be20c5c11e80011fca0da461940138026021e0008c5a802717c487985f90afa17f40438cf31ab6436c27790f31ab6436c2f885f90afa18ec0c2801317c20d0c0a58d07125a44c40be4087a1e60d842f885f90afa0acc843806b0c7617f433c831f028e06242668087049609cc898826104ca05f413381c901ea0e946788c83197610fc66a83ad015a05740188093002a142c03a43a58606323463f8c4b0ad2024c2d740f581ea435c86a80f5942e29540a588a6810f17c42fc857d074a021c6788ce919f60d0c2ca80f4899b17c42fc857d0c7633f464c8d51060635ac2b28a1714aa44d40a5913102fa229a0a3c5fd0be219e418f90f318a213340a382608cf317c4879863b0bfa18dc0c281930cf208f418b839d02aa1bf2277c31f191e0c0c53a40878606021c1a18c84874b1e2c1a183a487c70f8c37e44cd89de34321b3c6370c72177c0758367099a317c1818be719ea171c67d44cd899a29ec2d48a7c86cf33f41818d6106ce03dc2298a3694e30004623846b1862014c63944cd94aa29c42208a3c828f051c62f8c74828f17c42fc857d028e33f46788cf919f613cc2b08a54828f17ec2f884cd09e2295452390d5028e354233cc5f10bf215f40008c31188e30ec7f2867898eb0ae437e450b8a161a12075c0eb1922312c2298b7098e700046188c3f185e3094150803108a6025c03cd0bf00f131b611e8c8898c70da462fc4f301d60c0c67c4c5b98b630e2043c303191a32643cc808698bb319c52d478b8bf217c4682857d0f1613c452a4c5b847a349262cc441141d1a562fe85f1063e00046188c2918723f9434a43ef86860fba628c343159635a458ec4f306d12b2e2ca8acc824f13c40934ab7847a0c5a551c0a10b5d29e66a980a1199126fe0008c2d014230fa277c5f90be234142be878b09dd1c9e393829d053633ba393c7271a05252e17f80010dfa3f9411e8d2902ab13cc696400f84aa003c0e7815519e613cc67c469d8ebe1a724a1c375034d1e663cc8c988ff712142f2430595460c1467f47998b2a32123c5cd110ad233a2393c2a119d11c6683386748e2f0dd4543470384d6253a37ec3e116011b8e1ba8b008dc30cac18b430d861a348a35ac5c917cd1a9e13382ae8d4315d45f0469586860c0c509468984c2340a33ec5cb17cd19e62b48be08ccf18dc31c90f68cbf17942dd4653811e112c3464127824e3432289d09d011d132e14d904c88e3057438b444d8e32112e3bf87268893119468e443f99d244c462943b1811e427c07843a58b2a28621b3cd112262318a189c41b08fd09661ae863b0c6e34640c48cc7073e0dd45444153839216ba0a6c14d000a34120a6c3df08ce00146834149852e0a8467540f58ac22b0a043c569158501863788d408027356c2fc85f10afa436c563400d98be0a34005c26b0d05001e13482b6800b17e42f8908321e100060068005013602740008ca3195e43ec6724001800a027404d8001000e061c0c4800b0026018404380f51a7a049e6ab8d6906861a8207ac0131566021c00080050136027400580610026001c0c48187030a17c42fd83431916350469b8595098e437469d40878002004c0038189030a420c6428d0d010e2e9c2598d0a810f001c0c481850be217ec26340618b7e457468c85d91a95004e0038189030e061400090830be217ec0438c6701d60d0c0098d57098e35542598aa88027002c00381890002001404d809d002603dc8418c67030e021c1a1818501d617f42f885fb09e616546b184cb022a1fec0dc81bb15122adc4a184d106320cbc56540138b7e45740468d4a8017001c0c48187030a000484185f10bf60f7c2668013001603d40938343155e2a840a3859500c1051e6b484b71931049e2fd85f107be133469e867d191503d62fd85f107be133462d400b800e06240c28187000a026c000908318ce021c1a1806109e6002c68f406199ee355a005c00121060014003818918ce061c0438343030a03ac05680130112003484a83ad09e635a42ca800b0456338a009c5fb000e06242f8818507be13340c38005013a026c00090830b7e0d9c0098061024e176489480f51a3d049e69c8d5d068603d625b8aa080c3001404d85bf000e0624030808d8bb21e6468f4061800e00140c4809d1aba13cc6a9401399fe17646844007800a026c04c8001197e001c83e8cc0800f001404c8cc90002420c65e800719a61654661801306862abc21f8a9a8027001404c8cc90002420c65e800719a6165404d8cbf0112003484a8cc306260d0c667819318fe02b4005822b1971002e027802b039a442c12d4007800a026453c85be800b00040068005000e32ac8ae8ce4800f0014005800d0002420c84a804f01ea001c0c281870312053412c808f0d1a1a443bf875f0d661b543938745011a4574009815102921b82009c12700c2004c0568155068634dc2ca844a80c332640308d40824f341c6428c6d1a1902366468d051a6a0186056834302a9001e07a8005001a00048419095009e) (ReplayFast.packedGroup 6 0x3f5c3a38067095e1aa408480f2810f18dc31d839f004200640a4806b0bf217c431c819701d6021c2f2857908623f5c07e8066810f00046218469010d03ae01080010bf217c431b8639186a347c27985e50af21bf40828fd6810f00046188c2d0ace014c1ba904a8017004c2fe85f1001633cc6838087030a0c7c1598c8e810f341c0e7800f80a6346c6648375013e2892005c5bf0b86004c2fe85f90be218dc31c85fb001606140c4831f001e021c1a18695007617942bc84312052131c03381b903761bf42798c5f1ac628745168a10810f06240c2855d029233a46868c8500a613cc18183e1075e0872007c013001e03ac1bb400f8c7618e414685fd0be20c7c0008c3319fe33a46868c8509e60c0c045893d0476350a005c5bf0b8a170c2ae8013029201ac31d85fd0bf217c431b8639073e003c0c9831f0dfa002c043834301ee00ec2f285790862019c0848127025a32ec8698c8306ea451c0288a890dca110c828412d868601ac02981cf0cc61b4436687470eda1a4c36b825b04aa110c133808f217a027c0ac913918fd049e0a48ceb190e44ec029866320c2447207bc001186230d46168c2906ea0c0c50640878326021a005c6370c76004c1cf85fd0be2170c2df800f03260c7c37e855d029201ac31c828d02fa021c1a180f7024e32ec0058c52824f014c33181cf00a61b4436687470eda1a4c36b825b04aa110c13590e1011d03de2fe85f1063e33ac65f913b025a315a043c14919fe33a465e8c8500a60dd404f83030f1d003e31b863b00260e7c31c80f7024e021c1a185e5001e0d8467c84f30365021e31b863b00260e7c674800f010d00366838d1b0c7618e400640eb8686004c0a4806b0c7618e414683a501d609ac04a894f0f0e2544279844319f2023c0e786d8874b00047f2870318490dde1a18189000218ec31c8c351a3e13cc045823b051233644a7826d20ae315a1b3c34306ea2a241b38a8686d30dd4544836788822a0a0a3c691011d003e02986370c76004c1cf814900d603dc093814706860d840d984f3199e0dd404f8a890886023c346877f0d661b54007826919c608ec69641b3807618dc31d839f0bfa17e42f8863901161bf4543831f06ea04bc7ec823b0ab2331465c81b319a10d8601d85fd0bf217c431c8d1f09e6022c37e831f025e3f6411d8d170ab2336469081b38a8a2ab20a3c6370c760e7c67f8cbd18ce1b8a093c63b0c720a340be81270686051c0d984f3199e002c63041b3950e253c1ba826b189d051e65f8c571a3e057427988b4824f33fc62a8cbd1a1a05741ba84f3119103de0008c33186a30b47f283430e2d03ae31d8639051a315c63084f3129e350c11d808b8c7617f42f88637062e0e6c37e40878c6e14a467f8cbd1a1a34241ba84f30a322be2009c5fd0be217ec0098ca7195a327c03780530542021c6658cb704e644c4130846b193a31341338031011601e404984751936140c0c2831f18fa32c426383030966293a045c0011856115c2298ca9195e10cc15d848a810f327c1508053195a01bc87d85c3195e157423080872262099462681c90115021e65690fb195e11842e1855d21e6327c0008c2b0bfa17e42fd8087012e02846268c9b007603ac0c280f6810f0a840298b188027004c04340f7836605cc033823901760fc40f2802281d713bc2df408b812e16ba009c013000230f411e8d288027022c1b080130c7617f42fc85f101d60c7c07b8189024e09cc898826502fa00840a3836700d600046188c29188e30b46178c2500a60c0c235803102ba024c45490c1088222820a3c12704ca00841308267226209cc2f8808b002601ac2fc85fb14e215d487f83f8824f03dc2fe85f101d60c7c0458361002617e42fd81270aea4342096c15d112d049e0938343159633f464c8303028d049e6888ce9074a158c68740f78bfa17c4075831f0116004c2fc80f7049644c41328021024e04b41b3c5751fb504b60008c3118523f941818a5a824f17e42f8857506cd03de07b834318c60dda07bcce9190a0c0c62e40eb8116004c0c2819301d603d4218812d024e006401d826501ed049e2fc85f100ce03f44c640f7824e0d0c1b484f301ee333c630859502ba22f21bbca191426165407b412798aa32f42388d0c81eb000431d8fe5188630b41b48c33226205f42388c2481d7064c0c2808b0c7618dc0758377024e44c40be823d073a252c07a4127899a2c7409343778bfa17c455b40eb8c6e14a40008fe5188630fc21f8c2c811701ac2fe85f121f616fc2e280eb19e6356402982a101160c7c64782b306ee341a159c303143d022e6a981850326332453c8d570892023c345877d0e52022c2118d5481d716fc1bb80ea81eb1bf40a3814b115903ae2fe85f101ea0c7c2e1855d0b7e43ec035872701d6062415983a506860f8c6418cf51976014405684610142023c346877f0d66053c0ac84ef8576020a1f1c001028e0c0c6368c28874b06240358d09197a33a464284610142014c1818512856718ec0be82b30686051c1f1830319ea32ec1d28c5287c731fc64883a518950ace6848cbd19d23154642845302ba0c0c44e40eb8bfa17c407a831f21f6065c07582b30dfa319c62f8343028d0ace2df81b5057a020a075c0eb05660d0c0a38c5f06060f8a159cd0919d231546338453060628da07ac5bf06ee)) (q (ReplayFast.packedGroup 6 0x140c1800c81d7000461b400d8002003462d401380261bf2046c5fb025e129a006c005031617f42f8831f001a08f431d8637073a00140c585fd0be20c7c69486fd03160514064801388823224522830319d9003e0288053190500360a280c9031600046188c3d185a30a402982a100de0c0c0058c4708d61654619826104e644c41338c2f184a024c01880790882296a005c06f00a6000487d8c3f137e1184047868f0eda1b3466b821f0392073c1328c32800b0004002800b185608d4652400b800a0004006800b000a420c31d8639001e004c0468235045e0a2469481890686344c69684f3129e09a466d408d80260d0c007800b000a420c000808d01d608b461b40eb800230d431d8639185e0a24075408d80023fa2009c0052106000461982351a01003e0028233000208c461b400b80160014000800d987208d4692400b8c6e18ec005839f000a420c000800f187a3324006803b210618ec31c814a801f001400586370c760e7c0078013011a0d0c07b90830c7203d40a5c22f20b104b607c80ba81eb0d0c841822f159618ec31c828d1a46334c6a18682811b18dc31d839f21060c1484a863919fe344465e846b013e0dd411785e11a1e17243ca821a8027001400586370c760e7c0079083060a425431c915d002616fc2e185c5011a03d41a180f7044a08d411786fd0512052c0a68081025a054c65f8095189d054e04f809318ad0536233844304b1052e02a8d26825b023c345877d0d0204b465f8cd918ae0574018826d00e904b66a1904881ef00f401d90bb189222d445e8441116103d667f8cbd029a341404f80550df502362df85c30c6e18ec1cf9083044a1bf42798c67011a333c1a183688027002c333400fa10600046198c3506ce30b2005c0050002004c0028001001e002c00282332106000462383ef1865002e00280010026001400585c30aba16fc2e2915d21f6420c84a80f51a0e354c53c8d491ab20a7402a8463081a023c345868f0efa1db4394871b090634c41f640f5800a170c2ae915d21f6420c84a8233000230cc4df8c3f1876311414e846100aa0eb420690b280170014000800b002708cc61c400b800a0004005800f846630f2005c005046603d2002c00b0312002c0028cad00de004c00780f7194a32dc6518001185617e431b8639026e08ec0978c9d0bc232d42aa8ca90b92151460740f7996e32b465180c90c6e18e42f18caf0cfa172c2208b96801f329c07b8ca5193e328c65990fd000230ac0a48137047632740078095189a00ec033843121e5003e0e5800e81ef32cc87e8ca7193e014c0a48ca3000230ac31b8639195e028c652823b193a17940e585af0aba16ea005c005193e014c656806f0026329c0a48ca3019218ec31b839f19360dd404f800b199632dc235808f0d161df436e904b228e099c2d4815304c5002e6538c9f0192002c079c4430dc5002e037800b0b8a16fa005c09f00a61bea002c013001634dc0798189025a0624002400f80a6003a002ccef00d634f423484f31a4a000461c85f90c7204dc11d80f7025e34cc2ac814b000a099421881978032019a0a5ccdd1a2a18ec31c8d03051209a44ba85451a7d04be0208fd881ef34540008c39047633740e5829500a618dc31c8d39014616bc2ae865e81e7002c0098d3701e613c407b412d9a7a13cc07bc0611a2a18dc31c85e10d6a34fa079cd251a2a330c04f8cef052a014c0008c39047633740e585bf0b8a170c2ae82190d921df436e82b104ce09a4344400f99ae16ba005c00f0312002c00980f31ab6346c67985f90be218dc31c812e81e703dc007800b0026065c079812d19f217e42f886370c7217842ba814a825b17e42f886370c7204b20cbc5fd0be235a427986fd030a0c7a07bc00b002617e42f886370c7203dc6798d1b1ab604be2f08575025e356207bc637002618ec1cd800f001617e42f8863901ee065c67c812d8bc215d4096419781ee03cc2fc85f10c6e18e42f08575025a052e6b3812f8b92158c60c412d89e62f9c5f281278b522f8207bc0010bf217c431b8639188e33f46b4823b09e60c942f085750aaa35ac07b8303030a326207bca5514b215fc52940f39a3e13cc6918ceb0bf217c443b86a081d709a44a7400f8016004c0a4863b0bfa17c431b839f001e33cc68d8cc900a60dd404f80f71aae064c18f8c8f060628a2007c013001e064c2fe85f1063e18dc31d839f01e5003e31b863b00260e7c005800101d630d46758cbf061a347c029800e81ef33240359151011e2c04545868b02961df435c81ad0a2e3552079c4f10df903ae009800b01d618dc31c8cd3199e13cc2f086b519a103ae31b863b073e0dd42788b008117014c10c40878c7618e48358260801f052403585fd0be213cc04586fd16020c7c097884b034a068c284808f220e1d12005c6390026002c132800f039200840a485fd0bf217c431b85fb030a06242e185bf063e157404385e50af2131c7eb4087831206140008c311fca30a402983e104320c0c1d7400f801609940e48013010e003c67940878c6e004c31c800b04c209940e4802104ce17e42f885c30b7e021c0c980eb01e617942bc84311fae143424440f3800230c4616856700a60dd451240eb8aba07240108019029200042fc85f10c6e18e461a8ceb190e44ec02980ad043e17942bc86d10862) (ReplayFast.packedGroup 6 0xfae237856107d51d5684582b08ea70b4c1ab82f68e8f07143a3433d867a3fb23a7c1fd05e90cce06f833305ed1d262ff85528e8f149c0ca839c8e8b17d4253473f8c8a190a39ec59f0bc91cee31685f30aa91ce626582e08e671ccc3cd46e580d201b4372473389ee1e82398c20b05f51ca632682bf0bc11c9e24d84aa8e4b0f542564723869e081417e471f8c96190a38dc64b090a14aa38bc49b09511c561a786428e1f0d3c17b470b83860e72384c61f01fe131a383c6410c7e177a381c06508751c0632682bf07451bfe1d7872a8dfb1dc431446fb81c612aa378c53b0a72008a376c70706f51ba607282fa8dcb0aac13846e3840a0bd236fc2c706991b6e037806d0da11b663b987588dab0ae41cd46d18a5e1672366c06f08d613b2364c04700fd1b160b380748b7b17642de46bf8c0a0764011853904211ade1d984c107ed1ad602380808d671acc232846d1f151ace7cf84631f1d1ac615c808087770eec1dc8604872f02a40654391872e0e4432146af8936129a141c28301011a968a491128d430b4c17a469b871a190a34cc05b0d2f447c03b4695809202c41788693825603a2348d01f06f11a3e84790648bbb17742ed86428d1b14b42a5468b8912122c2ed8fe68d13011413f808081ef009c0ae80f68d07304c0d4467d858e0d1a33cc45b00ed199e0b080ca8ccb146c0d44387870e190a331c02107b9198627690648cbf15140f7465d8d3a0dda32dc3b307fd1966564805c85170e94373428785161904143465595920162328c3b307b90ede27780ca876b0edc1da86048bdf1bbc37345e38c8a18d218ec4f702a103be08880ee8293010c0a44315862a17dc18e45cb8e3e0faa2ddc05314490c4e04e83128b5f01a489045958536432a000c0011fc9053e2128ff880bb013c02e4059809e016202fc04f00bd016e027805a80d701ac0a7425780da095a0a8c06b02a10fae02a83ea80eb01a403a43e980aa0fa210ec053043903c602880f0888f01bc223407780d201da2bec7750d5d14a63c086da86eb1db41ba45138eda1d52285c76d0e7114063b686c489df1db434d44ed8efa1b7a1b3c77d06cd1336385870889971c2c37644998e921c9223ac7650eb511c63b2875288931d9439144458eca1d3a1d2c7830749110e380873c887f1c0439843ef8e021c521f6c7470ec10e663af839887c71d7c39d43e18ebe1afa1b4c77f06d10ebe3bf870e874b1d9c2f743a18e7e14021ccc73309310056332801486ef197400a43758cb200521b4c65500290d9e328801481ef026402780f686c3014c26540ef815a014407743458c2e18c2186c04920150c1630a902885670004623425b8002310a12cc001188109560008c3c847b000461a421f800230ca10dc0011861085e0008c2e836700046164155800230920a9c001185505360008c3882970004622414982e601fa093c11d035103de882805881eb19dc3bf8699019503ce1a882888193191c047c6170c59021e01d807e80c31d1c37f400d874218fc1cc400b800a06340068be5001a0324002800b00c10036002800b20423294002800b06e217e42f88087057e16fc0064087800a01860ca902102a9002e00285fd0be2002c87a400d8aea1bc40938be6801700140c3806f032a0034030823d05fe002c064800d000a0e0c0ca8187054e0d740008c2d1fca30cc57e8aaf068a0de438287810dd241ec19088450d2e27c2005c00d000a06540c3806f00160186139913104c2099c11e8001185630b47f28c2f184a02b4018815d012601d40a8868100271df4358400b800a061c11e8001186230cc14d85950016311a006c005226e000411e8c28800b0184694800d03060012006c0611a4a0014006806101d601bc0a285fd0be2062c18c80c90c6e18ec1cd86fd0886004c841822f060a021c1828d131982014404f83752122412a043c06f031631fc643814b06ea0532009c005028a17f42f8818b00c20c640648637001a18ec1cd801280c300140c1806080f301a404a826f006201d2030c005001a01840008c3d046a33cc11d8ce1039634dc0a4818b191e014418182170d921df436e85fd0be20c7c68d8145019218ec31b839f1992027c1ba8a0d055e0944133865a80c303cc11a823b0306062c007806f00f233bc6618d151a7e337414a809f0396063c69e8a050b5e15742b185c300c101e631b863b073e062c00785fd0be20c7c079806f028a03240a486fd08861114220814b00f232fc65d8cb906061adc8aa86d10e8e1a4c330808f012a422405380f480f305240c5800f00f2440407b809f06ea023c825868b04ce1df413090bd0d7205640d9407982a6021c03c83751a86412a03ccc5719b233fc136803100f1086610b801522121b420d9c1a7021631ac1348c6e81ef003c6758c7119b244ec0e5906301ed052e0c58c7f190e320404f83752096099c1348261190903ce03781450192062c000863b0c6e30e461a8c2903060a5c028839f0ace30b40a5837504c2099c079904a829b420c02a8793191a45743cc414b80de062c0008c350ace30a4616805106ea052c61380a70216063c6218469011e1a2c347877d0eda1ae435281af01de03c417f85050df9052e0008c33186a18ec31c9101184a0a34135895b031e13b462140f7814e042c077400d800200341188233186d03d601a8014801b))) (q (q (ReplayFast.packedGroup 6 0x16443c04cc5972613fc4984c43998a0b9a5e5cfcd0ee217ac62147398bd21ce25bbcb7709f613d45b54b77979613dc5bb4ce581b612b25e7c5a70bc12dee5bd84fd19c92dee5bb84ff12312dbe5b784f709ea2dea5b7cbcf09f62dba5f7c61d0a7e18124f7cbd709ea2fba4eac9d509ee27ba57ccaf91a1313d4683c4fb16e12df6162903295f32df427b8bd095c3341c57084f715f1341e27a84fb15bd2f1e5b984f7178d34167de84a69a07108c20e84111efd340626a8ba899ff0efc3c34cfd9f96189267dc04b07b933e605e901699ef14ec0fa855499eb167c52c491d8c36181247bccf511ee13ec48e4cf589fe13f45bd4cf399de13ec27e88ee99e333c457084ff119533c627d84fd118933be5b984ff122933ae6738b7d19d313fc48f4ce789f613f447c49d797e2223627d8b84911322244ea84ff1119222627d84fd1111223e4eb84ff111d19ae33586268f0f1e1c5434ce589ea243a37ec2c50ed21bf2308c3e50b121354314877708e215aa145c6110515338e16286110749338615f839a99bf26fc17342d185a23efa66ec6450ec5336e0f5852d058a1ce42a54ccf8c12333a66cc1eb19af0b141704cd5854e0a22669c28d03fe01fa668c0870521333e2c08626999710d402084389993080414442d1858a0b42663c1a1033a2132657c351195d15ee2bd8628998b40bc3154cc38c1618345274cc18b16163c4724ca19942233265fc1a10f7d32f61928314816702cc074477f86be1dfa65dc6470c8532e62508022996f449c3144cb58c96148a659c2bb0521322e112857683c714cc3048c8a83ab078c0ea8554956f161455b428b858a0a2c80b4b478b2218922bdc57b0ee1053e5a3814e99630f942b54caf85720a42656c4cb05c5316662c8fbe995706843bf4ca9841a1562653c1e705cd2fae2c48bea994b08042ad4ca384020a42650c19f101131fe032813a984b027461240ef813203ba565c5811595049e04c81268ccf02a43334c6f80a631fa636cc6d18dd1e4e2c087928cf3025c33c46c5805e1b123fdc64b0ff516be01385ae8f33026c3cc4333869e0cca391c3310e45327e0c68004868b191c1a2432381b20c8a64ec3dd094d09361ae824c99370cfc31a4c998bea18b264ac6010af11e062e987810c553246307860b183530162c685870b22301262bc27f05812d365a785a916a12d1e2078de8829f103c6f9814f1be9103e2078c56968715fc2c6858b16991e3e5a3878f16851a3e29f802281df044434780ee991f0d64630c64b18c132360e982288dff0f2437f847e959718242968acb0c4d322e62a8626984f15a46134c898d96022a643c0bd0959321625b80f099070aac1be4c81846e155234dc0990d35195632a86bc98ff01b40e7836898fb187c18f4667805e199a63dc5f5095131360178093189931e62ff84aa98ef0c0c632469b82221a0c02c4395872a1a6a0b7c16f00fd12661288fb6885712642154c758c1618a2639c411083a3782638c187000931be6378f8108523e0a637c41f08423e5a636c409082a104c7c44c6b83d60b9c4df854c881f104c20a840f1f49319e14d90c498c737b42028de698c316843214c5f867603a262ec26d1b69001e003821e98b7002c12a4c598ee240b480b4c5798ae10942138f9698af3e4c2148f9498ab0e943b74c538a6e1552628c5ff0be6132224cc4990ef115ee81682e68aef15ec2f98576989f104c7a44c4d82ce1d92625c1111c753126565862a8ca7194c2234c47875a111a622c2ef06a6036c1a04c43a05a0b82620c52d0a8d30fe0f5854c8ecb1d9403b4c3d8b3e154a61dc5a30c8530e614582e0856344b41584c379b9e044c6c94c358216364a619cc330222045c71a4c339c86043472f4c3198623c3c78585611e2130c66188f9b0ac63e72618c5650ad23eba617c5370af130b680f837a98570e9c20283e8985323fc2688914984f0a8c0454c2588fe19643964b4b8076019a5a2c01b00422c767de84aa86db0a941b6498b80a2262a58cc04b08720f7257ec6ed0c552b2e3b8874d0a8d2ade3048624955f126c30f8604955b193c7fd4aa387fe10da544c4ad093a0f723b1c6190ec52a1e297854694f3187c263432386461d4a538c3c50b1e151a126c6410c7a093252cc5370aa5295630f84c2945b0b5c06a82fa87b316a4299859887a30f441ec8022944b011c042494b8c2a252a50fc52f0a921ce639c8750943b07f41434a1783fa0bf2509c26f1c2528460e283a2941b167c3214a058922433a4dfc4450dd516d616280c505c50fb623585b507da262a4c6c771205a1f724bac52f0a912596309896492b709442208f231ce20c0c776459d8a5e0944220859c927b19b42e7487790ee24f20efc60d03bd21de43b8e4502c2381249ec93d1d2d077e184862903be1dea2f7c60d05960b8c2f78308929f0f54357494b8c9218c249ece3d02ce380a43bc15b02ba37e23d0c63703c307840f186048f3702041ac807e86cf014c0e583668f33025404f8d6c8f2b00fc03347938b1e162c5a5478f8b0a16242c08b448f1714bc7e647879f96189a36cc6d90b351e0e2e887818cda1dda3bfc6ed1f7d1df624d84c88eeb110c33f47739d1a3a3c2b18e6c8edb0ecc2534767815a01aa3b2c3b70d091d8601b80ca81eb107c07a805a8ebf0da433b43b180a20ec23adc61d0c09) (ReplayFast.packedGroup 6 0x39a60888e68a12f0d7c84b4215842a15b22e5c46f0396172a84bc2c70691425619d81408007000c0785091858e0e92846d02d058e34341d2475f8ebe0172845c2cb06be0c1a844c07f052131e62d18c790ab129662cf83d514b1421e0f082649fe3042c81546b38a061aca7cfc3571f3d1c061a7870081c30d5c07046c581261b12789c5a31e253f0e30c8fc2876f043c1db43ed80de0fb2613c0511fe11d1e327874684ef09dc32b45cb8ad2172c6135081883600b402d507d857607f4124507b807a019a3a7c3550e9d41e62a98cf707a141c61aa8642a0d3167c2aa46ed8dda189a832c2c720c70314819505f89fe28fa82cc5c30bbd1afe2cf86bf06ae08142aa86010dd137ae6368de51bd637d2628c10318a10c7e08183f909910c6618c822d063d415607c831aa09f08bc18d40bb8bea17dc05d46bf8b3e33dc35f835904020aec2ad8555052214e40238fcaa09b14dc81ec61d044a343a61ac53907a6154a33ec2510cf91afe2cf8c350d7d1c1e67b8fca8d7f1afc383859f1fd11afe2cf8cf70b3e1c1c80786371dae3ef481e855b0aa612ac30085f301a61afa81ed04b1daf167c69ec3db18a91c1e2cf8707186b314c0fa8cf507b6412a383c261207a1c1c29d81f504420b640f247078b3e40f469e83db07a641342cf903d1a7a1c1c32586b5186934f62ad8553045608dc76b4707a07a09841e983db0e0e34f40698ff3209e008a829c231063d1c1e2e184890e0d414630085f30631413e29d81f50442079269ec3db0d6a34f2823c5ff094d30d60db8c34a07b40f40fa82070b3e411c2a985ff0a7212ac826c0d30045412e1e98fca9a7b34f4824c1830301411e1e9903d03ea081c7e5503d857e167c2ad855507b617fc29d822920320d04818c067048940be8398676a03f0d4c0e181809fcb187c07f84c89e4718742bc4f1587b63f92789c53b03f2155276bc6010be60c5a768d01f163d32466488f229d9f09941474d7f81b6070461ac527031e05e2619cc331b4630d46bf4e47a0ba032a70bc23d043e0552705c26906f134ce1e98b44952b34cc55584f7152934ce27a84fb15252efe31f818094273c4c5098ece974b2e9478a8e1d04da3b5a5d2cba504d209bc70b4ba59c1609ac7684007847a00140038216856f3af4699421f84c20adc135821e8cf300cc33c4b63974a2d8c5df4da5993e05f2625cda51c8e312c6c3502b814e03c2810c2bd052136966d28d97022e39826d2c10b021a3692359c4690d65001e130800698cb3b246fa8f2f1d2631947864ffd9ffa265280fcad106be29fa6f5c4071bd5403e24485e49eff3dfc728500b8c3a3fcc3024fff86be2b32599c3b31ff520ce59988329ffb30841288ad081a3155430085390a760bec06880229ff70b5416b80229fcb0d5c1e98fe49fe70b647f94ff9832605027f9c2db00453fa632586709fcb03947ec4fdb9e6a146c7574317a1ea0c5a7ecca2d05f60b540114fcd8c3e128c16d86049f973ef401180d3095131f60ca850f032631f27ddc61f206d3ebe07f83149f3f036417e4f9d8c060c5a7bfcf7f1d093e3e23c8fb09f170d7c3ff4f7f821a376a7b9c84b0a0a20fa05ac0b5016e1812791c60917753c465e184d516a93c3e23981990a553c2e67f84ac8a9718342a54eed8c06129a75ec61b0ae93ae60c5813a898713240c984c29d2f14bc5384e8f972e3a3627b8be69ce3182c5e14e458c1a29f2721c5810b1627fa4f8c9f309ee27724edc9db09ee27c271ec9f509ee278271ac6b50301384e323876297c7212427b882e97232f8c27b8b909c0b1ad42554e0387660fea6fcc52f0b31305e2c18c1696c711045b1470186621c026f4c64f0b4a1c526f0c0ed1cf932c66b282f4940f16a46584991932207ac50347398c2a40322a4c7390a9135b62ff8d6b893a343a6b4c61b0c0a1a3e29e868e9a9314fc6a44ce189b2215a61cc64d19c1152e0f58c39092207ac16282e10dd61114867854a9acf0efc2564d6583e6080c0114d638c3a089429e83f10af1358619d8700970713dc5c146fd8c1a1bf26afc0ed1d2535763128fcb12e9356e27b8b5898730b1461c457d858a184c2be4d59867e18ca6abc4f517cd166e297859a9aab0b146a9c1eb143d1ab681686ac9a6f0ed41ee420f8c1634da05cc0b9020d0386070820f05f53546023817e9a9f124c282900e865b0cb43194d4d865e18ca2e8c2ab0ba1352e1f984389a93088c2bc4d47839a0dd436b911a9a8b14dc2ab4d3f8c3a34fa6a1c59f18a535062cf855a9a7f0fcc2bc4d3d810205fa0eac1d504bd1d6e29b875a98ab081c2ad46d98db2189a55bc6090a66315455b4d3b858a18341834d39830a3f8269bc5330b52184269acfa51d9214647d54d3387ee15da698c60d0c1229d2696c4d1138934ae06984aa9333183430589989a5313ec4ee4d2781ca12b23a4c4a70c7a1d22690c39d046e0e7a4eacd2113a9348e2c889c89a4313ec27a89d29667137c26884db102920ce41984d909c22cca419c81909aa20ca68fcd1f1eea146c75e4d1f8a2e145475c4d1d9d763dcc28c8f769a3714ec0f24aeb89f62baa68cc4fb09ea28da68bc84109ee209268ac33f1fd5344e30e82251a2314dc2ba4d0d892217b4686493d8eee11e42c8893c994f02f46534d0f87ee15e2686d02b0955342e06d872494a3294427b8a388f03)) (q (ReplayFast.packedGroup 6 0x1c6c2d240a58d82426417280930d4d0076876831d00b20664666864f0a4e05ac1b98511003a099c1a88aad014a06c41408d82814b024c0188276803b43b418e805900d6007405281b080d730dc08e81111cf9007610f8059063a193c0cc80ef0a5605ac876851100d60dcc01882af04da06646668109009644141c6834f01d2007412f80f71b6d01ae2888373012643b40b580ef03320c7402c821f00620abc136806b199a012c1ea871b04ba04440898dcf0b4a0e5212ec1090686363c6c9833104b90d0e1b98364855f024c13bc2af00e9087e02c831d02d643b41b9851105ca1a6c0cc864f0a4e43dc052c06b033243b4077831d00b23334084804b02d6193c17880e9003a4344192822d07aa154444d88d710e2190c13b88af06fe236c4ad88e280d7066404990ed01de0c7402c8ccd0212193c2958527094a05ac1b98511080201ac10f83b31fee0b940d680a50d760d0c86c807903610b96172811d022239da172c2e51b210d0e178830d03b231bc30240a586e6024c0d686bb21b20664666810900960e8c07b834f01d2442400e80b5089631bc0d8406b8802066466681090096024c1b99105071a0e041a780e9031e00740528d9f035a1aec839806b01ee097c6db83431b8d087e1b384010c9e06641b98511043e19041d18c5f0d371a1c0d8c1b1023a39a2343c09300f20abe34383e10359087e0cc8ccd0212012c04983730e2a03a400e81ad0d82426413182af043d0d9e6c3811105cb044c6e2421f9b36009c08e869b1ce506c66d681131b1903de013811d0d3639f202cc19921da01c43b3836700b2001411e906f043d01660cc809321da05ac077831d06e614440d886bd0d7643643b38c4b1afa31746c2864f0a56149c35c8ac9031e016405e8715155a362c84a87ad0f4e1ea416382e50dce1efc33482510dbe03dc6cdcdbd1b7210446df4d8b9b0a2ab43278715033243b4077831d18ba012c6c5833b04b9362e0a0825d81d2007412e4d89803a03a21b3c64f21e214aa02cd0f1006201d4133807900d2361c02c844b1b36370c6e08fcf015a0eb41b38db09b0b1d9c0cc8d849b0f39dc6c884131ce9317e02582f10aa2317a6c2c64f0a4e19042958639220a360e0ca839e98bb193c0cc852700e231726bec64f0332149c3b3850d215535ee05680f0989705ac3b3831d033243b4038864f0a4e425462e87b08ecf0dcc288816b012606c435e8ac9063a0664327852b21da01c420083d5085a43fc84a851106e606c435e850b08021d9c0cc871b0c9e149c6258c5d831e042a625c7bb0f82162c19e87c28ecf36646fa91031bd9196605a80e88cab02b40a8405980620162225c03100f2317403a44478322001218ec1990c9e064c293410b86a605f2077d0ed0332193c077810b0232149c0c98c4a8217024c876816b01de14441b9810b063a066432781b10d7a13bc3338527220e064c6c5431d8a220dcc04980ef005e05ac08b8655036103be0cc864f0a56193c04990ed02d601c480f819921f203bc18e802706e614441b2c1ad0cb21af218ec7170332149c0c98d871c8235ec0898d83085a1ec2077c1990c9e441c38b84012156024c876816b06e614440d686bb21b203bc6c1802700ee116472940ef86e6024c0b5851121da1c5c0cc90f91afa06b435d844b00e2407c077831d0326390218ecd8908da36141d684f308b2111a077c0ef06e6024c0b5851121da1c5c6be81ad0d764364839802700ee0c740c884591c710c76056831c81df01541b9809302d614448768717033243e46be81ad0d7641cc35c8071203e01a471f8e410826394472a8e3b08ce1d9c077836509d939066c38d7b022612d43da4e3f82d643b438b8d7d00e2407c0c989131c7e10546c484f31b0938fe72d84f31cad35f620090ab1afa38fc2098e40855f09ac14982aea213078412e50fda25a0aba6cfd0fd1b3e044472e438187024412883c18f0a4d317e1ee801f18bd0e361c6910482a7327c0a951058bba122a881c4b509c9440621690aa8d2702c434950ff804e016a87ec11d0226362a87cc64f0a4e064c09d50f580e61f2a723c0171c8d0d26165834892a724dc339895298df153c868429b853631ba085c0a70215391e00f83dc876b0f740d7c021003e0ed2085c10b02ce00bc72381ae876b0b741da48a1914213dc44e50ed8c9e0664876852b0676149c87a90f7832a003287ac43321e30afc24550ed825e14aa196c6190659439648b87bd034a233a68fc6470a55199605086649a3b347c68e50e1830a05ea802c03d2009322664481a503421ed2644c805033e231a029c05100a60c2a637cc6f1911437e2c0856ea1bb2d2c11f40f38b4203ca86dd0a106ea1254815412b8256435e0588106a1ab03fc0a04bcb81be0bf22a4cbcb0bce15225e5cbcb0c4d0ac604d82b100b9434e0df83531ac143460268210a19b02f438b50cb8c2e18ca61cc34f0e020cc40c38c38a1930fcc26150c586420b4c30e90c1844a0c5a85fc53d07ea15e23a1c0e50ea5141e283815120e61d0a85ec53707aa155a85dc1b921730dbc006442b8856189285ac225048142b615f864d2153350c338490991da13dc48450a78e420052369c04f0da540be01480a902b602640a8902f00b54296259902a985711b4615509f88ce0eb41f4509d885a1ada34cc41f08ae1a6207ac02901e9) (q (ReplayFast.packedGroup 6 0x1d5604a875500e93c5e3238522981b17cc30085f918193b6607180d30d1d32fe1d9907e901b20340cf81a511a1203665f880c9da7037c38b4eb38b423f4a754c35f1ced19f6076867c887710ec32d84388afb0d642be4e7d81ba0f5c2554e778596259273ac1950e1539ce1e784a69cdf036c0a147838f06189a732c4031cc932f61128cbc9cd30cfc8004de189b23782733c49b1a72129a732c52d0b0615aa664c5a306a20ae46644ccf8c122b2c1df8ccf0ee242343b74e5f9836308c2d48c209c77186c2644dfd84ca0a1a38ac64f0e2929e671d8a791bf9396e7ed8f369a73148c69c8526923b14dc48e4e578c2e3562356c0ed06150a6e07686ac839f073c14d4e5585ea17dc3184139a0ae04e2729c49b0e2e129c02583dd0766130a728c2cb0ed1392e028804f0245205e40b84f71025390608c8760822f045c81743d18c020b6c16c83d1187938fe3278647068138ee0388a791cca09bc7374e3980e209ac50943bb87760fda38cc46d0a2e12c41f4871909c9387e14e82a11d5138661af8ada9bff0464332905d0ec103d605480f49b5308847dd4cb9816e32e2690cda9197903fe19580fe99970cdc659c0df191712a462ac603093a127c6904c518de2082c6e14c1786aa082c7ec46ad818a047c3569016981b0eec1fd4c059ff6001430240ff8c36089481b8faf01fe180c601c195098d1e3e3c78c05181a163c2c48c02981b30146068541180a305a624c5a103fe32ca57ec35f033a1a9a3bec49b093a40f2303d07919ee1bc41e88c548bcb19342d082bd0bc90b862ab855b0c02190417d4197833a2bf20a0c35902f5018e0cb860b0c1218343038ba714b62f84170884b01fe08947e4832b09923eec18a83f51fe6018c0c3814085c31df43048be10c1a296c3058ba705c2287e1f98c8a85c30b845ec860b174e179c59e858f18de312233ec62b023e19bc3bc413f809200fc09f42e18c1a296c3048d1317c1065e30586090c1a17a43038bd1174e296c5f08dff13ea16fc5f281971a8633d40f3804d044a36d40fa90bf12f6008c7f9810305c20c64373835d0cfa2aca0cbc9f517b218245f0860d14b6182c5d38607044a42fc0cb858f167a0fcc2428d490af2332c6288022832f18245f0860d14b617a46a9897b057616843fd8a1f03ce065a3bec60917c2183452d82250c162e9c30384e1167a0fcc24d827b0efa040c0b54e0d87e630ba6ffc60d14b60c843048be10c1a296c30382d321811cc61aa873084bb0d540fe825c9bf7007c00d80e896872d0c70f8e0d04d23862484c4f912111c2e32783530e1536362d0848a80d701ac6c64ded858a418a6e2c5a90b0e173a6e1c5a30ab137061e984a69b7f356c5cd46e986ae1ba26decf0d06063a4a6dcc5f5207536de10480e705f536d62d1820118a536c61a9839e96872d0c78b826d1db12d0e137826b1da51e4e2ec82c08f1f1e3c3c98b4316a50176016841b00b90fae20a83ea9b5f026408e805a9b5b0ecc5a244438d56110c2724dab8bb2123a6d4c2330019368e1dd8fd680bb027402e427f84fe1ad25b3c4f916cd1efe2d082bb0f7d367e58b8ac706be29d26cdca6f16260d7c5604d9392be25241af89549b231fc47c588109b1f32341244d8d9d66368c08a8e5e9b1701ac7574d878a5a437a53cca7904da09a46ff4a799bf609ac7334105820a29e26c2c3ff0cb635f61dc84a69ae7210c27b8826984f01b461346c78d3a1b1a6b8c01107d135be0dd85249937191464d4aa99552293c1af8af69ac328d427f889e9a43359417c489b945613fc44d4cfd88323e4a66ac49b123933361128246995b3efc8098fb6995308146a14c958c0612a2637c3bf0d5d309e14e8c268cfb19a433e410d821a392a249c49319c531a62cf90ac8e7f1cfc6348d6f04d235ca634c26b04da36aa62fc5f719291d660ae81a88dab0d4436a473f9ae236a41378db4832f089415d824104860cac5a58287032e09922ccc1fd1f3d15f62d0873e8883124c220857d0eb2166262eca870f0e1d442f48cac9897163c3058aab99fa2a1a45bc8b7155613f445a48b789f213d445b4c37922613f45e84a078b460f6c65447bf86aa07f414440c38592030c17141d18396074417047678c1a439c66b4719a0ce1cda384c719213d1bb60e185268dbf08a411f46d9813a4202360c1c51ac11a9e30686ec8d433dcc42b469b858e09441a646878a6616a42c286d88cc70d7c7db8379049633522efc52f0c4e1dc43b78787077e4232225c1eb0a910e3600c86628703209427f87b886cf167c2ef43658b0e281a1a1c63b0c720a240034147809e026c1498146863b43f463442e589363f92157c4f711d10a0624d870884f71c5c13bc04b094d097619086a0843f05e43cd817a843b3cc42b28ef083630a8410e41ad894e17d47ce416b8c36352485f802281ef024402e40ef864a42d2052c3c50a8d01662f684ba805700ac02d401d8332193c1b9851121da05ac077831d00b23334035801d01ca0d4c32180a5036203dc1c1868705c903de04990ed01de0c7402c816b003a03940cc8ccd0c9e0d4c32180a5036200c4295806b06e614441cf838d0bba0f542d2826704ed02960cc864f06a6348403581990096024c1b98511070608b407b81ad04f6099c17280930d764364052807505260a540138dae81ef1544868802107ba) (ReplayFast.packedGroup 6 0x45163dd914389f2210a8a0c2d306420c5a62bcd63044a1874195806518ae415616d9054a27f13dc5c0513d89b244ee5ce84f716b544e65ec913789ee2e12370c3251501033619581c1044a18746b180650286035c7f980cd0dc144d61138f22943f16fc50f5131844a44c2666c4fb1701315e666824520ba0b02066c2251ac601946668245030e06341608c57019a4172899c4f517a544c630e834a9a7f089469f512d894235a2595cb2b09fe238a895ca05074944a619d8a8094230cec508474786761d1a67cccf90e2d41060f386e89ceb192c2934e19a082042a6d8c61b1ca5333e59884f7167932be15c90dd195d2cde32781c31b6128463278a10950339d43764a21966e288459b8e1915012cde547835f146529e627f8b2091af2cdc46b48198a5a333a2a5c4fd10310a6e297854a833f067c269829a8e7f29e408a873ea24f44844725125893635a2891cfbd0951235e46d84f711ad30b60ce8c2c8413082427f84fd1649082646e84fb11ad07de1aa84ab2192127c24e820903ee008a890c4ff1659239e59784ff11cd41264618ad389fe2b4a226c4f3089905fe824817e9a5b12a4256849d07ba34b40239048939b27343e984d9138934361df8d0d0df9447e26c8b20a23b321c339511b86be0694616cc2d1ced444e07284a921f212b424e9112a2331df480c4d2d9aa20f721dac3b5094d271e69689c6a22f088c687511599fa0912889c04d07b943860c590e08ea703943a95111893a129a3bec5ff0ef9442e0728b3b095135fe6bf80db038212b42938047031e087a884c1e712e92d1e165902f06be077c1bd80ad02be054400983a0966f13fc27c8b22903b207459b493d927a2d1a1b2c53306c9441e32790108cfb136433e473d8c9a1cf2671cce321ff02f424884a8a1fb325417b4cc18c063302863c64f06a6431a864d0c905f5433607290cca1f3039464a86e8a1db325417d4c7b98f64032873c5a90ba1437e23183e88f0716143c150cd8dd2432630184aa9edb07f43744f079efa3c1c2b28f6c9c170d7c7058fb6a18313640ce867c8f0718242d48782a14b169c2e84e87a14a3a1a652c5a307aa3292838c5a120e142fe2d485ce9d2b12dc74a4e85a14a3a1285dc52d0afe151a6a8c04b1aa142ce72f8f7c8667037c64a83328273062c09c50af834632dc04d81248e930f543a4862c9f8318647e040a3a15e388c0518e1aa15f025404b8f2a9f53193c2934ecb9d96146c7d44e0984d2382267ec04100cd101e2038cfca15b3e247cb84031f4942ae2d087faa14b429425b84b31ecd42967b484b51eed426602a846f21650f2e01b83ca99d314ac0c485228d0f18243434a8d89f633a241dc4e109aa20ea3feca8d09c21ff2086c10d1b8d285e1aa8a169237246c47a84fd16f142562598d7a923324644604ec78a0a2ce24c6c98d0c492c9e5938ec70a2a34d2593c5171a69237e59384ff11bd03360668178a06f1e3c7ad4c1b9836308c2bf8c109fbb0dc479a4ce7896a427a623c10f1ea120762578833167e134c40e444d988e113484f475386421d4a59dc603093a127c6b286e8966f20cc41e8b3709ba2eb24f9c4b109663a0a052c5830a5a029248fc4a7095a1c0c24f80e8868f0aec1a3490989f227ca428c6171ca50d1e1ac864104020d1c65246a9852a40dc4284295a06e0d441ac829519e117be24d84a71fba0b9214ac6a90bde0b1c866891f09fa0a5459d8a02852b433435485ef1212247c27e8267095e0a5481b858919ce1384532885701fe2fd2673d0cd0d5217bc48f84fd206a2cee27c8062923f40dc1ac891f206e0d6427a8c3692130d646738908852b19cc265877b052a3efa484c909206e0d6459d84f9129e237259dc909206e253c59d4909a06e0d6467786a90bde0b1c866903706b24254501890900c542562c09095122f245c27c8bc8a12b420446e84f91675420624d907f8c364322382c49b0e2e0b943b68d868d5340dc1ac8355111119a627d88f08bdf0d6481b88b68693080415d8d41068f3c4c3648dfc852b18341af82cb0bde0b8c50186e7205a1bbc33487051a760d241bd8379052a02b4089809f01e20d1c3548585215d34e624d86af0a1a34e283cc50d020938de6c081151c6d212642484f90f8541be3d484f90fad2b7e27b88f8918b2b7c46484f711892b7e27c84ff15bd418e31d8d430a6e0f4c05a8f9ca0c3296c27c88aca0bb07c40ff80229233246446a4fe183123f8281bc50d0c7e399a7f0c49b1fc2129a428c85106b223da48dc4fb09fe246a817c35f069124661af88ac90a318fc047429d85420a74775480d901a2c1448c819d10a133062fb84c898cf3304492434786920d1c6bd906118cd409e2fb85fd0c06421a810c60b174d10ae2c8842a9b0f033c06e8022828f18246c3406d80da051a80ec09b2039404e0e290f8988f119c62346ed8c9e1bb2802c51100c536de1aa8db69c2f41bc70b4599866e16627f2c12920090af604890fe81e70af407940f7804e03da7edc61b217d3f5e08790a4985712c46154fc9864e42ea648c62319213ebe2d08fae84f7126c13d40d186ae03421dbc0a7076d3eee30586109b4b18ec6d24faf86a240825f7c2d917dd363e6c782469f3f10b42444f9d8092409a3acc0930eb106e60dc800c9f2704d483d4f8b8092008c1088f7387a634121b5c2a506d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1abc89f86c10c7606ba677c4db0b1e33ba5d2cba515fd2df615f860d0c521dbc3778b3706ba34ec10982d116fa079c05e824320ae407a5d2cba51a5218341a98b7d017a34b254bca97156934a62c780cd14dd2e962c78d29111e0b440f382bf174a2622695c8ef0c1a37b48a14ba5810609845d24d298b1e0334691c8a509fe28ea668c6411947070471a4c9f86e2366c79b4c2f9626302c4c48ac1174709446564b9f83fa0cdc3df902705e92db6668824295eb2b542c88af496bb01140248180964714dc61783b31a1d27fe7f98aaf09360c7c37849cb89f613d4591859116d9040608085851a4504064e5858913fd03e61028100819b03345bf80f8969f2d7427b8b9e8ff72d7427f890081f303e43fd85910b0a03345d183d3209a2d3a5d1c7fb0b2216145d18b4e98b70b8424e8606982f13fc4144ba38efa129a07cc7fb0b22161407c80cd07a2253c35783db07a62ca47f98ba31f9614ec67b8639155d2e8e27f88e0920b2d8427b8ba28d372d8427f8904828b051434d4bbb89fe2e223fdc0cd0ff62dfe1ea8b75894e0b8424e849f0c0d2a8e8888aa28ff703e43fd89178b122d523fdc7fb01f224264848b888ff703e41e880cc8c0f081c0fa80228aaf314c67b820700450f462df8d12870f3ef463e437f832a149a170d0470aad04062ab82e10a7214ec64e40ff86fe0e1a07cc0cd0b3e03e407f87fb090a0f4408085e18c964162080c59f0c0e18746a18225046e040207fc0cd0b3e34f407f86230d7e01fc15d834719450c6e64e8c1681ff033407c86230d7e167c48b8b75186a03fc76b8cf71f7a0c6c2f084a896d313e427f8b688bc3192c6c3907b0b8617841ad822b18b61c7a5bac59f01fe15542fc8a5986b61c7a18dc537200640f2080c101063503fe1b78e6e81f303342cf80ff19ee181c00b83d51f7a34ac07f80cd0b3e0f547f18607002e33dc7de8a5901f22dd42554a5981fe03341e8859f0c0e007c52c83d50d5e3504551823b0b3e154c6a08aa30be6413a48bccf706420b4c102855505f214e464e431f8c3e0c7a334d0e5033a068442740ff819a188c35f820901fe033431186bf0b1219a448b4b75816203a4024873d8ab615541ed86f084b314145fa412d857e1cf207fc0cd0b3e187467a8d430a6e013407f812d106630d46878227045e0964694412d809a14dc30e8c351a1e3fcc1138d2900463ef46c38c9f025903fe0668cf51a86013429b859f01fe30d424d900b0c6e403c033822518b5224644884ff13b12d2646780dd89fe2b92066cb75019a315c06e4753857616847f440dd81ba1d4c5a44ac7924213fc5bf475396ea033406e85811ce21d4c76c905519222eec4338a0106f62b1a82acb752007126c83c4fc589ee2f8276cc64b1afd39c62c7858116ea03740668c5717d7238427f8b288cb7405432d870295af2c342c48ad69793163c5f54b7596ea275a54bc4fb152d2dd62c080dd1ce22dd427b8bc89ce303742c084fb171919a627e86689cdf0c9415f81bd0019390e42184f510992d265a48589180d358e02381809a7f09840f249f989f627e2694cfbd20150a3e354828e8a7b17fc29e8cb789523276073913098fb361c254486d8bfe14f464e827784ee12a206ec0dd2296037411283f318be21b45dcc50d18f921b669f85ff07e6295206ec0dd196e2ee216fc9a90b1e26b206ec2df196e21b406e877d19f712a42538dfb19f5037665b832b044a187482a80dc90db08943be84a9094e3b644364d0189c22ce240ac8150b1e20d2670c2bb215532de0668c7595f2315e242864b0a46062438d4bdd836e1c6a5dcd0c515ff273c2c789fc958b2fc42c78b4095632ac45d784df107d2ac62688ce0943f2ebc27d8b649217136c2c78d00819b44e406685810b16188c801890989ee2f72140c32b00ca0a040c490d4824b0f3c01140cd819a08947ed8a1f227d033689c85810b1603343118125121624aa092c0cd227204943a98e42824b44e42c580cd0b0239c45dc890910ca13640928ac4921344e42c580cd0b02188c3c78d2906560194484892b0c4613fc8014909838239ba092c12518e90dee26c8fc5024b1dc43b7902d2231033609280cd044a187489c858b22822422092c0cd2272162c1bd80cd2272162c738812509b203142c5903509f22ac2092c1252272162c15880cc824b049469480cd2272162c2c78d632241049606691390b1604941bdc4f91745049689c858b019a315c09284d90561049689c858b019a315c09284f915fd049606691390b1639c42c78c750ef21dec33784cd056203140ce8124856313e442341258af632dc1bd812503da07ac14b82b098af089430e832b20aa315c06ec77d0952129c06e868f10db40f41d98f22819b033489c858b1a521b8449940cda27203342c58bc2819b033489c858b218a282489c858b22a2136443651518c16162c63a87710ede40b45679119a06a43fc8a840cd819a44e42c58c5718cd033669480cd223145463ee854321211bee1eb86faa29f17fc6abced9095134a689c858b1aae2ff24fbcd2913ed453627d8b60a29708947ed913f84f60f743574bd38c4644fc5e9513181aa008a492c92517ab13e45ea490b89fe2e02477c90b09ee23ba6b1c61d044a0c9482a81c51ac644c403285ff0bf209147ce8142a29323fc27c8b9ca28f233457dc4f915f5) (ReplayFast.packedGroup 6 0x18343048a66930f1f7466b8a1493073ed4144495386b201ec6244937a10a090a495c01903e24222079c3510b42334c07948e58c122392440c88109f225ea484cd2d0b111646080859111bf2f7457c417f895a1ad40bf489d87ae0f3c7fd481590622d947548a9e901f2bb41af8a9e8943128426147538c06130a2c8c10118ae33aa2c4ccef113a13ec45141458c363832080c14511be0404311878f0f92237c3a9814511be0404311878f040a20542c888df0b12203a46fc10111be188c35f911291bf040446f859f19ee081483485ff0a7232da46fc909028a2fac2c088de92130514080892b121224dc2cf820501a241a430080e0926f04040a2892b22262422495c0cd12230d542d087bf03fa0aec7da82910486090419b8b4a921316242c78101028a0334563859f186a34f449b8ffb2072224427f88a7125221ec4678ba311752396305860d149522465c3898314791d4e0a28893224e13fc2c28b288203333c0a2858f0b121d4c08089fb1dae167c61a8cf71f96162444847538b1216440a287531211203e0a28bbb12551d4e0a288e5101e1d4c2c4858f0c461afc488480f91ca188c35f88e512a63b642c4858f028a0334533885909c2203c2c4858f1db2216427080cd16fa299a4a9c8e512a61c1e2cf8c351a7a1c1a4c1c96715ca2e8c54c49538b12163c0a28911a2662f22472c14511ca167c48889379a7a30d42c484e119ee3ef463e87bd982e1ef2488c14511ca24442c48145126e23c427b890c926f167c69e8cf71f7a30d463e81450c1a37b460b49118b12033447ac8a709fe28f2472c1450b1e1624563489391c21614472485d819a28bc2c28a30901f16242c781451306300455d8ba315ad1ff60ee90308f93039469990f90952127c7ea47c1867604e20a2c145199d1c8e38b8dfb227d05160a28db513951b063bf815b212d1a6e88a8d448aaf0c1c47a84f712210c1e27f8b9683ff2ba427f88d2828b051436081ff0b22163c0668623060e135427087230d36155c3fe883b101e1f2443487ef2216094430d849b0e2e09ec357835f06820dc406983d31e3234940f080228d3707fc2c78591060e135427087230d361f045ba83d307b614dc55f8d87044616fc75e47239766217480d8bd518cd0c1e06681450b2207fc2c7894501f2188c36087230aae0d0472286290ee240b453e8953017a1c5c4c3830713b626c449b43078c521dbc37782c505a2079c6a2911504260c2c18380ed1b21155e4499019186a127c2ab40f98a6e081407c8c5307b60f4c3208fd91ff6327457ac2231a7d1c8e0ff8723019a163c2c881ff028a251429b8e4519962dd41ed83d3157e02f43148771158a40b44a94abf89521c5c55f495398b2254c4ed89b193822e8c4d84abf8bea2a9e88b8fbc930f2bd4553897117462ef24a2cc0914d6261c55f8ba31621051636081ff14ee07fc2c8814509c21b044ee87c1905a13fc3e0489381b6334425647238b22033444941458b2207fc2c78c0f0e4607fc3608aff0b1e16446078945028929de327848b2021251650481c306a6316416880bd03ce060435a8d44828b16440ff86c115fe0d4c0e180cd1c8a29dc4a289a1143640d431480bd0ee205ec37a814495ff272c39181ff0b221b0406689dd11272b1444989330c1a13fc6f6882c958b290427f88aa93bb193c245910c9127277427f8892939716440ff858f181d205678a80f88e4703e439190390e8b0f4c16a8c9c8d8307fc2c889cb17f90a3627d8a4082730d4c06d81bf030204e40bd41ff8d8236d4360828d0c96163c0668623158a0dc469c8cc319561d140f881ff1f7a2e7c40a8795068203ac5378aff191e34aa5cfc1e7019a163c6cd8371095231f425380bd07662e7c11d8c9f085210446ec4c9f8af62bfa5cfcd9b06e23cc42088c9e8e8b192c0668371057632ac69c86230e8a2e7a655c00520e12e7e16f83411bfa088c120474585763b643a28021003601fc6fe474587ee2e7c6a4838d0e892e7e6fe8d870d9212b2562c64b0b422ab400281bd06fd0a363608db50d820a340fe86c1051a0d542d082bb0f7e2e7c14890831696090a485c6c9094d22867a384151b9d0b7e1a0829596960922146c6c1114203342c7828d1216330c3148771205a0a540f38a6f19ae2bfa14ac0cd198618a43bd84cd0ee21bd46cd85a1162629bc560829506b2198a14ac0cd16262b144938cab14dd0a362c786c111420aec2d0828d09b62fc2146c623019a0a5473781f10936186c1b88d9b1ce20d045378d250c1a421c314828d0ede2d2c3778247042634ec18382cb05bd39c679b822d1fb6361c38b4e6f8512420c1208243068204d438b48a18d8212242f246c195f21b0467a83db0b3e30d431186bf195238d445084d509c233dc7de8c7d104213fc3da48a19a86188c35f81e711420b4471e48a1819a228406684ff09f228da71ac64b1a7133be27e8cee9a5b0b44444438189c2136c1c04cef89fe28e25d2c0cf0c0d1b065d28cef1db21b0440ac4d509c22052694d13f07ea130a360c6c11a51294e51d84f714a533be5d286c119de34a6066858f185f30bc5374ba58b1e23bc2c78b6789fe2d9a360cc39174a135427086c119de3b6440acdb1102933be26d84e10b1e242c80d884c8d832e9427084d519de163c0668d2909fe23fc36087ba9a532d6c41386c18c36)) (q (ReplayFast.packedGroup 6 0x26c18e43658c1e0d9248ace0b1579241686b90e086d300d437782c500a60da2298c3c10a62151a468c4f717c9230627b8844917b23343dd81a512292236311886d86823d6a3d5c8a3034a1eaa41dc4791f7120164cd8e97132d1ffe3158771205a1d342978d0d150d1e5e6b38a868e1f03e4365c6230bdb0d040808f5a8b23031448188d11d5222f22a1c3bf03ed0a5627c89d284bb0cc450b80e70572097484182948a7b138429e434b866e0d540fe8bca860f0404435893114f62c6c57e8acc84bb07f4033823e83ef2ddc54389d682cb17b447940f981f2059418380f91b6a07dc6d880f91b6a05941a58db703ee129c43685f5093a2a9a0b2c0f91b6a07dc12e81fd21f20efc0808db102c90d2e30182e909550a560fe8295143907de07c81fd06aa07dc2d087bf0576420c0928b6c860f3bb43a741f781f207f41838355145a07dc073868f094e17d47de822306950c1e1df80f91b6a0d540fe825d0202049484081659986189c3b8874d0d9503e607c90c51996059461c83068a7b13544024307860e0594080834d1986315c6678a990a7a039459d84ab077e150c5298aab14f5150e1df8101198618943b786ef185e2aac4358acd17823aa458d453da0c223140808cc3153218943b786ef185e205427f83c5155624c224bc4d5107d0d3630d849b210234a2183d10b19d5077e66a853f0a79059666590c514e60c1c3d381651c8a040424b86250ee21bd42a181df017a03944998ac5056204044c98bc3159e307c33e82cb04a2057e0af834c83bf0cc40ef870e8a871e9c5fe84fd204624ca24bc83b094e150c667430782ca391408086270ee21d345398591199e20ec4a2830701ca2cec25583bf150e307a183ce450202189c3b886f5060e21f21bcc1f304060bc48914165a18a0592155c4f915bd05966658a730b22157452f8165199d09c645e84ff15350596661810115320aac0b28a7b14de2aac1e28a4482cb0cc408086250ede1bbc0b28acd10d62f04165896506ba1c2c662416586620d3c08086250ee21bd429481651aba079c80481df8bfa37a20b2c64f176a21844c48ac101da0b2c12881df069a0d74385839b124e0a9c0b282708557040466186250ef61334617849714f61fc44a48a291556357415583bf03ce0de464190cd033a246224bc1010c4a1dec266876f0dde1dc43ab8905111a2aac6ae852f0db60efc1e381e7219a1ffc40887971516125c57b47ff9746320c460819d0ffd2a6626a84e1107d297e2c88a731066297c3d384a901ca33aa52fccc3020218946178a5f14f6223658d877b099a1dbc377888d1209297e0808d5d03ce43e452f4a738c36126c38b827b094e035426183f514e60dc40028b331ad129ce1a78331166632c2530c20300960bf224bc2cb1ca2125c0454a5f820233c445b8b7b0c561dc43b786f50dde12542c449f7993a359417e49eb87ea12824b9c3f50ea525c664e8716920b257c4aa87cd1d5225ca446c2ab1ffe0de202cc0ed00b225923d3c331069e180c24f877f893a32c2365c10111de2a1c66245ed89f213fc5b545918a86129c25685ff0c06127c24e80e70046359457a454387ae0f3c7fd84b90a7e07cc57a44b987ae0f3c64e9122892b2e8c817835f0efe057c43a8e770f4d110611182c104810e9645f8de086f7036c0a041259eda433451682d507ae049214dca5f09f628f2080caff02020a6c066858b14a5040657f829b0b1604044eb43698182022a126c8b909fa2ad2080c101120a093210fcce50382087a126c10115fe0a6c2c5824d05424204185d13d1ae509360808aff0536162c06686230616420445f836916ce09341a088611bc22ed2126c60d0c521dbc39a86ef0202033484088bf0b161644430824d17690da62c5910b11dd0c2e57f829b054316142c5859117a5022e37780ed12ca0c2c0e582a101161b2c1b48535092a0e9214dc591019a25c4146837b13d62b5c4b8829b0b22040453080db203612b480c914f07ae12442fa8fbd13ee088c2ba85a70a862a6425c85ed09a214bc5bc84411799150e16886fd0a8622345f64a618c46333458849eb82020a6c6858ad692e3040414d890596ce070467280db043f0f5c63f818b043d211e6078581183117b65fb84fb171d12e68a68baa85370a6c57c437b82022b5c0728357167612ac1eb83cf1fb207cc7e5428d851a298214dcad70b2204040668e4522162bfc14d87ef14e626845359081149a0dec50d429b8202164457f8623053642047468b808537164414d882d09ee211a14dc0cd117e16443118ad722160a6c1a08de112090a6e2c880cd15ae442c57f88bf1c8a193c1a981c30dda12e426c8bbd176627ac14d89710572360a25cc6290ede1bbc39a8905049b1bb4281864f01da324c25c8fd10bda16944b282b9049922fe08390d7093e12a221bc3f1086d21f6455892f10fa234c24c88be96cf04045bf8ad70b1623be5b388ee9653193c8864b1197da16045f94a73819a29ac2c08a7295ff2dfc08048ed89ea23b2508c3510572284256bc5910aad2afe05e8c5895332fb42688bb294fb17d46a48fbc949739e408a8dc684cb3ef41324a2f83ee0f5c1e781fd1fb1272e50a8fca92573ef413280e900460f3c58e4265939612a2079c35105761684079892b04c928561e78d04939739cc6c34987930e132c3bd86291363) (ReplayFast.packedGroup 6 0x2924225893a80c3188c2f6910b00c1048e3998859024627ea109cce3202d07fe42c8bb11d522aea0d0c9b7137a0d944e0415f8b3e2962030c10100c22232091c2d106d23162030c70f024601840af81a109fe288a0d0c8e5020218943bd84cd0eee11c482f84ff14561f9451a8a3d09fa06741b2853314720df45628fbb0c960a9c2cf8bce82bf22b4030c12300c21c3c472810102be084c0e38209047e06840ff859f1dae021461a8cf71d9238cc0b38c9d1cb106860e3810109fe3b240d0819d104908fe38788e50426082408086250ede1cd416f8213038e057c091820500c21c3c47281010c4a1ddc1a3823f123641a47648c0d1f2e0f9464488fc8427057c09180610e1e2394080862504260c0456982050e1e239408081ff0b3e41a467b8c0d09fe2244541826312ae2b7412883e51e4907fe08086250eee11c427f81ff15ca0d9456e43018ef613343bb866d020213fc1b6830106c625848738b2c86db0814080859f1dae021467b826306da1fcc5d187c686db2bf40ce894d06fa0a9c5a143638ee213fc3b786ef0eee11c437a849506022a741b28a90860320a40ce83628427057c030870f11ca040431287710dea084c4618871093222ba0afc1010602071c0af43638ef613345c48c8312cd084e46a806102460c04102870f11ca040431283470426167c76b90690ab6303404283bf0ede1bbc3bb84490ee21bd424a88b111660f947d8845d1c61084e080862504261dda1a3c7710dea21ec24c88ba86032c6c49885110e1e239408086250ef613343b886f509fe13e45a38a9a832f2edc4318b151d522b0a091c70f0246065c6778ccf038e227c45388a511321eac56583e5154e3b020cbcccf0246065c67842df9196231c3d78d4f1191065e0918197038e1c3c47281010c4a1dc43a682df060222f476443018f2e13f405e84f91736430442042df91ca040467986250ee21d3474b88ed11d5065e0e3810102bf20347644123a0c201843878123199e065c1808afb11ca040431287710e9a3a5c40186250ee21d3454383bf1d2e14bc37a8a831ca2124425580bd0596255c56e825102be19f20cbcccf060213fc5c2810111ca18943b8876f0dde1de4337877b099a0c0427f87570dea1d344ba853109f212543f986db033a065c1be8e4b06c60b7c6c942a9833a065c1be8e4b06c60aa413486d107da166a180c8e5020218943b88301199e040431287710e9a0d1c3dd8e970f650d1e08086250ede1cd437787710e9a0d1c0528590868f14cc28888e907ca03b47dd84bd097616c427585090e820e82180c74d11c2248474b88f085bf0aa413486d10b3611ac3294213842608fe33684710b520d942e888748427040431287710dea21f2091c70f11ca040431287710e9a048c56c8b1514be2c3a091c8e50202189409187710e9a084c47281010c4a1dbc39a8afd033a333c5618abd154a2b2c1f280ed0cfa0efc25d80bd092212aa109c863103628a442d41238ee21d3447189291246029447940618e1e188c03085a10576048c1a382010522244416f412386021c3c47281010c4a1dc43a68ccf0246084c11f880509fe0db43f187e910321faa1b6c8e520ca283a11fc883114e229440c88968427276c45487ed20ca2862091c62300c2333c18083410e1e239408086250ede1bbc1b6856d0246079c6ae8987135a279c4dd8ea90fb1048e31287710dea048c62c89930ffe1fdc36088088247189427f82bb0ef219bc3bb84710c2214cc2b78213047e015c5a58287049626d465687cf033a065c18181228adf15bc1f289d08c2326f43ed8afd135d15b62b687ff0b231eec47f88cd1d5222e22b6c88b110e1ea4754888486db0404312876f0dde1dc4816874d13b6287462c89250b2228a2180c06119d60ac62d083550e3e047e1b8800481bb439433480dc80c3188c53583410602080438788e5020218943bc866f0eee11c441c82b111ea14cc2b68a31144e26844558a4d0fde1e34308819720ca067406285b106da16cc08f90af00c2262a158c1010c4a1dc48168687141224cc2da82b08d0f080408086250ede1ddc238856d0e6628041688c590ff60da43de456d8a661a1c2d48783049615b415382870426437241cc8e5020218944ed8a7b0202316405e8839124a31e41df8a73156a21a44c9892e956b1ddc2248f8f165529ce415899311e529ae180831b84020c6a534c355145a314407390c88637168c61a8f130ab60f6c18d4a1d9246216c2da89da8603188c080830110d9249649480c510c520e648180c510710c06667870f11ca0404312877708e20c044928a6b14ce29a41b28a48924b333c47281010c4a1ddc33684710ee21d3453d8a871d2e29045398a3c917b22f46638ca116050c060fe8355145a041c667870f11ca040431287710e9a24947ad8e93143a14bc54383bf094e124424e876907f60c046f582351e1928760808355145a041c7498ccf11ca189450e80ed10c60f945658f97154f0efc54ccd7d07f524960808a8b11ca18943bb8471229224941b28ac695170404491885b161e2bf455e4a738b5239946e24a5f814a2b9a514c0a5105528763b8874d176e02945af469981221a624cdc50d1add02be05790da8ebf013c3af469980661a621dbc029076d264e3068dec928b0a9c71c40f5823603d2493c3251a41183e26a8c4a863b))) (q (q (ReplayFast.packedGroup 6 0x420469887871a4507fe26c8d60833b018405584d909c207fc0ce894f146507fe030910b020202ac0ff8717017a1abc1df8a6f04e331744d241ff89b2067651a84f7148d02ae0ce827103fe0674055860d00c2040431187c905be189c3b88777205a19b418d83630e2e02f435f90170fbe1f143ea883b0fa50d8e24b881686371f2439280bd202e11aa16fc7c90c1a1f4416282df10020df429e42df86da1c920ffc19d04e20674030910b020235cc00a846a833b1834030810109c20b7c18d83e70c4e1dc4816819d0e2e253c05e901711ae253c88589a8833b018405584d909c20b7c18d81010c1a189c3bd84cd0ee240b4311819d12c607fc53c88d883ff442c4e286bf202e2cd408c8c82833b018405584d905be0c6c080860d0c4e1dec2668771205a1c941ea80bd094e405c2ff8c3d06c60da40ff819d09fe320c5b0436992da13e443a4363a2160e9218dc2df00c2138426c81010636253c56d431b8c1a2b5439280bd15de189c3b8902d202e26dc88584f9118d0b7e30681010c4e1dc43a683a122160b7c03083a12216136410a4301936e25646aa8af084a30efc5438b12815702ac18d8251060213fc41382510c1a04041b482cb09f21fd2180c2510602183408087bb06d20b2c3d6425180c21384055810104a20f9c1b1819b151d0d8e30681010c4e1dc43a6836309fe0ddc35783bf150e2e121bbc36304a2040403083e709b213e455043638c1a040412886270ee21d3403083e709b20c0416f88b284a3018427080ab060209440cd904884a30404306830100c2136412886270ee21d3427f83630d5e0efc5438ae286c7018426c860d02022bc41b482cb1509094646383631199066e10583d514d102ae18080610336094200ac60d0c4e1dc481690170ece00d43b786ef058a014c3ab852f0db61e1c0f480ab0ed2030c27f84f907560ddc00a839907de13541e44251a0de183408086270ee21d341628a03017a1c5c25683bf150e4514392825109fe0f6641084d5102509463da84d50f61066e03084e109b20c0430681010c46189c3b8902d033609444a788d684a332944e685b511b1066e30681010c4e1dc4816874d03361abc38b83bf017a2a1c80b888e833718343138771205a066c3c383bf095a02f480b82508603442c18083d908a102ae01a86270ee21d5c29786db0f0e07a43b480ab075619743b044518c1a0404313877b099a1dc437a902d0e9a1144235c7d709ee1f52228c35919ae405c0f380bd095a0efc5438d730b46198c1f6c7f309ee1fd21f3c60d0c4e1dbc37782cb06be0c2408986a687b30184270860d02020c04313876f0dde1dc481683a107b2288435381190226405c18482cb13510f661ea8725094e038c2ff8d0503f2370a1d0c06109b2183408086270ee240b43a683a10e2e1abc05e83bf202e2a1c4fe43a182020e841d2c9d109ee278a1d0c60d058a0da489d4301902201842708301194a2b6a180c3010c1a04041b48b1286030b14180437d8e2e0db605e8a0286d3189c3b8852f0f0e28143b4436399fe1aba183c53719a9022e07180d30de10186030808b20c10b3e68c8a50855730545658c0a80c30aac1838061204a040430682ab0c4a1dc4816806119f2276a155c2cf020218341b686250eee19b436580f906c60df42ab82ab06d10df61b188c4859f0b3c18d86ca86db0b3c3658061040a41a42cf8cf70a7225c21b4c97b21ce2f821b1c2cf0f921b2a1a3c5b91eb90c0616589a6859f1b2c03081011f7e1dc43a682cf05bf1abc1df8a8711dd0b3e8128060859b0ab400241a3a19e2a1a0b1d07b024710246e940e18b3e3f8a068c0e101a10186045806120c104862d483d908a2173a05fc91513090186030808b8202188c885886c80c30404030808b0e1e0f5455182e104763d6a045c0610e1e2394080808b017e058c0cb91470c4a1dc43a68a87077e25d401c87570db61ddc23881a3024610043bc866f095a22fc05e82cd024213e440342cd9abe1eba0cbc8c709fe2b720b1c1010e1e018404580bf042a065c45f82cd09fe209c45f80ed033a19f4730816303063972166cd5f0f750aa63dc84fb0f6509c613884ff09f2208a138c7b709ee1eca128c88b09f2278a10ac1ff09fe13e45ab41ff855e23ea0cdc9e711fe16d441a412181da19f4090819b0da5065e4728196834714cc2d883e70ad5065e31287710e9a25d45438039077e1d5c36d85330802129c2568491017a39440f182cf059a068c3fa84f90f59048e29985b3042902fe545808b0a5a1c3c47281010c4a1dc456583bf094e124472882708117018438788e5020218943b786ef032e02fc0458b490c4a1dc43a687570ef219bc3bd84cd02462b1c31287710e9a25d42978a8700720efc39984010c4a1dc425384ad092202f43b482cf059a1ef40d1c6250ef219bc3b7873501da19f425d812103460e9c3af412392de2bcc4808837176206744ba8c83055102fe47286250ede188c1a080bf02461ffc1d287da817f24044f48993106d022e38788e5020218943b8874d0ede1bbc0cb873300c21de4337835503fa1fec0ff88cf10161e445868975150e0efc01c8251017a02fc17d82c301150946076812100ae2a8a0ffc1010e1e239431287710ede1bbc0cb87fb03fe07f41aa874d11ca14bc54383bf219202f425384911ca21fe486088ba847f) (ReplayFast.packedGroup 6 0x2074149850f1f55087e7fd821e869711dc23e882c847f20cc11f43479df604547354335866a158c2b28f4a866b3bd42b08f00863b389c770826d1e390c2615f824886033b246fa81111d250b7e7c48f85084e3792165cecd1c1e09b477542af87fa37aa14fc54b0f610a4e59e8ec7168109c65a68b5484d331b46314257989e374a128c5bf0aed09363ca806701ce0bf211fc23f09ba133c41e423f90aa135c5d6421f993a0bda105c477172907fe2438f5083df397c1a341e39dda401a0e7c3351fd906ee30a83390c5d06863788ff3155d067605f816996e213e447c40d996ae13e447440bf89ee13fc48940af96d223c2030c06109fe0b2a030ca9309f222c2029c60b200a13e415740358c16356c0314015806a005451f84f714ad00d601a801500c2014c0ce9060806b01846658035002a294a01ac101002a00d438b86af017a0efc138403580a600540308101015e00d43b8874d150e0efc25680db20c102be0ff90608157079c2a44053802a0b3a01ac6270c1608fc4cc4015802a068401a8061033a331201ac37700c2042400a81bb0156276c08087670c1a189c3bd84cd0ee21bd405f860d0202189c3b886f50ede1bbc1628a030ece00d4029844b03d21e244a8835f1f6e422c33583090526095c2ca86d70a5a02bc84840ab802a2c3c00a8ae7039e05a400a8ae70376018406c80aa839f00540dd895d0202112c4ed41bb802a33140d081bb033a01820ddc06103fe068600a8b7682d313ec5824015802a018476980150c1a04043138771205a1c5c05e90171c7902ae27f84f711910056055816900c200540dd80d90342037c39288d709aa08520ddc1a10156005403080df0f920c020d0c0ab002a183403081bb034103660e080d906ae06040e7817a8377040406f8f0b03c50686306810101be0684785826882d3018400a816901be082a0b4c01506aa183403081690202037c87681e303ce1e2a0b4c0150c1a0184080816919e61e1c06f8d66832f1b6c6fc86d1053e351a055c015032e018405581010c1a037c25683bf0f0e12a424881e3041606740dd860d0c4e1dc46568e510b2e3e820ddc1bb09fe13e454941bb859606ea0f1c8ef01be07041ab9113030205ec51781cfa0ae3ae20ddc8b1174621ca055c01501561f2467540ab8202065c00a806101be02ac0dd834b049a2e8c3b5897c8377183431387710a5e2aac1df84ab116e124472840ab820218340cb8015015609440b4c0610b320052055caab0156357200ac1690376005403082df039e271c6858888839f136c26a89e482d304040308197002a06ec0e7831d0a2218343138771205a405c05e876703ce0b143bd84cd021212a410f87250922078c2ab88d7073213541b48c8302d207ba1ccc72511ae13546da87fa863b18343138771205a405c05e8301951a1c9418084db09aa2d62180cb2109a22c920e7c197002a01840ce81010c1a189c3b8902d202e1d9c01a82c50ede1bbc37a901909222a540f18769205e3edc84585350152073a0f7c60d0c4e1dbc37782c500a61dec26687770cda1dc429486e5190617447dc80a10b5a16ac33041bb802a01840dd81ef05bf067414ac295112907be4ea81bb802a150430681970202189c3bd84cd0ee21bd4030810903de14440ce81bb09fe13e45a38a92837706ec47c82cb89ee22d210fc4a90bfe41a20f7cceb002a065c0808061021215040ac8a9503771d9c30686270ee240b480b8035058a1dbc37786f517460d7c8178cad061202b40e681ef0d8e032a00ac10100c206ec16f821f11de040403081bb05be087c30686270ee21d343b78109002a0c6c165831c852b13fc14a421f8c1a036c10f84ad199e0efc26a878717690b7e080810905be068630681a083770c0461783010376018447781ff81b6087c0ff43018c1a04043138771205a14bc1808e3c837704040dd89d6863b221427c89aa8603405c87f86fc85bf09a400a888884d330a427f8b7309a22d6a128ca97174621e20ddc7ff13a9068608086270ee21d342a18ce4832f0ddc12881970202018412881bb06020e640d083a10a6e0e6430681090202189c3b8904905be13542fa849d1eb6343c7e78231046a08b47938f2f1bea3ba4149826906390e86030825103760e6418081011b6a068630686270ee21ddc82484710342065c16284d5074213fc16f8ae915ca124455b43a191a60d94467439987aa1c9425380cf18b50c06180837799960182180c251020206ec30686270ee20b7c2ff849d093e181c83442dfa05a12a416f80bd09fe405c44342df895202f480b89b483770b7c128806101be12b430683bf02020c020a1c1bb02850b7e12882de863714bc895854685bf040430682df017a12b41df83018f0e451a16fc60d0c4e1dc48169017110e13e44dc420b841629a43988d3307b63fea128cae100c209440cec19d055718fc6bf425180c2332c080806115c2036c10f81ff0602094426a8cce84a3183406d86250ee21d3412884ac83ff07041ac818100f62a2480c419d8382406406d818102f612b40c583db02763ef478990568157079c1df90cc80c302ac03088c1105501860ce806109c202ac5a886af077e42044a782aa833b018426c8bc10157067405587e509ee1f9a0cec19d00c2138405582df03fe253c44d42df833a018427080ab020207fc51986af077e)) (q (ReplayFast.packedGroup 6 0x39c34781e50046053412e83a0837717dc1f98752829b0f3c64e411182223a22086c07d067204340058202821b01f419b814d19fa01f40a681bb046a1c5c08684aa837701f419b907b029b442c245814c82ab2e0c5eb414d82a601f419c800b199e06ec0e783711da205340aa41cf80fa0ce400582e9029e0ecc1b88ed1029a077c1fb41bb82a601f419c82df11cd055638b84a9029e17d430183ba82a7002c00a414389521c5c086c5f51ad903e643f84f912f101f6659807d191501fe00a8ed080fb002c03f835700fa0b5407c8c57039d01f60a1807f0c8201f4179810d0096054c67b83a482a70e340f1410d80fe0bcc07c807d01ce0bb462b86af199e019c0f1802107f609a2070c6af047d01f603e80f918ae0bf403f407d801601fc31f81bb002a3b441b8807d021a33f438b863f0376002c45f815307cd01f6005807f0c7e06ec07c80151da20dc41af800b0c7e06ec0708ccf0d5e0d5400a835705e6039c86b903100ce01f47e781530f96217c41783c505510436005807f0c7e06ec31d82eb00960354892815481f3043400582ed200203e2086c10d054201fc1aa83cf113a12e40f9800b05f2110464e42a180fe0a8416ac63f0c690a86150835f00fe0d5417982d485af00544ca801518422b4458f849914fd0b56005844101ce3412101c5b9002a0dc4101410d85da400408682a1801603e61b880f8821b043403f82f31915043603f82ed0542002c08682f70287037c83d410d802a3b441b882d50e2e0be40a182d7020e043216ac2d501be05521afcc5509550bf6005801506ae18fc0dd88f684073b4410142ed80fe18fc31a82ec85ef325417c42ed801601fc1ab81ce85ab0bac31d8cd501ce035434742af9eb63adc0898e7e810b0dc404242a99e423b941368e2a8543191c0dd429f8ac61584781427195722c2c1af8a6480ff442c03f424d8f26091a10fc24d1a06087c7c3840b1f05093685684071f0a10347c0421f882e10147ca42038f1e42ca0f1c229048906ce7d982ae80ff01fc06f90fc82af0a8460d415394963cda03fc07f02a607cc101815705ee285464e41578c060bb4254415380fe09c417a407f849a01fa07cc5b9002a02167688e5f1e7501fe03f80850e9e07f450b86030bfa17dc07384a71666055c66781530d9203e4345814e82af191c72a41538016021450b874f0c0617dc07384a71666130c45f806b07cd021687e807f00160dc406a80e702ae129c0d983dd07660214002815302aa32ec2f185a482ab00541b88ccf17c63b4479b84d716c63cca0a9c1851fc20e6a042c07f01aa055c25380e70366002c0aa88bf00d602142f183e6810b02140a983e70b4a32ea0d9c7450dc5055e301877e82ab01fc005834502aa01ac00a884882ab064c69c85250c96122a086c10d17c501fe0aa874f03fa17dc126907d05aa285c00581c701ce32740ab86310c7a01fc7674157890e0b541d281e30bee25ca0aac00b02ae178c0e7415386e205340a981b302aa057448c4157849a055a0e7c01511ed055e17e81f30406087c00f8fbd0016071c0e782f7095617dc0428157076630cc2618106839f07cc1018fbd00160dc40e382ed075601ac6c881cf07ce185c14f850f0d42121c15443ab803e002c08382c1000a44b46c742fd8016071c17e82f5145a180c2fb82d513ee073c12683ab00d5073e6c88371053e129c1d98487039e130c28783bc87cf005443743aba1ae130c1fa83aa877b1a847ba41e3803e041c11f806b03c6333a154c1cf1ee9055e6c88371038e055c43b82a887570b0436f43a5845240c21d0c3f107790a861508846869f2e6427f89348663047475b400b8662002c1a790fc873b227425543338a1e0e647ac400b866607cc198800b069e1e9c06a8e7313ed0e665ff8be90a0a2f121c4cb4311010da626c84df16b10cce1989007001609c644e8eec80170cc400540f9a10e0a1a005c0f906661e5400540f980160d3c17e803d0666019a005c00b204a03e2086c10d1cf1002e1a7833106d217f417a81fd069e0cc41cc864f06d217f417a82f704e2002a1b4c3990c9e0cc41a78369037a0e8a1b4c399073a0d3c1c4864f06d10e76198834f0732193c0de839c8017001412a8e170456002a1ccc3a1066203e41a7849b073207cc101876d043d0e6607c849b07420cc41a790070732129a1d0cc39090e0e6e0a78cce873329845994377a1c60e6a1b4d1050a550d2e2798dee85bf0d2c16f8429083a108c6f142699bd631b4639826886970b7c1a5841f082e37ca1a5cde7084a3e1a184c13d169503e688580f885bf0b7c1848419083637d2184cdf108423e92157cb53165e11ec59f40f9866203e2149cf791b7a319212ec603093a095e64e82fa81f30ccc1a7824d01f107ee12b8f5a83c7143c0e786a11f45073e1a5885308f2209207cc34f04ba03e40e7900705fa17f438a81e30e8a0c242d241e383c6073e07c81cf037a1c020e7c34f039e01340fd825d01f2073c026807f0b4a1c540aa8005003a385c1c481b284e3443c84940f9869e03e480382fd05aa039c10f82710766333c244814e84e3078c07ccc3901f1073e3d384a681f30ccc07c81cf047e0814243878f052637d41388e03081d03e607c894b11ed08fe11f881c83f707ec1e9821e84bb0ccc12e4271903a16e41388fac85270a4c11f82ae8527) (q (ReplayFast.packedGroup 6 0x126c5f7870485ab37ec6d642b19bf60fea154c0e31aa212aa148c2771395082e3018316836706cc5fd820b16a50976024821084af0b646d4424b837a42e20fec00d030a32f20dcc2d904420c5a0d2cce501b6328a0d0c1911e7101ce005810100e505a63268eb280e701cc4f08a45153e18342ef8b9280e713ec03989f91572299430685df17f101ce031864f038601cc055c2b906fe2cda039c0630386193c05585410b4a3f4403985268157018c32690d301563acc2f2808d029502ae0d080ab0c1a27540b4844b0bbe2552055c0ab1349068603190d30c9a070c38d81a11d66254c033814a8343018c15f8b37031a0ab20cecf6b0ad23c120cbc52d1f7505a6225898e8157112c4a440638016040403180ab13c1058e1c690d0815713fc080889500c702ac029c053011623ba029c1690016014a030c2c9032d014e14a8163019a13ec27b806100a63314031878680a70efc54682c70d5e014c1b684ac82c7005409cc13919d5057e112814580ca091209cc08b11de04e4192864f028a0dbc36a4145827203340b1844b110104e609c808b028a057c477416589b2264a0afc58b0aad05160af808b02c60d34661814482c7002c14a415f8016022c6988295028b189c3b8876f0e9a23bc8308cc5058a0c6a09cc101057e04e42d083511f5e33845088b4b126d04e615f808304c20e22092cdb90e910166309805881b3418c67a40d58a062c9a05fc33b037102be4df8c3e811702fc00390bd0c3a14dc62982251a8a18e45918fcd01dd001e57c8125017e02bc06c80d50202001c04583bf2006324431387710eee1d5c22484710cda3a3c03e813902be051209ccbc116a230547c78b92800f036400381010272324431387710eee1d5c3368e8f03fa058c0afc1211f8904e680180be81ab070468580db095a035435a813906f503565df80d48273122c0c7819c81af035c6b140d9815e188c2cf86bf090a1782057cceb000e04e405f800b0202059464886270eee1dec33684cd02be04e4057800b017e059408080d91922189c3bb8471034213fc78888d7120e0d9449641a1965613fc26a890282cb253c07040af99d6001c09c81010c561dec26687770cda02bc0afc3d5094e17fc6e185590c7a22042ab81a5118905165b28b8d06ca2cc2057c00b017e038464880af02730d24005800720d233ac2fc815e81c317bc150407d80fa136426a881e80fb340441f4007824a001a03dc2250289001e00382b904ba01ec31186bf14ee02fc09c883301c21c5c1ed80d301de1bc431c855480f7097403d807d03bd03be1ed83d3034101f612e807b000e02fc15f83d10496126c1728dc107f101ee003825d017e002c15882bf07a20a8403e400784ba02fc31180ef06a61afc00385a305120a4403d808b07a63f2c7e481651066126c30f87170f4205cc83a400784ba02fc311813904ae20cc070871707b60f4c06981a100ce001a09cc327027103be005825d055202fc03e80ef0541083e10784d109b62ce2107c20f1681097657c825d0dc202fa166c36f0e150ab60e183531c31097667580bf04ba350c19289dd044a1a6a12ec0bf055a097467582b1a1e22ca212ec0bf0562097485a42b1856202fc12b8af885630aa405f82ad80160a846488c69015f02bc2ab42a99f9202fa150c71704f6126c6fd831f01d1097619280be84af0c94863424b951a0362107c4d5175d08261c78642840b06d485c41e587b2138488f40bf95f202fc00a910703ca0494245420385720ab20fec8d11725079605f81e506a60052045cdc3011631e20f9c6b51b4907962cf871f0bf241a20f1c64f21ee149a0e7c9cf08f227820b2c2b91b6a168c55685b9059902fe00a8c69001602fc092810102ca0a5483080d90c1a0b141be4165852a418427f84f70c1a0b141be816481b3036426a88d682cb236c26a88fa817f33ac2ab8015001605946298641017e23e427c8747039d0596092800b1a6202bc38b9061157e0a52057c8d703c60594057820f01b1078e27f84f7127a24342d4890e83bf0e0410441cf946e274c4c9882283772aa451083e51b3d06966418f0f1f7106760db85248337187c30284c9061e00120b1c96b15da2e348738b9282a70f0c0cb414d9e92058c7a1412587aa0b82086c023197202c426340d5891633a2068ce071c3a35dc7088e0118ee38b2039c1950009002e039800b0e86067203ec8d709c20d8a039c3210017002c08680d51952066c488400b801601f419c80d5021a081400a8ed120d218042cf8cf71a820dc413180d1144a265449a8ffd173201cc70a40d1840a0342086c10d001603541588153001601f419c8ad11822265416b8c2117321bdc23a859d17d10436005807d0672005476880d5066e04945ff810d04961efc7fe4125801601f419c801515d62c22086cad110de29fc0d286f31f6d035606a87c9001601f419c80e7802a0d3a06ac00b00fa0ce400a8ed106e2035472f85b902ae3df206ac10d01aa07f41aa8125001601f419c80151da2039c19b8bc510de24d45688b1f185a29fa073c10d01aa07f41aa83f30c36352425081bb04ad035603e837900fa043406a860305d20e7206ac07d021a035417780e7044612a425683d71f79039e25484ad0bfe127424f83d71a7e008a06ac07d021a0bec06a8223046a053421b8c9c81ab0bec086826101aa) (ReplayFast.packedGroup 6 0x46e1278e0e821f12bc1fb40df81be3be477d810f064a333a087c10f01be405408780df0e06043c06d80df1df21b242178e0f080236cc00682bd0cfe10fc04b8efb02363bf423285150665046e0c48ff8821f043c08d41c9896212d477e816b832639aa087c0df021e0f542528eff08023bec77c800d095e432c0b581c91dea10e40058fe51c760bb20e4c6c91c1e00341f98327039105ae86580df021e0f5477f8efb1df200340b58d4b03923bdc2298e0f02923aac28d884d109e160442a416b81a6432c25780df021e0f540258eff08023bec77c800d085e05ac77a82ed83923bdc006909f08a61c7470783e30292139428d8eaa8393209c41785811051043e77d8ef9001a3bcc77b844f104a146c28a83391d55037e244810f1de63bdc1d4800d08023bec0e480df01b6093c707803308ae0f2438683ef20ce19fc15e8db308623f9477a8ce71cd5072608786af0237003428786a11df9043e24484331b6610047cf8ef51df6012c77b810f1dfa1234176800d19da427c02e87211c1e19fc3cd901d0bba3bba087c3ad001a12c438c805d1d5605247074069825204ba02ec4130e120af2006c00d1d5601746d98185068d017602e8ef9021204bc08d8e4920f600f4218800b1dea0cd40068eab02da3a6477983a700aa3bec0878e0f006601a44e581c90312061477e8e6b185602b4853433581d202de05b84a68237017477c8109025e321a087c00d1d56043c0068eab010e046a02ec33500ba021c1a6433580ba0034755810f82e6392419a8e6b021e3bea1a6c05d001a3aac08dc11b0292392202ec33500ba0d1c6d9405d801a3aac0c48efd03063a6419a8e6b00ba3bcc70781090082019c77d8401085e12cc77a8ef708a6113219ac00d062f0614755411b823636ca105c4251df5017602e816188323bfa02ece0f02c236cc22d8033001a3aac1a6805d184a19dc86c84fd0cf10586707820b007e00f47668e491dfe151422d8033062e003475586850cf205840c18e98841700347558eff0212019c105834d1c1e08e4766854508b600cc18b845b012e1a1439683350cf10d36232833983123bf218bc7110799082e77f800b1c1e116c1df809708e63bbc2e681ad09021cac86c867902b2247a0d6c4611ded003619c818b001a392408c8efa801b064c08483171b6600f4033800b016203a410581991dfa06b409784a51df23bfc2928519069a29540c88ef104e20034358810a869b041c19680cd17fd06b605881090d5e06440d68106841710bc05cc4a70d5e082c05c411b82363bea19ccefb022639aa19bc3e309c90cd627e847e8667117423f432989623bea193c4531ded0c962118efe864310a477f431f831e3a6218ec6571dd50c5e08e8efa862b1b9c80b4313800a190a187cbdf09ee2e2a07cc0f91d090bf6097813d05f704bc06d86c8807700ec141879b0a390be624482f7991e122a179c40107f9006600c8d8885df0f7c177823304720cd47718eff0b963d82177cdd50ac2374a176c4af0a1d0ba605484f30a0d0b8638b8b38859b0ac43b342b58402022a158c1e701150a1625884b71d25083610681f9004509ce2f9860120a64142134cf09096639b212ec05500de119c85b424b8496129c11f8c750ef9092e11f824b11be1df2125c541047e453c1128f2304ee0ecc1ee900b085e052a11fc073002908ae6e884f31b39081608981151b4d06d60f581b4837307ac346418181b60aac0e08180836b002c4d14045808a1e6c86182850a3906c6230844f062505361fc8ff71a2104e68479067096e11b46b88c8481f327cc74340f7877609a204dcf7f1c6e046c0878d94800f0c9404d81b1041640ec19281b10136001c63482bf0f2a091a003c09b02720f440038795064a06c409c80cd013603e417483d1000e3bfc17f82471ba609cc78f836120ee19d416680831c5203dc0da84ad056205320dac551003a0e4475b41b181362dfc192809b0652089409c80cd0362001c115824a836308fc7ad4139864a04e416682e102730ca4192823f066503e61948325047e0ccc0668f5a81370c9407c809b150206c409c820b04ee03a4058836f062904e607c809b06de08841928a810362193c36a825d02720c945408329069d06c625484ad0bea127c1eb81b9125503e619280f9040a0afc15c820b095206c41c58ceb0b4a3f420d8c32505720c540c58185016206c41a980e3192d06c619488f701d2012409c40f98362081411582210572026c7e782b505720ca4192903f0272143c1cc831d01f106c610282b9064a06c41a981b502f606047e38e048363081411583290361082e2fa820a840b0c941028cea856b038c4e541b180a623da04dc36f0136193c194832505fe1b5415a800d057e149c0c78193197a0c54493806b0f1e3f3c75b8dd31d3e06c479c8e7f1e3e02640568c26856b06f404d41fd9dea11b477e41b187fa17047a4846f1ec1026e194809b06de0c9411f8b4b1c4a06c481b85c5057e3cb404a82b481370ca411f83251b9e07f481b85c5057e3cb404d836f056b3cb41b982ff1e6e0a5c15a86dd0df20dac2e18f5c83fb0dbc0d8c325044a3bec30e81b90aba0dcc17f8f37197a07f40d8818b0572097c3678e9d0d4a3c6a175d05d050d0ba62d182011992420c65742e59ee60e1a170c64f0ec60d3a16bc2d70bdd069615581a485af))))) (q (q (q (ReplayFast.packedGroup 6 0x174362802d034e099c77783730f2500be0438ef11df63bf40cc8ef700de004c724800d0b4e0a9404b8ef30196383c017809302ce017408d804f1b6604bc09e909d1dea01541d690990d9a0bbc35c802d1ddd013e02780de8237004c72480cb1c1e059c04980971de6021c77882a51df63bf477b806f0802046c6d9804f082642dc77a83b70d6e39aa08dc4010196383c02e8013012e3bcc77d8efd033203660208067027a42740228ef48197025c7798efb1dfa066467680cb0802046c6d980771df21ad406c86c88237011c21284131df23bd4364817d1f3d032e0438ef1054a3bec77b806f002639240658db3009e00a404c80df92ee36ba065c0971de6021c77882a51df63bf40cc801319da02dc77a805501963be435a86c9086603661ac8d8d0a3a1222065cef700de0034050851b00d2198205bc42f0d6e0c22021cef70752004c7248037001a0f24389869d0196056c02140ad88ae313204bc0131acd025677b83a9002639241e585450d123b32048c0130959021e0ca8efc80ef3bec0098401082e102c5a58ef31dea01d635b813c80bb004c724816700b901c600984a880d3056436440119dfe01a46d98011048901a6133805d00e2004c2198041025e01a4165824100ea0b040e2801d1d5501d62ed81d500db0e34891406984ce08e4777826b06390046008805f88523bea02bc26f053217243aa401180ba00446d980570866004c38b910116723bd4194818f1df9015e0088db304723bbc04a80131c9200bc02b826700be01d202bc05d0022015c6d9405f8026392474c800d0d0a13bc3334057801604bc219804d02c607d4172401180ba004c724802f001a015c15e85af0cea19dc33d906720b60f8487480110cce3a62008ceef04ce01340098e49001a017c7808069197e3bd41f58011019501a6780854f1dee01a477a842d07660adc7ef4069875a0faa02fc00d0bb20b04246818306e614440d58eaa80bb004c724805d01523a64053807680bb3be422e8ef9012e004c724802f001a1d92016c09f128500ae0ac8086804f1b6412981b08027037c0158e6b002606140c985248027017477a80271de633b400986af094e17d43018da3077636cc200802d00bd004e00980df049e383c33d83e1005639ac288800d030a3aac3ac804383163a62015c02b004e02da015c0271de63bec015803d883a3bfa015c05d1dea009c0098ced00da3a6401580431b6600f400580e90d5e129c2fa860300ca0eea021ceab004e3bcc77d801301be1444006804300d100ae0138ef30026037c0488efd0a3e3be417680ad1b6600ac08d40ad807a04c400580e8812301b474c8efb01be144400684b308864252036c183031e3bf477d84b300ba3bd40138ef301be14440068eab0a4a01b46d98069066e19ea036c4310d5e2ce2034c02d1b5d01760138ef31df6037c288800d080a017473584b522061cdc84781391af60c7c77e405d804e3bcc1d38efb080a00340c28eab0e32064c77e40438cf60f843ac811a804f3bec009800d004e3bd43648e0f1dee010c6d981c900b9010e03680271dea010c77c8efb01be10cc0348e6b096a2ce428684c480db009c77a8efb008b104477f4043804e3bd477d840b01be144400681c909ca1cdc833834c804f012c77d80df0766009c6d9842f00ce043c0218ef9064a266c59c4027804e3be4021c42d094a3f7c880861b0096037c6768cbf0916192c06c8a0c804f009c70783270057003477d8425057a19fc21f809101be14440d6847e804f093c009cefb01be004c707800d004e3bcc0158ef902e63aac2888159014206a4361843f082e06b423f844f1ded00ae0138ef30026383c0b98eab01be0564288800d005636cc04c81a90d7a2b248758efe8057004c707804301be33b4015843105ee0202015cef5004e3bcc1d38efb080a004c70781731d5605dc021815901be0034676808100560a0c28e87191df900ae1338511001a33b4777809f03521af4858850118563bf4022851d1d9a09f401c8eeb1dfe073432f40278026383c0b98eab0086056406f802702fa00ac17d8db280573bd4288800d013206a435e83e1159201b4766802b08263bea036c6b519da09fc13c80451dde3bac0fe806c804f3be40138ef508c6004c70781731d56037c288800d02b2028477d8525081605440b540278026383c0218027025236ca013c0131c1e05cc75580df0a2200340ac8ef9014206a435e8ac9208a082c77c401381be056428880ad1b66009c75580131df2082c048800d0665004e0138eab015a36cc0098ef30096037c77d809102b21444006817d1dea104c199c683057905f62169101068a32fc35f848a804f02b40ac80df02da3a6401380b9830a39aa013c00d004e147c77e8efb212a1a8c839865509e63bda013cdb31df23bfc013800d084e0c9c1a340ad81be02b405c80df00e20664292852b0c7e063c0be4151835212d419986b8825310bc06d80668173004c77980db025d004e06f8013012602b60db8eaa80273bec1df8159002639ac0568db3025202e2056c00d0d323bda03bc18b1cd5004e019815901be1444006801302da3aac0d486bb21b20d42009ce99015a00cc0ac845f00ee1a04009815109e23bda1a8c07708ae3bda1a6d09f1ded0d1e15e80910d2d017e6d9800d00bd0cce833908f07d2004407842ed88b6) (ReplayFast.packedGroup 6 0x1d340438cc4812b085426a88d716fe23ba03ac1e700e900d6675820f012a00d468b84d9173613dc1b440359a1633945bb8035077e00a45e3409589f613d42688b56812725d400581eb08d502460058340811303343134087808a25d203bccdf03710156323805480eb0cac0af40718a7e44d2037c32b04ad01a631b82d680bf0ac43ee405d8936022c38b84a7019e008202ac64904e1013e0278b39112621740b289c8809f161448b402d805a251a022c1e700a5010e1a9817e807b0f54392801d80920cd2006c01d001a39d200ec01d001a1c6a00ec59f0c96007435f85e30e760c1411b8670803b167c3258349003a002c0ca835b06250076286859f19ee00342a085c5025a0cf415f8c690e521afc85182070402078c0ca81930b8602fc033825f045a157467a9101003a01f41a7401d81a20a4c00e81010b263ab475d8ec51d82387c289879904b900ee3b8902d05ce0a52006c189196a00342cf8c711fcd00360de800d0402192c29184850076002c1ad403b8d7e167c32583050076400464086708077192c2f9862c801b167c325873b0b3e00f4006839300160aec83485f9007612147f386bf06b500ee0c48cb4801b00ec021803d1a86167c04585551a8214ec7ef8187030a09cc114800c8077192c01d836680870afc01ec59f0c9642a201dcd430b8500de01b8e31082635e201bc411085235d2017c82f21ea1f0a016c1b514d900ae4ed802982021e1a010c3d30c0d006e010801b0421004e6ef81111d7d004606a8ecb1a6900361878ed1043a3ce2004c00d0026392477b80091d5600440168db3005200ac20080971de610b477c809d00b619dc82d802f08a6383c3648159008e05bc1cb8e98805f00340168db3005610040098e490052004404b8ef3085a3be404e805b0cfe10fc77b84611df60024755847f0a2a0ce2015c02f0056004c393402f80220fdc1dc8070805700441d9810f005a36cc6768eff005e3be40158e6b0076383c02f80131c92029c0168db3001a0af433a908f01e100be0048eab017200340168db31dfe109c0098e490052027402d8675211e40aa016c02d1df23bec77f84230022024421783b3021e004c170402d8022004c0488717220100ae00483168023002475581851cd6004477a40278a3e1222008cefb096a004c7248ef7001a40ac3558721008a427a004c00d0012004477c805d0142146470780271de61b240ac81a90d7a00ac00480111df2146400680a100ba383c0138ef30d9205640d486bd2142011c040802f0332004c72483b307ba05040c58e6b1fe212bc6da8e028057004477c8ef50056102c77d402b9dee0eb485880111df200b486f40278022017470780091df2146477b8469001a113c0138db302c2028423f872f07c200ac0d4402f8012004477c851901423bdc23480131c9210040178ef3006e0ea422786fe805f00f477a84010022017470780091df214640098e49085e3bec6d98069005d00f6200801100ba383c0048ef91dee00341d6803d1de63bec25890df0e3a0f840348664807b3bdc1d6800900223be428c80a108d2113c23f872d005a42c486f402d86520022008c091008639ac0098e49001200f47f890a10d7a00b4006804f011206a4288801108021222027c009008639ac01e80131c92029c77b8469033201bc00683b10126026470782fd1b6500f625784b70079010e0168ef7001211a40098e491df6145c021818b05d23a62021c4af096200f68808ef480233bec0168009002639240068ced0a2e00bc6d98433002206a40498e0f007700ec364401199da1aec86c80110d92004c7248009005a145c0178db3086600ee17c86b4802306640098e49001200b428b802f1b6604bc09e8e0f0d8a00440c58178802310cc00888dc805f00a46d78c13024d00b60098e4902b2059c3648e0e8013066477b80131c923bf477d800908ce118477a8ef9005e00b46d980291b5e19d4847803b1de610b435b83b31cd6043c7f8403b83323bf477b800908ce3bd42308ef9005e3bec0098e49005a36cc0148daf0cee0ebc1d483c9087a045c18f402d83323bf477b800908ce3bd42308ef9002610c40168ef30076130404a403b802639240cc8ef7001a39ac09e80a7169602b4707402f9df6004c20083211b6600b401e8ef2805b01d409740099df63bf40cc8009064236cc0168ef900ba01dc707402d9df600241908db308023bf40cc8013012e03647794009805e3c040438ef11df63bf477b806f002639240048db3005202646d7804f0cee19ec14b829d21b20f8477780cb031e383c74c827502b603d435a8ef2801300bc78080871de23bec77e81991dee004c724803b001200b414b8eef0472063c0c98ecd1d3204f4054815b008604bc77f8ef30a8a0ea472083cb07de1a7a021c0131c923bf40178f010076063c74c815b0152064c7358efb0332003477c805d0a3637fc70781511de602dc77a40099dfa066477b801300a2002402a8e6b1dea027c77c805d1c1e02dc779844f0085027e02a8ef500a239ac2608013213a10c404acb4507ed00ee77e8ced0142024c04f8ef91c1e3bbc2ec803b091900b677e802f1e02021c7788efb00263924016815b063d00b677b806f225e436427686b90196383c85b8711001a198401686650a223bbc77c8dab08663bfc04a8ef28197004c724800d02ce)) (q (ReplayFast.packedGroup 6 0xac80286290ee240b44fa806917b2022c0f3806f8fba2aca034c0ad001627d442580690182031c02e8be90056401431487710e9a1e8c2c78b710a9202941e28e970a6207a45f0837504961d745f38479127a1e04215829908de16da034c05d17d2002c01590050c521dc43a689f50af640cc0f385eb01162f645388b7080bb013c02e87391c262e9c5f083e5109600ac52d80ed014d0176064804f9a0e2f42015c02b1096138426e84d717d22f440648ba6805700ac5f4833f1cae40045d384cf17a100ae0158bd909aa01745d3402b88021504015884b09c2135c5f48851174d00ae01580490056296c19f8feb19362f845f3857f009d00ae034802b17d101a626a8ba700de1c12027c2ff0092002c4fa833f1fd62f84296804f18820efc25384ad092202f4145404f97c21d2c3a884cb0425012611f8be8807b296c01e8be90b1e112c4bd8097174e183c5f2403d88023f047e1832f0c8a01a45e88be7174e11f426781fe807334545f04037801627d2017ca13128a09b476a402b8c32353200ec01d06760cac073401d99d6001e178800d007a08ec017801d0aa2001c01580ba803b0bc400e400785e2003401e823b005e001c245807c800f0bc4006803d005e001c40b804f11cd00be1788dfb001a00f411d802b045a0c3418383f704a100ae11680b6800f0bc401e809f0476150400c80491f7a1a541868dfb066a154400383070eb6024405c8aad01fe0e54116808301260a4c1fb8817006e00ac017400780920bc4074803d013e0cd42a780b50aa208ec34a81e70176001c0488311040200e2003c09f000e188205dc2f104761a540f380e101222ab41168039803202f41a781010072024405c80ff0126098c1f6884b0fe21f34418895b10d500e608082a1005200e205cc0911c7e082205bc5f10bf2052c2df81010aea397c15940ad8f3a13dc3d240a7917e0bcc74540a1813a025c073409d893612a424d84a70d52014c80d809d0552019c05080a70766333c17c814e814f126c354809d0552034c01184a700a63c4c1c640a1893617c400281911805027624d818b0e2e038c069817102da028430b86af099236941d9809d00463e7431e80a681431c5c072817101a6038c80d8053012e126c05680a10c361a3c03380eb19aa0b740eb81e1051e168c1da40a18d5e02b4050871702da05c4071901b0316014c6d280b70f1e0abc40b80670ca21aa4262814f091e363428e40b78e2e034c2d183d3041a1cf2056d01b012e024415c80ad015f063459b40ada036025c048871702e2014c15c80a101a602b41758287090e08ec35783b3073502b680d809701221c5c0b882b902da1aa40c6839f0c7a41aa050c2bb0e2e16840b886a920d90276354805318762142029d0810152025c02980a100e602745b740a1813a02a435783d513de1abc1ea80971362040404e83bf015a189a04ec0530c9e34e2029c0a90d5e0f5404b8053002a0552029c6a9014202bc63080a900a6025c04886af0a221004257801503de397c2dc830f09c61cdc28590670e5a3d3c84f8f4b085a10bc7b08f571baa15fc04e8461090502be0548b6f012e0052054c0c915f1014e357901b19d603f480d80a90936014c28684c680a7014c30b834e8153028424d8e7d0152076413240a9815203ec06780bb031e13140c1842f027502a61e7905c8143025c0028371093641fc2e18202813f34bc11d814a812f025c3578281012e02841c68704812f02a404b86af079e126c37d871701a6008c110849b020a027c5dc40978e2e126c13b8096815b1dc43a681f681531c5c13d80a90d5e028430f849b0ca21322054c0a1013e187c357804b088e34da04bc00b012d029e0f0828e8143329413d809f0936028448e8aaf0a7227fa050c94f0bf2281c04f849b094e0f4c6da849b0bde028403380ea814317e41fc819a812f025c074409f8d5e09ec16c82db00460f3c2fe80ef0c3e394a04bc097094641e204bc1030c3e128c26382db012e065418c409780a60cb447b40938602081404940958c3627aa049cd99023a398a043c0af19b101f60a78e0305bd01b616a83f680770a1c8418242807300ec3154035801627c2015c30b07aa01f2014c035010e040401484f70072150411f809319ca0704155901901b60c8c1df80d71f7a2b2c0368b650c161e1c0158b870a92089c0f3832b0289024e01c802909ee021c04984d916c9024e080882b1042182c31387870ee20efc81684ad1a4e02f403ac7e10ce60fb201cc02909ee021c01a803903ca33940e081810556406406d80d71f7a01b404581f90d6900e601484f7010e040401c808b0f92342c39281e7017a01d417384cb0ef6189c3058b6480eb025c4e84039a26e00a601a80870052005411f912900722dfc04f4039a25201f2014c095006a021c08090050c4e1dc43a6876f00ea028418d802912ea0b0c82086270ee21d344ba8039077e1dbc18d852f0eae024c26c89e316ae1e7c22580a681271d344ba8039077e14bc3ab809308d61e1441180a7a11a0b2422a815281432e8426c884480eb150408090050c4e1dc43a68ce50302036c1df804700da2b2c3c3854d00ea2f6a04ac035010e025467281812032127424f8bd90116083435a4095812a027e5ce84d91085025e26c846a812b022c0fa820720963412043c0950202085430586270ee2) (q (ReplayFast.packedGroup 6 0x4404082806b098200ac6e5818b0455041628f85211ccd037e80080c301be04bc6e98f5b01ee0cc47a4851f0a42399c88040df9eaa33f46e980df1eb5016e200805a814f100405340a588020292081c403199d04062068cce81ff102c66740fb8812333a07bc413199d03d620a8cce81e7107c66740f18846333a077c411199d039e23e8cce81c3101466740df884a333a06dc429199d036626b8cce81af0f9466740d58b1a333a02bc03100ad034603482ac819f3de425a8e8880bb017406880cf0ee503462b0828480bb01743b984b31f31033e13484b30ac63e5a066c3c5199d032e21a821f199d01f603e8cce818f02140f5808a818b11dc667406180c203ca003c00702a9030e0038be2805b001c01640c1800e0c3a05fc007132102ee003834e8173001c0d940b7800e397a056c0071ff902ae0038b6e814f001c27140a5800e13a204fc00709cd02360038a428117001c4b44085800e277a040c00712fd01de003899480e7001c531406d800e308a031c0071731017e0038a0a807b160c6674039800e2e42007cea31ef613cc7b84007805600f4031800700721dc481684f7001e017c54f406396fe00f60159137016a018c11f803d0b1600e43b8874d00da180c16182d300e6068c4ed407380721dc4816899e80db2e4c01c87710e9a00f42c5897503ce1ba44f0803d0b1600e43b8874d150e0efc54f80390ee240b488e4061800205a201eca9f0202003c0318b97049620645c6400f80162782000c3530c6e00ac15c800f037e0e7c1d1818d032a05ec09a8000801f003c31c835305720a248418061007a0902030c3530572018431b839f040616fc04685e480c3003c31c835305720a24841863706e608f407582170436072c01e839f0ace16ec7fa403d870a0012007c63706a6003c11c823b06ed003e075800504ce0dcc1c28061070608b40c88279047a003c8778ff50ace065412d85bf0b8a00f4234825480d3070c32780aa80b31a444b2403f83d601da01bc6450b423f4c2f8902880530dc40248aa904e2367c2828c30803b184c35640158b7200540488084800f022c03981f500e6022c003803f05ca022c3ca80078102016404581e70016001c0ef8908800f022c03981f5040e040404080590016188c00e86af0052001c58e4029999e01b401b401d81160204080809f002a193c039820700b2002c3118ccf0a9e00a438b8e67003a196425f80a48053022c02c800b03ce00a4034408180b2020400a8101014e121c04581e70016333c19d8dd31eaa275421282d10b11020600a8073011602041e98ba52025020666786af094e17d42fd860301ed016603982b5002a1f0466780730016022c0808015015a02044ed846b09c218ac3bb866d039e42fc2e985cf14020a9c2d38537134a0404315876f0e6a1bbc4ea90c7166e08b41ae85771d7a0f7c02c89ec810301cc08082cd199e022c00a810103ce02dc05e8081059d02de62184e10fe102061a981c316ba020480f40ad814e002c045810103ce27c472286270ee240b43ee80ad143502d627b802a815b029c00589f102020b34039408b811601ca053c01500e6167c15f864d001a403a039c01500e644e2052c1fb114210442148dc8812f191c6bf40898b0e333a041c4dd199d01ee20b8cce805f284c0178e091c3501be7d08fab09e63a9a034c29505a24182030c18d021501762588e94809303e45a780491e0d013e027859f0c8a1cec11b8634809f167c322800d024a403a024c29f033900e602486af077e1c5c05e8097019a02242f485e7009e00e44c485470ea2132c005809705c624e201cc0cd009e00e40058e3d089644da027c94f0072013c27b8b30809f033431584e109f213dc47c901b1061012606680290c55011605684ec807b02b484d40379e86048c7a4402b95f200dc5f4802b167a04945ec800b13ea00e452d873917c2403463d85f5017a129c80b83bf0dd6111485d81b917ce33844bd4039806e0cb45f44037806e00e401e806317b100f60158b3d07aa321c15881010ece296c0158b3d05ce132c3bd86270c12408403d8be0807304040158b3d00722f6401e90050c4e1dc4816808b194e1c9201ec03917b200ac59e8d0b0116253c55881e72042017201cc03912f6040422540398202013c0158b3d0a92014c81086270ee21d5c3a6876f03da099c3d18b7117ca00a4555831b078611541638060805700e4022803d17d20cfc0158f5a807300f45f4804519362f9c2c38038807b0404022802b0c561dc43a68049065601a45f3806f12f60aec01e8be1044a36d45f2824122122f62037c06917ce002c4fa86230802112c5ec86bf001a30da01ec0ad00920bfc00589f5005618ac3bb84710ee240b402287a300de244c0618097056a2e9c5ec83e5032e00f40a382a3078e0f040e8821880df01a45f3802b0c561dc43a6862308021afc5ec80a516e101a6015862b0eee19b43b8875717ca01a45f0812116e101a6024802b0c561ddc3368069160201bc5ec8db51a2642944bd406f805618ac3b88be50e9a3a5c5b84049801627d43118a5b00921d9c1588bd880d301140158101001627d43158771205a01a40f3808b17b207ac4bd8a1115f101a6005806f13e901764c68ab2809f0ad45ec4045809e002c4fa805d17d2212c015900500d2244c06280450af501a602e8be90016) (ReplayFast.packedGroup 6 0x388c0068025006600c40338f3f1dba432c217822f1eaa3d447f58f45001212cc2b28b4e801b007c71181851cf6014408481871e6a06247a981c702b200b4004822f04663d5476e8f2b0146003403c8057052e1d543408f570b8a01142e085710d6500b600a81871e6a06247a981851cf60c0c7a884b32196293a011c11d1ea100860028e031531007e19e8014803b3a047af84b31eb9005e00b801d1bb203cc7b3401d81c203ec6ed40179eca375c07b8f62802b0104015400784b22d3a002c005007e02a400380eb012a0052003c0a90042001c002803f0d5e002c0b14007801602a401f8017003e001c00e80b8800f02a402680a901421c5c6378043015202443578005003e030c00b8007007e02f401180df008d008e0738083017e3b7a00fc0a9009a008c00e80a9001600140118061002e001c01f8043003e02a40308005000e010c046808b010a0b146a98038803f031400f80728047010c0548091000a002c00b8007007e01fc1b88edb004602740168e35018e007e06680c513aa021c0404017815202ac00f80a9007e010c357801d0176406c00b4023800a00fc3914021813a02ea00fc0630152010c7aa8091003a02aa00ac005007e44fa002c7170d5e014c0698021015202ec054803f0d7e005406980e3013a02e4243901b0186001424d84a707a6008c033801f0152076c11180b70b72013c74881151f4d007e1308d1b198216fc0a64015803a038c06986af07a602a401f901b0d7e008c021849b06e2024400a807f0c3634943fe4005803e017c00586a90c7e00fc054818b032634e4244802b000a1afc096835a80bf007c02180a9188a014a00fc0a9003e1abc1ed806905ea01340c280b10316017c0744069830a062c005805f0d25007e35783db01620f4c378801e80c7406c029401f8bee17f40c2849b0322062c07e801f00bf0274821403f929e420401f4053815202ea01fc0a900a6002c00380c109361abc25483bf017a017c01f8076809f02b46dd404da03602ea021c32d0085011e0408c6b13a9010e80180aa800b121c05c80051e99007619e8043003a3ea2021c18f01a202ea020c4f700c500f66fb834b1b4100760e1833d017500367118f2b04de3b72002cf5309e63a6a000c00d000218548068005009e00d2002c01d000a32fa00ec03d000a01040068d57000200f40028041001a185400e900d0ae615e402190291f960f3c243404383ba076c0e990fb0685010600680010c2a126c7de91011a9100f6000800d0c2a4034675401f980a196200ecd59025d001600083d7001a18548069029090d0006000800507ae122a002c001000a0f5424540178122036a002c005000e005c06a80bb085a0f3c0558433001a3f2c0d28071044615dc00e80d1031e1bb200ec091049900160038017000a035200bc00100d90016006842d14fa10cc05580bb05224064034822303e201c40488244800302ec01e800d000200143be8225003a09ec8804005807a0004020800d003e09ec8808047009a005c00285f50bfe15cc2ec824901220604244401f92a6038c0214001807a0034035822504463ef4000861b00ea007c00282bf091202bc068400580fe0dc40029019018604bc08380911b1500160db80aa800300340358225007a002c03a81af023e00140c3800103e501d638383dc80d700f4006806b0bea17fc24d8d6a80d71c1c65f801d807a00342bb85d70baa43cc3218fd1001a317c8a7814320323c8c66a80d302ea030c0978107003900f6006843307ae10b453e80bb139640646a4822300e217c42bb85d90bae17541238fd101210076048806a801b007400680aa803b02d4044801d001a0efc01e8bf50016275466d8981006e33aa01ec0c9016a022481485f1067a191464c801d077e01d458b800b1936270c408819f11aa3acc254803d12bd01d606480890c8a3264047801d0016326c25480bd01ae405c03a911b1365035e37386ef09f62052064c0890c8a023c0068a1e816b022419e8645011e0074006804f1936390c5da8b1317e2446c5604089801a123201ac3d5090d007600e832d006a0034146403599ba013c537800d006a0efc0448645193240a42f8858900163acc25480bd09f6265c01f896a8113191464c804f077e29748148a390be2002c4ea84ff11463acc254893f007b02f401f4035801a0cb414d401d801a1714246400d801a0f5401e801d006a022400589fc811315fc00580b513b100d62428034803b12140ab8647011e032463d80bd180e0c54323808f0dde0b145da8e6910c202242af801c81930b1463d80bd05fe03242bf8b4f202e1b9c73486ef10ce259419e8d9e819331ec5e18c190a5a02f480b86e70113124c015403d801a0f5401e832d090a055a01ec48514ea294c2bf80b5148100360448e691fbe02248008c7b1f2603248068619025617c43238c99067a002c245800d19f6391c1c6857d1f161ad406b8861007a219a06bc00d01da03d406c80d7133a299c4a081eb06e2367c77340d7807a035c0828a3a81eb2d3c01e8a4881db03b45a7803d176903b606c80ed1d1603d46cb4089818203ac044800d00d904167c684591c5d03ae060803d000d036e09780eb01be400406180db1b9e03d47a383b322023fdc38b827b0936041403584c1016204347ce81dd2229036e09780df2002030c06d80ef1b92)))) (q (q (ReplayFast.packedGroup 5 0x440068857003a275401f8a5d17522fb416285cd00b100fe03c857f17f900760d082ae801b00942398007001a00bc0228d1c801b11cc01a802d032601e4006805b0b820654003802f1e6e3abc72d8f391cf23cec08985c710a50046003803500a618fc03c805b004a11cc016802f001a306400e8011032a170479c85c71e7500764828191010e3aba008c079001a00d460c8b4f002216e400e401188e600b402d802f001a01e400885c7055d00462398865109e171c008400780b600bc006802b0a1e00fc5fa80071eb2146c75a403f80b6143c0128473005e007c01f808100e215fc008403f805600d40128473005a016c03c850f178601ac040850509a63d6201ac00d006a380c01f80f101fe3d2201fc00d006a380c7a381011eb500d600680351e82040c1fe8f46806b003403d80ff07fa3cf2017c07900b6123401a8083001a00bc03e83fd19fa032a017c00d00b6020c0298189005600940c280790b8218f431f802f087600fc01b8028807f08bc1198982806b020c02d800d00f200d401f848d005900fe243807c806b00fc2fa8034805f01e403b8055030a002c00f802f007e17d409f821103a600d41234055805e00fc2fa8249006b04c4254402f8106016c006802500f201dc005801f0b8206140c4803f0082061c00d82410452076c2fa8159005e0524254402f806a00bc0348f288037006c64683ff009100d601780691db63ce479d80571c41007e012804500a618f401f85f30aa6016c006807916fe008401a800900ba0154062801e80bb3cc407f8f3680930114024806d00fe0174618401f803e291201bc0051b09007e00f880e802b00dc00a408b812e0052014c01f0051022600f81ba810f007c06e40859fde005202ac0550029020e86580148103007c138407f803e2aa203cc5e3002901de00f82c080eb007c48c40739e2e0052038c01f1b3501b600f8d9e80d7007c6c84069803e364a033cd1f00290196806801480c7326400a40619976005202fd0290029016e800801480a718d400a40518c5a0052027c6470029013630c8014808f185400a4045803e0dc2021c01f1605010600f81c6807f18cc00a4039803e2c1a019cc7b002900c619f8014805b005468a80050cb5008e02d87750149002600a832d003e008c0048d911fb9009619680148047005401190cb00ca3fac21d40239ea2008c7a280ef1ea9008e010800d9fd60052004c0091b9a00340c28e7b022a3d42006c0091b9a008c7584009802a002475881091ea2044c08c8e7b1c9a001419690d68013005419680152002007c08481c7030a39ec0048173188e3932004c015021206247a981851cf6) (ReplayFast.packedGroup 4 0x33a017c063094d005e003801680530074002910122220212013c027005a009c02281850051003e0078cfc8053007c002850f006e03e2013c06715f1006e03184a8802b002c25485f500be007c00d80270b82001401584a90bea017c24681850312007c012843b002a00a2013c00b0065006e1e78005003e0ffa005c3cf000a007c1ff8005030a007c0058433002a0094015818900e6170c01440079f26001a00cc12b000d005611a8006801f04dc003400b8056001c00483cf16fe00140058231030a007c58c8189005e16f402680488017001c00483cf0292009c5bf8005030a04cc00f8b19000206240c1806f005e013400584850082061c07280150b86003c034801b04c21cfc035400b805e01340c48b7f000a12340058007003e16e409981850062006411480488063001c00f85b9029206140ba80610b4a00ec1168048805f017c032848c804f18dc2f880508013012c002800b005e307400f802b00fa009c004402f800e04cc0b680b2805b06240394009800201bc01e80f70011007e0238051003b013c57c40118062001a004cf911f3613cc752400780b6001c0048079091900360278526800f0014239802f003e01e401a805b005a001c008800d10ae007401f80430afe00e201fc02f004a00d4239802d000e002c03c801f00b6)) (q (ReplayFast.packedGroup 3 0x84016851f002a00ac25681830046003c04d801680473dbc7bb84f31d41005e04f8737211e005c07b8f691d063f5c72740179bba36547eb8d80802b007c0108009002d004e0018045002a004c0198029002e001c0008ddf1ef203dc7b5401580ce004e002801b175d000e002801b0006004c0338dbe80270074005c015005d000e00d8045003a001402885f50952129c00c800b000210cc0098f791d12377c75f80a701321cdc011908f0005006e022801d000a009c01880350032006a01ac01d00a217d4253842d000200d2018c027008a007400280510bea011c25384a9004200040184035819e3daa018cf6b0032) (q (ReplayFast.packedGroup 2 0x14019800700320034014801d00a217d402384a701120004761809300d6022c4858075031e38c40ae8ea48017000c040800900ce00740028051006617d400c84a7000210cc049800e80130074005801f0006020400e802100a200cc2fa8009094d003e008806a80070114002801b0006004c6df801f030a) (ReplayFast.packedGroup 0 0x128d090006020400480670016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32307 : (runProg 6 (evenMask 217) (s32307,get4 s32307 0) p32307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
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
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h79 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u101 := (R (R (R (R (R Z1921 u69 69) u102 102) u103 103) u109 109) u117 117)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s32307 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4826,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z903 84),(R (R Z5411 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1818,(R Z5853 u117 117),Z1818,Z1818⟩,⟨(R u121 Z2962 121),(R Z6913 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4936 u63 63) u127 127),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1115,(R Z5509 u93 93),Z1115,Z1115⟩,⟨Z2053,Z6180,Z2053,Z2053⟩,⟨Z3372,(R Z7256 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z531 79),Z5024,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1355,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1355,Z1355⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z6456 u28 28),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3613,(R Z7596 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5297 u63 63) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1634,(R Z5740 u102 102),Z1634,Z1634⟩,⟨Z2668,Z6739,Z2668,Z2668⟩,⟨Z3875,(R Z7799 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4850 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),Z5431,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1834,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1834,Z1834⟩,⟨(R Z3069 u127 127),(R Z6992 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4958 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R (R Z5551 u93 93) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),Z6248,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3422,(R Z7366 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R Z570 u28 28),Z5042,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u84 Z1422 84),(R Z5654 u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2500,(R Z6528 u116 116),Z2500,Z2500⟩,⟨Z3651,Z7652,Z3651,Z3651⟩⟩,⟨⟨Z774,Z5324,Z774,Z774⟩,⟨Z1657,(R (R Z5792 u109 109) u117 117),Z1657,Z1657⟩,⟨(R u126 Z2813 126),(R Z6777 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4631 u109 109),(R (R (R Z7838 u101 101) u108 108) u116 116),(R Z4631 u109 109),(R Z4631 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4876 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5461 u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1879,(R Z6016 u108 108),Z1879,Z1879⟩,⟨(R u126 Z3208 126),(R Z7064 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z443,(R (R (R Z4978 u63 63) u93 93) u127 127),Z443,Z443⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R (R Z5576 u63 63) u93 93) u127 127),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2233,(R Z6312 u28 28),Z2233,Z2233⟩,⟨Z3473,(R Z7470 u108 108),Z3473,Z3473⟩⟩,⟨⟨(R Z597 u108 108),Z5217,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1443,(R (R Z5692 u63 63) u127 127),Z1443,Z1443⟩,⟨Z2560,Z6600,Z2560,Z2560⟩,⟨Z3750,(R (R Z7744 u28 28) u108 108),Z3750,Z3750⟩⟩,⟨⟨Z797,Z5349,Z797,Z797⟩,⟨Z1715,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1715,Z1715⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6832,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z4748⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4893 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5491,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1981 7),Z6092,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3325,(R Z7198 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z483,Z4997,Z483,Z483⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5601 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2262,(R Z6380 u101 101),Z2262,Z2262⟩,⟨Z3547,(R Z7528 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z657,(R Z5247 u102 102),Z657,Z657⟩,⟨Z1555,(R Z5722 u102 102),Z1555,Z1555⟩,⟨Z2619,Z6688,Z2619,Z2619⟩,⟨Z3824,(R (R Z7768 u28 28) u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5372 u63 63) u102 102) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1770,Z1770⟩,⟨(R Z2926 u116 116),Z6856,(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R (R Z4798 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4832,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z907,(R (R Z5416 u63 63) u127 127),Z907,Z907⟩,⟨Z1822,(R Z5857 u117 117),Z1822,Z1822⟩,⟨(R u57 Z3020 57),(R Z6949 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4941 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1124,(R (R Z5517 u93 93) u117 117),Z1124,Z1124⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R Z6196 u28 28),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z3378,(R Z7263 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z546,(R Z5029 u109 109),Z546,Z546⟩,⟨(R Z1364 u28 28),Z5636,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2425 u15 15) u63 63),Z6476,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,⟨Z3619,(R Z7614 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5302 u63 63) u127 127),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1640,(R Z5744 u102 102),Z1640,Z1640⟩,⟨Z2674,Z6745,Z2674,Z2674⟩,⟨(R Z4239 u117 117),(R (R Z7813 u108 108) u116 116),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4854 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R Z5442 u63 63) u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1838,Z5964,Z1838,Z1838⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6999 u28 28) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4962 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1196,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1196,Z1196⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6264,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3428,Z7411,Z3428,Z3428⟩⟩,⟨⟨Z574,(R Z5047 u117 117),Z574,Z574⟩,⟨Z1427,(R Z5658 u102 102),Z1427,Z1427⟩,⟨(R Z2504 u110 110),(R (R Z6548 u28 28) u101 101),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3689,(R Z7688 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R Z780 u15 15),(R Z5328 u93 93),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u1 Z1666 1),Z5796,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2826,Z6794,Z2826,Z2826⟩,⟨Z4735,(R Z7846 u116 116),Z4735,Z4735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4881 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5475,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1894,Z6032,Z1894,Z1894⟩,⟨(R u126 Z3303 126),(R Z7097 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z461,(R Z4983 u109 109),Z461,Z461⟩,⟨(R u57 Z1245 57),(R (R Z5581 u93 93) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2239 u108 108),(R Z6328 u101 101),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3498,(R (R Z7484 u108 108) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z606,(R (R Z5221 u63 63) u127 127),Z606,Z606⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5697 u63 63) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6632 u101 101),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3763,(R (R Z7752 u28 28) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z811,Z5358,Z811,Z811⟩,⟨(R Z1734 u42 42),(R Z5818 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2885,(R Z6841 u28 28),Z2885,Z2885⟩,Z4781⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4898 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z5495 u117 117),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z6112,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3331,(R Z7211 u108 108),Z3331,Z3331⟩⟩,⟨⟨Z487,(R Z5003 u102 102),Z487,Z487⟩,⟨Z1317,(R Z5605 u102 102),Z1317,Z1317⟩,⟨(R Z2266 u42 42),Z6404,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3564,(R (R Z7562 u108 108) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u46 Z665 46),(R Z5266 u102 102),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1577 u15 15) u63 63),(R (R Z5727 u102 102) u109 109),(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩,⟨Z2632,Z6708,Z2632,Z2632⟩,⟨Z3835,Z7779,Z3835,Z3835⟩⟩,⟨⟨Z873,Z5385,Z873,Z873⟩,⟨Z1787,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1787,Z1787⟩,⟨(R u57 Z2941 57),Z6864,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4807⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4837 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z915,(R Z5422 u93 93),Z915,Z915⟩,⟨Z1826,(R (R Z5862 u63 63) u127 127),Z1826,Z1826⟩,⟨(R u57 Z3033 57),(R Z6967 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4947,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1128,(R (R Z5533 u93 93) u102 102),Z1128,Z1128⟩,⟨Z2083,Z6216,Z2083,Z2083⟩,⟨Z3386,Z7286,Z3386,Z3386⟩⟩,⟨⟨Z551,(R Z5033 u109 109),Z551,Z551⟩,⟨Z1376,Z5640,Z1376,Z1376⟩,⟨Z2454,Z6492,Z2454,Z2454⟩,⟨Z3635,Z7631,Z3635,Z3635⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5310,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1646,(R (R Z5748 u102 102) u117 117),Z1646,Z1646⟩,⟨Z2683,Z6753,Z2683,Z2683⟩,⟨Z4449,(R (R Z7821 u101 101) u116 116),Z4449,Z4449⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4858 u63 63) u102 102) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1001 84),Z5451,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1851,Z5980,Z1851,Z1851⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7020 u116 116),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4968 u93 93) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1205 u20 20),(R (R Z5563 u93 93) u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2194,(R Z6280 u108 108),Z2194,Z2194⟩,⟨Z3441,(R Z7448 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z583,(R (R (R Z5053 u63 63) u117 117) u127 127),Z583,Z583⟩,⟨(R u84 Z1431 84),(R (R (R Z5662 u63 63) u102 102) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2515 57),(R Z6568 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3696,(R Z7734 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z784,(R Z5337 u93 93),Z784,Z784⟩,⟨(R u1 Z1678 1),Z5802,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2837,Z6807,Z2837,Z2837⟩,Z4739⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4885 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z5481 u109 109),Z1032,Z1032⟩,⟨(R u46 Z1926 46),Z6048,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3317,(R Z7141 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z472,(R Z4987 u117 117),Z472,Z472⟩,⟨(R u57 Z1254 57),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2248,(R Z6344 u116 116),Z2248,Z2248⟩,⟨Z3505,(R Z7508 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z5231 u93 93) u117 117),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u126 Z1541 126),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2605,Z6652,Z2605,Z2605⟩,⟨Z3783,(R (R Z7759 u28 28) u108 108),Z3783,Z3783⟩⟩,⟨⟨(R u1 Z825 1),(R Z5364 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1741,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1741,Z1741⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6845 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4786⟩⟩,⟨⟨⟨Z247,Z4925,Z247,Z247⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5499 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6128,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3339,(R Z7232 u101 101),Z3339,Z3339⟩⟩,⟨⟨(R Z515 u15 15),(R Z5007 u102 102),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1328,Z5619,Z1328,Z1328⟩,⟨(R u46 Z2304 46),Z6424,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3579,(R Z7588 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z683,Z5282,Z683,Z683⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R (R Z5731 u63 63) u102 102) u109 109) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2658,Z6719,Z2658,Z2658⟩,⟨Z3859,(R (R Z7785 u101 101) u116 116),Z3859,Z3859⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5393 u109 109) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1794,(R (R Z5842 u63 63) u127 127),Z1794,Z1794⟩,⟨(R u121 Z2954 121),(R Z6874 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4812 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4842,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),(R (R Z5427 u93 93) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1830,(R (R Z5867 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u121 Z3048 121),(R Z6980 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4953,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R (R Z5537 u93 93) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2105 u42 42),Z6232,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3413,(R Z7322 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z559,(R Z5038 u117 117),Z559,Z559⟩,⟨Z1390,(R Z5647 u117 117),Z1390,Z1390⟩,⟨Z2463,Z6508,Z2463,Z2463⟩,⟨Z3644,(R Z7643 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z758,Z5318,Z758,Z758⟩,⟨Z1653,(R (R (R Z5752 u63 63) u102 102) u127 127),Z1653,Z1653⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6762 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4467 u63 63) u127 127),(R Z7829 u108 108),(R (R Z4467 u63 63) u127 127),(R (R Z4467 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4872 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1008 84),(R Z5457 u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5996,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u126 Z3197 126),(R Z7047 u101 101),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4973 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1219 84),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2212,Z6296,Z2212,Z2212⟩,⟨Z3469,Z7456,Z3469,Z3469⟩⟩,⟨⟨Z593,(R (R Z5207 u63 63) u127 127),Z593,Z593⟩,⟨(R u84 Z1435 84),(R (R Z5679 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2541 121),Z6584,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3727,(R (R Z7739 u28 28) u116 116),Z3727,Z3727⟩⟩,⟨⟨(R u79 Z790 79),(R Z5344 u109 109),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u65 Z1700 65),Z5808,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6822,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4744⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4889,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1047,(R Z5485 u109 109),Z1047,Z1047⟩,⟨(R u46 Z1933 46),(R Z6064 u28 28),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z3321,(R (R Z7168 u108 108) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z478,Z4993,Z478,Z478⟩,⟨(R u121 Z1276 121),(R Z5594 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2252,Z6360,Z2252,Z2252⟩,⟨Z3524,(R Z7520 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z652,Z5238,Z652,Z652⟩,⟨(R u126 Z1546 126),(R Z5718 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2611 u122 122),(R (R Z6668 u101 101) u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3805,(R (R Z7763 u28 28) u108 108),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z847 65),(R Z5368 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1754,Z1754⟩,⟨Z2914,Z6849,Z2914,Z2914⟩,Z4793⟩⟩,⟨⟨⟨Z270,Z4931,Z270,Z270⟩,⟨Z1108,(R Z5504 u117 117),Z1108,Z1108⟩,⟨Z2042,Z6160,Z2042,Z2042⟩,⟨Z3353,(R Z7248 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z522,(R (R (R Z5011 u63 63) u102 102) u127 127),Z522,Z522⟩,⟨(R Z1338 u122 122),(R Z5625 u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6440,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3606,(R Z7592 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R Z700 u110 110),(R Z5290 u109 109),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5735 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u116 116),(R Z6729 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3863,(R (R Z7792 u108 108) u116 116),Z3863,Z3863⟩⟩,⟨⟨Z897,(R (R Z5402 u63 63) u127 127),Z897,Z897⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 Z2958 121),Z6892,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4821 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4827 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z904 84),(R Z5412 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1819,Z5854,Z1819,Z1819⟩,⟨(R u121 Z2963 121),Z6923,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4937,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1118,(R (R Z5510 u93 93) u102 102),Z1118,Z1118⟩,⟨Z2055,Z6184,Z2055,Z2055⟩,⟨Z3373,Z7258,Z3373,Z3373⟩⟩,⟨⟨Z535,(R Z5025 u117 117),Z535,Z535⟩,⟨Z1358,Z5632,Z1358,Z1358⟩,⟨Z2401,Z6460,Z2401,Z2401⟩,⟨Z3614,Z7598,Z3614,Z3614⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5298,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1637,(R Z5741 u102 102),Z1637,Z1637⟩,⟨Z2669,Z6741,Z2669,Z2669⟩,⟨Z3881,(R Z7801 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4851 u102 102) u109 109),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z947 84),(R Z5432 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1835,(R (R Z5872 u63 63) u127 127),Z1835,Z1835⟩,⟨Z3071,(R Z6996 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z344 7),Z4959,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R Z5552 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),Z6252,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3424,(R Z7368 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R Z571 u28 28),(R Z5043 u117 117),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1423,(R (R Z5655 u102 102) u109 109),Z1423,Z1423⟩,⟨(R (R Z2501 u108 108) u110 110),Z6532,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3656,(R Z7654 u101 101),Z3656,Z3656⟩⟩,⟨⟨Z775,Z5325,Z775,Z775⟩,⟨Z1658,(R Z5793 u109 109),Z1658,Z1658⟩,⟨(R u126 Z2816 126),(R Z6783 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R (R Z4645 u63 63) u109 109) u127 127),(R Z7843 u108 108),(R (R (R Z4645 u63 63) u109 109) u127 127),(R (R (R Z4645 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4877 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5462 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1885,Z6020,Z1885,Z1885⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7072 u28 28),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z446,Z4979,Z446,Z446⟩,⟨Z1235,(R (R Z5577 u93 93) u117 117),Z1235,Z1235⟩,⟨(R Z2236 u108 108),Z6316,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3475,(R Z7472 u116 116),Z3475,Z3475⟩⟩,⟨⟨(R Z598 u108 108),(R Z5218 u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1461,Z5693,Z1461,Z1461⟩,⟨Z2564,(R Z6608 u101 101),Z2564,Z2564⟩,⟨Z3752,(R (R Z7746 u28 28) u116 116),Z3752,Z3752⟩⟩,⟨⟨Z800,(R (R Z5351 u63 63) u127 127),Z800,Z800⟩,⟨Z1718,(R (R Z5815 u63 63) u127 127),Z1718,Z1718⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z6833 u101 101),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,Z4749⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4894 u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5492,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1984 7),Z6100,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3326,(R Z7200 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u106 Z484 106),(R Z4998 u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5602 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2263 u42 42),Z6392,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3548,(R (R Z7529 u28 28) u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u46 Z659 46),Z5249,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1558,(R Z5723 u102 102),Z1558,Z1558⟩,⟨Z2620,(R Z6692 u108 108),Z2620,Z2620⟩,⟨Z3829,Z7769,Z3829,Z3829⟩⟩,⟨⟨(R u65 Z856 65),(R Z5382 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1771,(R (R Z5833 u109 109) u117 117),Z1771,Z1771⟩,⟨Z2928,Z6858,Z2928,Z2928⟩,(R Z4799 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4833,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z908,(R (R Z5417 u63 63) u127 127),Z908,Z908⟩,⟨Z1823,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1823,Z1823⟩,⟨(R u57 Z3021 57),(R Z6955 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4943,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1125,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1125,Z1125⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z6200,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨Z3382,(R Z7274 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z547,(R Z5030 u109 109),Z547,Z547⟩,⟨(R Z1365 u28 28),(R (R Z5637 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2427 u15 15) u63 63),(R Z6480 u108 108),(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,⟨Z3620,Z7615,Z3620,Z3620⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5307 u117 117),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1641,(R Z5745 u102 102),Z1641,Z1641⟩,⟨Z2677,Z6748,Z2677,Z2677⟩,⟨Z4319,(R Z7818 u101 101),Z4319,Z4319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4855 u102 102) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z997 84),(R Z5443 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1839,Z5968,Z1839,Z1839⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7001,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4963,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1197,(R (R Z5559 u93 93) u109 109),Z1197,Z1197⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6268,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3430,(R Z7413 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z575,Z5048,Z575,Z575⟩,⟨(R u84 Z1428 84),(R (R Z5659 u102 102) u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z6556 u28 28) u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3690,(R Z7692 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R Z781 u15 15),(R (R Z5332 u93 93) u109 109),(R Z781 u15 15),(R Z781 u15 15)⟩,⟨(R u1 Z1668 1),Z5799,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2828,Z6795,Z2828,Z2828⟩,⟨Z4736,(R (R Z7849 u108 108) u116 116),Z4736,Z4736⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4882 u63 63) u109 109) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z5476,Z1023,Z1023⟩,⟨Z1895,Z6036,Z1895,Z1895⟩,⟨(R u126 Z3304 126),(R Z7128 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z462 u42 42),Z4984,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u57 Z1248 57),(R (R Z5582 u93 93) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2240 u108 108),Z6332,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3500,(R Z7486 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z609,(R Z5222 u93 93),Z609,Z609⟩,⟨(R (R Z1471 u30 30) u61 61),Z5699,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6636,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3775,(R Z7753 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u1 Z814 1),Z5360,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u42 42),(R (R Z5819 u109 109) u117 117),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2888,(R (R Z6842 u28 28) u101 101),Z2888,Z2888⟩,Z4782⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z5496,Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z6116,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3333,(R Z7217 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z493,(R (R Z5004 u102 102) u109 109),Z493,Z493⟩,⟨Z1320,(R Z5606 u102 102),Z1320,Z1320⟩,⟨(R u46 Z2296 46),Z6408,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3568,(R Z7568 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u46 Z667 46),(R (R (R Z5267 u63 63) u102 102) u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1578 u15 15) u63 63),(R (R (R Z5728 u102 102) u109 109) u117 117),(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,⟨Z2634,(R Z6712 u116 116),Z2634,Z2634⟩,⟨Z3837,(R Z7780 u116 116),Z3837,Z3837⟩⟩,⟨⟨Z882,Z5387,Z882,Z882⟩,⟨Z1788,Z5838,Z1788,Z1788⟩,⟨(R u57 Z2946 57),(R Z6865 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4838 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R Z5423 u93 93) u109 109),Z917,Z917⟩,⟨Z1827,(R Z5863 u117 117),Z1827,Z1827⟩,⟨(R u57 Z3034 57),(R Z6972 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4949,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),(R Z6220 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,(R (R Z7288 u108 108) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z553,(R (R (R Z5035 u63 63) u109 109) u127 127),Z553,Z553⟩,⟨Z1384,(R (R Z5642 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u46 Z2458 46),(R Z6496 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3637,(R Z7633 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5311 u63 63) u127 127),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1649,(R (R (R (R Z5749 u63 63) u102 102) u117 117) u127 127),Z1649,Z1649⟩,⟨(R Z2688 u20 20),(R Z6754 u28 28),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨(R Z4453 u117 117),(R Z7823 u108 108),(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4869,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1002 84),(R (R Z5453 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1857,Z5984,Z1857,Z1857⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z7032 u108 108) u116 116),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4970 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1206,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1206,Z1206⟩,⟨Z2196,Z6284,Z2196,Z2196⟩,⟨Z3443,(R (R Z7449 u28 28) u108 108),Z3443,Z3443⟩⟩,⟨⟨Z584,(R (R Z5055 u63 63) u127 127),Z584,Z584⟩,⟨Z1432,Z5673,Z1432,Z1432⟩,⟨(R u57 Z2518 57),Z6572,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3703,(R (R Z7735 u28 28) u101 101),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u65 Z1689 65),Z5804,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2838,(R Z6808 u28 28),Z2838,Z2838⟩,(R Z4740 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4886,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R Z5482 u109 109),Z1038,Z1038⟩,⟨Z1928,Z6052,Z1928,Z1928⟩,⟨Z3318,(R Z7152 u101 101),Z3318,Z3318⟩⟩,⟨⟨(R u106 Z473 106),Z4988,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u121 Z1265 121),(R Z5587 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2249,Z6348,Z2249,Z2249⟩,⟨Z3517,(R Z7510 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R Z623 u15 15),(R Z5232 u93 93),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u126 Z1542 126),Z5705,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6656 u101 101),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3789,(R Z7760 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5365 u102 102) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1746 106),(R Z5823 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z6846 u28 28) u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4787⟩⟩,⟨⟨⟨Z267,(R Z4926 u102 102),Z267,Z267⟩,⟨Z1103,Z5500,Z1103,Z1103⟩,⟨Z2030,Z6136,Z2030,Z2030⟩,⟨Z3341,(R Z7234 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R Z516 u15 15),(R (R Z5008 u102 102) u117 117),(R Z516 u15 15),(R Z516 u15 15)⟩,⟨Z1331,Z5620,Z1331,Z1331⟩,⟨Z2310,(R Z6428 u101 101),Z2310,Z2310⟩,⟨Z3589,(R Z7589 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z689,(R (R Z5284 u63 63) u127 127),Z689,Z689⟩,⟨Z1606,(R Z5732 u102 102),Z1606,Z1606⟩,⟨(R Z2660 u116 116),Z6720,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3860,(R Z7787 u108 108),Z3860,Z3860⟩⟩,⟨⟨(R u84 Z892 84),(R Z5394 u109 109),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1799,Z5844,Z1799,Z1799⟩,⟨(R u121 Z2955 121),(R Z6876 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4815 u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4845 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z941 u20 20),(R Z5428 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1831,(R (R Z5868 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u121 Z3058 121),(R Z6982 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4954,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6236,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3415,(R Z7357 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z561,Z5039,Z561,Z561⟩,⟨Z1391,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1391,Z1391⟩,⟨Z2472,(R Z6512 u101 101),Z2472,Z2472⟩,⟨Z3645,(R (R Z7648 u28 28) u108 108),Z3645,Z3645⟩⟩,⟨⟨Z769,Z5321,Z769,Z769⟩,⟨Z1654,(R Z5789 u109 109),Z1654,Z1654⟩,⟨(R (R Z2741 u54 54) u61 61),Z6768,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4535 u102 102),(R Z7830 u116 116),(R Z4535 u102 102),(R Z4535 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1010 84),(R Z5458 u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6004,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u126 Z3199 126),(R Z7049 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z436,(R Z4974 u93 93),Z436,Z436⟩,⟨(R u84 Z1221 84),(R Z5572 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2213,Z6300,Z2213,Z2213⟩,⟨Z3470,(R Z7457 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R Z594 u108 108),Z5213,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1437 84),(R Z5680 u109 109),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2542 121),(R Z6588 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3729,(R Z7740 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u79 Z791 79),Z5346,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u65 Z1701 65),(R (R Z5810 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6824,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4745⟩⟩,⟨⟨⟨Z163,(R Z4890 u117 117),Z163,Z163⟩,⟨Z1049,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1049,Z1049⟩,⟨Z1937,Z6068,Z1937,Z1937⟩,⟨Z3322,(R Z7170 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u106 Z479 106),(R Z4994 u109 109),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u121 Z1277 121),(R (R Z5597 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,(R Z6364 u28 28),Z2259,Z2259⟩,⟨Z3528,(R Z7522 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z653,(R Z5239 u109 109),Z653,Z653⟩,⟨(R Z1547 u93 93),(R Z5719 u102 102),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6672 u101 101),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3806,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5369 u102 102) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1758 106),(R (R Z5828 u109 109) u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2920,(R Z6852 u108 108),Z2920,Z2920⟩,Z4794⟩⟩,⟨⟨⟨Z290,Z4932,Z290,Z290⟩,⟨Z1109,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1109,Z1109⟩,⟨Z2044,Z6168,Z2044,Z2044⟩,⟨Z3355,(R Z7252 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z523,(R Z5021 u109 109),Z523,Z523⟩,⟨(R Z1339 u122 122),(R Z5626 u109 109),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6444 u116 116),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3609,(R (R Z7593 u28 28) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z5291 u63 63) u109 109) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5736 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u116 116),Z6731,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3864,(R Z7794 u116 116),Z3864,Z3864⟩⟩,⟨⟨Z899,Z5403,Z899,Z899⟩,⟨(R Z1815 u67 67),Z5850,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u121 Z2959 121),Z6903,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4822 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4829,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z905 84),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1820,Z5855,Z1820,Z1820⟩,⟨(R (R u121 Z2964 121) u122 122),Z6937,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z4938 u93 93),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1121,(R Z5512 u93 93),Z1121,Z1121⟩,⟨Z2073,Z6188,Z2073,Z2073⟩,⟨Z3375,(R Z7261 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z538 79),Z5026,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1361,(R Z5634 u117 117),Z1361,Z1361⟩,⟨Z2402,Z6468,Z2402,Z2402⟩,⟨Z3615,(R Z7603 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5299 u117 117),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1638,(R (R (R Z5742 u63 63) u102 102) u127 127),Z1638,Z1638⟩,⟨Z2671,(R Z6742 u101 101),Z2671,Z2671⟩,⟨(R Z4017 u109 109),(R Z7808 u108 108),(R Z4017 u109 109),(R Z4017 u109 109)⟩⟩⟩,⟨⟨⟨Z35,(R Z4852 u102 102),Z35,Z35⟩,⟨(R u84 Z952 84),(R Z5439 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1836,Z5956,Z1836,Z1836⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6997 u28 28) u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4960,Z387,Z387⟩,⟨(R u7 Z1149 7),(R (R Z5555 u93 93) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u106 Z2171 106),(R Z6256 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3425,(R Z7381 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z572 u28 28),Z5044,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u84 Z1425 84),(R Z5656 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6536 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3658,(R Z7671 u116 116),Z3658,Z3658⟩⟩,⟨⟨Z777,(R (R Z5326 u63 63) u127 127),Z777,Z777⟩,⟨Z1659,(R Z5794 u109 109),Z1659,Z1659⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z6789 u108 108),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨(R (R (R Z4647 u63 63) u109 109) u127 127),(R (R Z7844 u108 108) u116 116),(R (R (R Z4647 u63 63) u109 109) u127 127),(R (R (R Z4647 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4879 u109 109) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5463 u63 63) u102 102) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1888,(R Z6024 u116 116),Z1888,Z1888⟩,⟨(R u126 Z3301 126),Z7073,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z452,(R Z4980 u102 102),Z452,Z452⟩,⟨(R u57 Z1239 57),(R Z5578 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2237 u108 108),Z6320,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3491,(R (R Z7475 u101 101) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z599,Z5219,Z599,Z599⟩,⟨Z1464,Z5695,Z1464,Z1464⟩,⟨Z2576,Z6620,Z2576,Z2576⟩,⟨Z3754,(R Z7749 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z803,Z5354,Z803,Z803⟩,⟨Z1724,(R (R Z5816 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2878,(R Z6835 u108 108),Z2878,Z2878⟩,Z4768⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4895,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R Z5493 u63 63) u127 127),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1986 7),Z6104,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3327,Z7203,Z3327,Z3327⟩⟩,⟨⟨(R u106 Z485 106),Z4999,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5603 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2264 u42 42),(R Z6396 u116 116),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3550,Z7531,Z3550,Z3550⟩⟩,⟨⟨(R u46 Z661 46),(R Z5262 u102 102),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1564,(R (R (R Z5724 u63 63) u102 102) u127 127),Z1564,Z1564⟩,⟨Z2623,(R Z6700 u108 108),Z2623,Z2623⟩,⟨Z3830,(R Z7772 u108 108),Z3830,Z3830⟩⟩,⟨⟨Z859,Z5383,Z859,Z859⟩,⟨Z1773,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1773,Z1773⟩,⟨(R Z2930 u116 116),(R Z6859 u108 108),(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R Z4802 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4834 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R Z5418 u93 93),Z909,Z909⟩,⟨Z1824,Z5860,Z1824,Z1824⟩,⟨(R u57 Z3022 57),(R Z6957 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z313 7),Z4945,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1126,(R Z5529 u93 93),Z1126,Z1126⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z6208,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨Z3384,(R Z7276 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z548,(R Z5031 u109 109),Z548,Z548⟩,⟨Z1372,Z5638,Z1372,Z1372⟩,⟨(R u79 Z2434 79),Z6484,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3632,(R (R Z7628 u108 108) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5308 u117 117),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1643,(R (R (R Z5746 u63 63) u102 102) u127 127),Z1643,Z1643⟩,⟨Z2678,Z6750,Z2678,Z2678⟩,⟨Z4359,(R (R Z7819 u101 101) u108 108),Z4359,Z4359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4856 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z998 84),Z5447,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1845,Z5972,Z1845,Z1845⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z7005 u108 108),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4965 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1198,(R (R Z5560 u93 93) u109 109),Z1198,Z1198⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z6272 u101 101),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3433,(R Z7440 u108 108),Z3433,Z3433⟩⟩,⟨⟨Z577,(R (R Z5050 u63 63) u127 127),Z577,Z577⟩,⟨(R u84 Z1429 84),(R Z5660 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2509 57),(R Z6560 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3691,(R (R Z7693 u28 28) u108 108),Z3691,Z3691⟩⟩,⟨⟨(R Z782 u15 15),(R Z5334 u93 93),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u1 Z1672 1),Z5800,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2829,(R Z6802 u108 108),Z2829,Z2829⟩,⟨(R Z4737 u93 93),(R (R Z7851 u108 108) u116 116),(R Z4737 u93 93),(R Z4737 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1025,Z5478,Z1025,Z1025⟩,⟨Z1897,Z6040,Z1897,Z1897⟩,⟨(R u126 Z3305 126),(R Z7132 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z467,Z4985,Z467,Z467⟩,⟨(R u57 Z1250 57),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2241,(R Z6336 u108 108),Z2241,Z2241⟩,⟨Z3501,(R Z7491 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z618,(R (R Z5224 u93 93) u102 102),Z618,Z618⟩,⟨(R (R Z1472 u30 30) u61 61),Z5700,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6644,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3776,(R (R Z7754 u28 28) u101 101),Z3776,Z3776⟩⟩,⟨⟨(R u1 Z817 1),Z5361,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1738 u42 42),(R Z5820 u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2897,(R Z6843 u28 28),Z2897,Z2897⟩,(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4902 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z5497,Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z6120,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3335,Z7220,Z3335,Z3335⟩⟩,⟨⟨Z503,(R Z5005 u102 102),Z503,Z503⟩,⟨Z1322,(R (R (R Z5607 u63 63) u102 102) u127 127),Z1322,Z1322⟩,⟨(R u46 Z2297 46),(R Z6412 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3570,(R Z7572 u101 101),Z3570,Z3570⟩⟩,⟨⟨Z679,(R Z5277 u109 109),Z679,Z679⟩,⟨(R (R Z1579 u15 15) u63 63),(R (R Z5729 u102 102) u109 109),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨Z2635,Z6716,Z2635,Z2635⟩,⟨Z3854,Z7781,Z3854,Z3854⟩⟩,⟨⟨Z884,(R (R Z5389 u63 63) u127 127),Z884,Z884⟩,⟨Z1790,Z5840,Z1790,Z1790⟩,⟨(R u57 Z2947 57),(R Z6867 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4809 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4840,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R Z5425 u93 93),Z935,Z935⟩,⟨Z1828,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1828,Z1828⟩,⟨(R u121 Z3046 121),Z6973,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4951 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R (R Z5535 u93 93) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2097 57),Z6224,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3390,(R Z7289 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z555,Z5036,Z555,Z555⟩,⟨Z1388,(R Z5643 u117 117),Z1388,Z1388⟩,⟨Z2459,Z6500,Z2459,Z2459⟩,⟨Z3641,(R Z7639 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5312 u63 63) u127 127),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1650,(R Z5750 u102 102),Z1650,Z1650⟩,⟨Z2735,Z6755,Z2735,Z2735⟩,⟨Z4457,(R Z7825 u116 116),Z4457,Z4457⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4870,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1004 84),(R Z5455 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5988,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z7043 u28 28),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4971 u93 93) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u20 20),(R Z5566 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2198,(R Z6288 u116 116),Z2198,Z2198⟩,⟨Z3445,(R Z7450 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z586,(R (R Z5056 u63 63) u127 127),Z586,Z586⟩,⟨Z1433,Z5677,Z1433,Z1433⟩,⟨(R u57 Z2524 57),Z6576,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3716,(R Z7736 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z787 79),(R Z5341 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u65 Z1694 65),(R (R Z5806 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2850 u63 63),Z6818,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4742⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4887,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z5483 u109 109),Z1044,Z1044⟩,⟨(R u46 Z1929 46),Z6056,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3319,(R (R Z7159 u101 101) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4990 u63 63) u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 Z1270 121),Z5589,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2250,Z6352,Z2250,Z2250⟩,⟨Z3519,(R Z7512 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z625 u15 15),(R (R (R Z5234 u63 63) u93 93) u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u126 Z1544 126),(R (R Z5706 u63 63) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z6660 u101 101) u108 108),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3795,(R (R Z7761 u28 28) u116 116),Z3795,Z3795⟩⟩,⟨⟨(R u65 Z843 65),(R Z5366 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1752 106),(R Z5825 u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2907,(R Z6847 u28 28),Z2907,Z2907⟩,(R Z4788 u102 102)⟩⟩,⟨⟨⟨Z268,Z4928,Z268,Z268⟩,⟨Z1105,(R (R Z5502 u63 63) u127 127),Z1105,Z1105⟩,⟨Z2036,Z6144,Z2036,Z2036⟩,⟨Z3351,Z7241,Z3351,Z3351⟩⟩,⟨⟨(R Z518 u15 15),(R Z5009 u102 102),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1336 u122 122),Z5622,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6432,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3591,(R Z7590 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z690,(R Z5286 u109 109),Z690,Z690⟩,⟨Z1614,(R Z5733 u102 102),Z1614,Z1614⟩,⟨(R Z2661 u116 116),Z6724,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3861,Z7788,Z3861,Z3861⟩⟩,⟨⟨(R u84 Z894 84),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1805,(R (R Z5846 u63 63) u127 127),Z1805,Z1805⟩,⟨(R u121 Z2956 121),(R (R Z6879 u108 108) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4818 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4847,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z942 u20 20),(R Z5429 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1832,(R Z5869 u117 117),Z1832,Z1832⟩,⟨(R u121 Z3059 121),(R Z6988 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4955 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R (R Z5539 u93 93) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6240,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3417,(R (R Z7358 u28 28) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z564,Z5040,Z564,Z564⟩,⟨Z1392,(R (R Z5651 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2488,Z6516,Z2488,Z2488⟩,⟨Z3647,(R Z7649 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z770,Z5322,Z770,Z770⟩,⟨Z1655,(R Z5790 u109 109),Z1655,Z1655⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6769 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R (R Z4551 u63 63) u102 102) u127 127),Z7831,(R (R (R Z4551 u63 63) u102 102) u127 127),(R (R (R Z4551 u63 63) u102 102) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1013 84),(R Z5459 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1873,(R Z6008 u101 101),Z1873,Z1873⟩,⟨(R u126 Z3201 126),Z7059,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z440,(R (R Z4975 u93 93) u117 117),Z440,Z440⟩,⟨Z1223,(R (R Z5573 u93 93) u117 117),Z1223,Z1223⟩,⟨Z2214,Z6304,Z2214,Z2214⟩,⟨Z3471,Z7458,Z3471,Z3471⟩⟩,⟨⟨(R Z595 u108 108),(R Z5214 u109 109),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1438 84),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2547 121),Z6592,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3732,(R Z7741 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R u79 Z794 79),Z5347,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1706 u101 101),(R Z5811 u117 117),(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),(R Z6825 u108 108),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,Z4746⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4891,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5488,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u46 Z1939 46),Z6076,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z3323,(R Z7184 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u106 Z481 106),Z4995,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R Z1282 u93 93),(R Z5599 u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2260,Z6368,Z2260,Z2260⟩,⟨Z3545,(R Z7526 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z654,(R Z5243 u117 117),Z654,Z654⟩,⟨Z1553,(R Z5720 u102 102),Z1553,Z1553⟩,⟨Z2613,Z6680,Z2613,Z2613⟩,⟨Z3821,(R (R Z7765 u28 28) u108 108),Z3821,Z3821⟩⟩,⟨⟨(R u65 Z851 65),(R Z5370 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u102 102),(R Z5829 u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2924,Z6853,Z2924,Z2924⟩,(R Z4795 u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4934,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1112,(R (R Z5507 u63 63) u127 127),Z1112,Z1112⟩,⟨Z2047,Z6172,Z2047,Z2047⟩,⟨Z3357,(R (R Z7253 u28 28) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z526 79),Z5022,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1340 u122 122),(R (R Z5628 u109 109) u117 117),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6448,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3610,(R Z7594 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R Z702 u110 110),Z5292,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5737 u63 63) u102 102) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z6732,Z2665,Z2665⟩,⟨Z3866,(R Z7796 u116 116),Z3866,Z3866⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z5407 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z5851 u63 63) u127 127),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u121 Z2960 121),Z6905,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4823 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4830 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z906 84),Z5415,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1821,(R (R Z5856 u63 63) u127 127),Z1821,Z1821⟩,⟨Z3018,(R Z6942 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z303 7),Z4939,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1123,(R (R Z5513 u93 93) u109 109),Z1123,Z1123⟩,⟨(R (R Z2077 u102 102) u103 103),Z6192,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z3376,Z7262,Z3376,Z3376⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z5028 u63 63) u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1363 u28 28),Z5635,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2423 u15 15),(R Z6472 u101 101),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3616,Z7604,Z3616,Z3616⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5300,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1639,(R (R Z5743 u102 102) u117 117),Z1639,Z1639⟩,⟨Z2672,(R Z6744 u108 108),Z2672,Z2672⟩,⟨(R Z4197 u93 93),(R Z7810 u116 116),(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4853 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,Z5440,Z958,Z958⟩,⟨Z1837,Z5960,Z1837,Z1837⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6998 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4961,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R Z5556 u93 93),Z1182,Z1182⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6260,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3427,(R (R Z7393 u108 108) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z573,(R (R Z5046 u63 63) u127 127),Z573,Z573⟩,⟨Z1426,(R Z5657 u102 102),Z1426,Z1426⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6544 u28 28),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3663,(R (R Z7683 u108 108) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R Z779 u15 15),(R Z5327 u93 93),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u1 Z1663 1),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2825,(R Z6791 u116 116),Z2825,Z2825⟩,⟨Z4734,(R Z7845 u108 108),Z4734,Z4734⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4880 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5473 u109 109),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1893,Z6028,Z1893,Z1893⟩,⟨(R u126 Z3302 126),(R Z7078 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z454,Z4982,Z454,Z454⟩,⟨(R u57 Z1242 57),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2238 u108 108),Z6324,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3493,(R Z7481 u116 116),Z3493,Z3493⟩⟩,⟨⟨Z605,Z5220,Z605,Z605⟩,⟨(R (R Z1469 u30 30) u61 61),Z5696,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6628,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3756,(R (R Z7750 u28 28) u108 108),Z3756,Z3756⟩⟩,⟨⟨(R Z810 u72 72),Z5356,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1728,(R Z5817 u109 109),Z1728,Z1728⟩,⟨Z2884,(R Z6839 u28 28),Z2884,Z2884⟩,(R Z4773 u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R Z4897 u63 63) u127 127),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1076,Z5494,Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z6108,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3328,Z7204,Z3328,Z3328⟩⟩,⟨⟨(R u106 Z486 106),Z5000,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5604 u102 102) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2265 u42 42),Z6400,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3563,(R Z7535 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z663,(R Z5263 u102 102),Z663,Z663⟩,⟨(R Z1574 u15 15),(R (R Z5726 u102 102) u109 109),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2631,(R Z6704 u116 116),Z2631,Z2631⟩,⟨Z3833,(R Z7778 u108 108),Z3833,Z3833⟩⟩,⟨⟨Z864,Z5384,Z864,Z864⟩,⟨Z1782,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1782,Z1782⟩,⟨(R u57 Z2939 57),(R Z6861 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4805 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z910,(R (R Z5420 u93 93) u102 102),Z910,Z910⟩,⟨Z1825,(R (R Z5861 u63 63) u127 127),Z1825,Z1825⟩,⟨(R u57 Z3032 57),(R Z6961 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4946,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1127,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1127,Z1127⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6212 u101 101),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z3385,Z7277,Z3385,Z3385⟩⟩,⟨⟨Z550,(R (R Z5032 u109 109) u117 117),Z550,Z550⟩,⟨Z1373,(R Z5639 u117 117),Z1373,Z1373⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R Z6488 u116 116),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3633,(R Z7630 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1644,(R (R Z5747 u102 102) u117 117),Z1644,Z1644⟩,⟨Z2680,Z6752,Z2680,Z2680⟩,⟨(R (R Z4367 u63 63) u127 127),(R Z7820 u101 101),(R (R Z4367 u63 63) u127 127),(R (R Z4367 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4857 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z999 84),Z5449,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1848,Z5976,Z1848,Z1848⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7018 u108 108),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4967 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1203 u20 20),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2189,Z6276,Z2189,Z2189⟩,⟨Z3437,(R Z7444 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z580,(R Z5051 u117 117),Z580,Z580⟩,⟨Z1430,(R Z5661 u102 102),Z1430,Z1430⟩,⟨(R u57 Z2512 57),(R (R Z6564 u28 28) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3692,(R (R Z7728 u108 108) u116 116),Z3692,Z3692⟩⟩,⟨⟨(R Z783 u15 15),(R Z5335 u93 93),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u1 Z1677 1),(R (R Z5801 u63 63) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2831,Z6806,Z2831,Z2831⟩,⟨Z4738,(R Z7852 u116 116),Z4738,Z4738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4884,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1027,(R (R Z5480 u63 63) u127 127),Z1027,Z1027⟩,⟨Z1925,Z6044,Z1925,Z1925⟩,⟨(R u126 Z3306 126),Z7138,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u106 Z470 106),Z4986,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u57 Z1251 57),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2247,Z6340,Z2247,Z2247⟩,⟨Z3503,(R Z7502 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z5227 u93 93) u109 109),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u126 Z1539 126),(R (R Z5701 u63 63) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2596,(R Z6648 u116 116),Z2596,Z2596⟩,⟨Z3780,(R (R Z7758 u28 28) u101 101),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5362 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1740 106),(R Z5821 u109 109),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z6844 u28 28) u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4785 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4903 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R (R Z5498 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z6124,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3337,Z7227,Z3337,Z3337⟩⟩,⟨⟨(R Z514 u15 15),(R Z5006 u102 102),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1326,(R Z5617 u109 109),Z1326,Z1326⟩,⟨(R u46 Z2299 46),Z6416,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3572,(R Z7578 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z680,Z5280,Z680,Z680⟩,⟨(R u79 Z1585 79),(R (R Z5730 u102 102) u109 109),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2637,Z6717,Z2637,Z2637⟩,⟨Z3858,(R (R Z7783 u101 101) u108 108),Z3858,Z3858⟩⟩,⟨⟨(R Z887 u20 20),(R Z5390 u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1791,Z5841,Z1791,Z1791⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6872 u101 101) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4841 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u20 20),(R Z5426 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1829,Z5866,Z1829,Z1829⟩,⟨(R u121 Z3047 121),(R Z6978 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4952 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),(R (R Z5536 u93 93) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2099 57),(R Z6228 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3412,Z7298,Z3412,Z3412⟩⟩,⟨⟨Z557,Z5037,Z557,Z557⟩,⟨Z1389,(R (R Z5646 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2461,Z6504,Z2461,Z2461⟩,⟨Z3642,(R Z7641 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z754 79),(R Z5316 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1652,(R (R (R Z5751 u63 63) u102 102) u127 127),Z1652,Z1652⟩,⟨Z2738,(R Z6760 u108 108),Z2738,Z2738⟩,⟨(R (R Z4465 u63 63) u127 127),(R (R Z7828 u108 108) u116 116),(R (R Z4465 u63 63) u127 127),(R (R Z4465 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4871,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1007 84),(R (R Z5456 u102 102) u109 109),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5992 u28 28),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u126 Z3195 126),Z7044,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4972 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1208 u20 20),(R (R Z5568 u93 93) u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2207,Z6292,Z2207,Z2207⟩,⟨Z3447,(R (R Z7451 u28 28) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z589,Z5205,Z589,Z589⟩,⟨(R u84 Z1434 84),Z5678,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2535 121),(R Z6580 u101 101),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3725,(R (R Z7737 u28 28) u108 108),Z3725,Z3725⟩⟩,⟨⟨(R u79 Z788 79),Z5343,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u65 Z1695 65),(R Z5807 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2851 u63 63),(R Z6819 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4743 u109 109)⟩⟩,⟨⟨⟨Z141,(R (R Z4888 u63 63) u127 127),Z141,Z141⟩,⟨Z1046,(R (R Z5484 u109 109) u117 117),Z1046,Z1046⟩,⟨Z1931,Z6060,Z1931,Z1931⟩,⟨Z3320,(R (R Z7161 u101 101) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z477,(R Z4991 u102 102),Z477,Z477⟩,⟨(R u121 Z1271 121),Z5592,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2251,Z6356,Z2251,Z2251⟩,⟨Z3521,(R Z7518 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5236 u102 102),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u126 Z1545 126),(R (R Z5717 u102 102) u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6664 u101 101),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3803,(R Z7762 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z845 65),(R Z5367 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1753 106),(R Z5826 u109 109),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2912,Z6848,Z2912,Z2912⟩,(R Z4791 u109 109)⟩⟩,⟨⟨⟨Z269,(R Z4929 u109 109),Z269,Z269⟩,⟨Z1107,(R Z5503 u117 117),Z1107,Z1107⟩,⟨Z2041,(R Z6148 u101 101),Z2041,Z2041⟩,⟨Z3352,(R Z7244 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z519 u15 15),(R Z5010 u102 102),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1337 u122 122),(R (R Z5624 u63 63) u127 127),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6436 u108 108),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3594,(R (R Z7591 u28 28) u101 101),Z3594,Z3594⟩⟩,⟨⟨Z695,(R (R Z5288 u109 109) u117 117),Z695,Z695⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5734 u102 102) u117 117),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2662 u116 116),(R Z6727 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3862,(R Z7791 u108 108),Z3862,Z3862⟩⟩,⟨⟨Z895,Z5400,Z895,Z895⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5847 u117 117),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u121 Z2957 121),(R Z6881 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4820 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4848 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R (R (R Z5430 u63 63) u93 93) u127 127),Z943,Z943⟩,⟨Z1833,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1833,Z1833⟩,⟨(R u121 Z3060 121),(R Z6990 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4957,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5541 u63 63) u93 93) u102 102) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6244,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3420,(R (R Z7360 u28 28) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z5041 u63 63) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1393,(R (R Z5652 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2489,Z6524,Z2489,Z2489⟩,⟨Z3649,(R (R Z7650 u28 28) u116 116),Z3649,Z3649⟩⟩,⟨⟨Z771,(R Z5323 u117 117),Z771,Z771⟩,⟨Z1656,(R Z5791 u109 109),Z1656,Z1656⟩,⟨(R u126 Z2809 126),(R Z6775 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4589 u109 109),(R Z7834 u101 101),(R Z4589 u109 109),(R Z4589 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4875 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1017 84),(R (R Z5460 u102 102) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1876,Z6012,Z1876,Z1876⟩,⟨(R u126 Z3203 126),Z7061,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z441,(R Z4976 u93 93),Z441,Z441⟩,⟨(R u84 Z1226 84),(R Z5574 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2232,Z6308,Z2232,Z2232⟩,⟨Z3472,(R Z7459 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R Z596 u108 108),Z5215,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1440 84),Z5691,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2548 121),(R Z6596 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3742,(R Z7743 u28 28),Z3742,Z3742⟩⟩,⟨⟨Z796,(R Z5348 u117 117),Z796,Z796⟩,⟨Z1712,(R Z5812 u117 117),Z1712,Z1712⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z6827 u116 116),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,(R Z4747 u117 117)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4892,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5489,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u46 Z1942 46),(R Z6080 u101 101),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z3324,(R Z7192 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u106 Z482 106),Z4996,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1288,(R (R Z5600 u102 102) u109 109),Z1288,Z1288⟩,⟨Z2261,Z6376,Z2261,Z2261⟩,⟨Z3546,(R (R Z7527 u28 28) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z5246 u63 63) u127 127),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1554,(R (R Z5721 u102 102) u117 117),Z1554,Z1554⟩,⟨Z2617,(R Z6684 u116 116),Z2617,Z2617⟩,⟨Z3823,(R Z7767 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z853 65),(R Z5371 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,(R Z5830 u109 109),Z1765,Z1765⟩,⟨(R Z2925 u116 116),(R Z6854 u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z4796⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4935,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1114,(R (R Z5508 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2052,Z6176,Z2052,Z2052⟩,⟨Z3359,(R (R Z7255 u28 28) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z529,Z5023,Z529,Z529⟩,⟨Z1341,(R Z5629 u109 109),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6452,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3611,(R (R Z7595 u28 28) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R Z703 u110 110),Z5296,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1633,(R Z5738 u102 102),Z1633,Z1633⟩,⟨Z2667,(R Z6738 u28 28),Z2667,Z2667⟩,⟨Z3868,Z7798,Z3868,Z3868⟩⟩,⟨⟨(R u84 Z902 84),Z5409,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5852 u63 63) u127 127),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 Z2961 121),Z6906,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4825 u63 63) u93 93) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32307 ok32307)
