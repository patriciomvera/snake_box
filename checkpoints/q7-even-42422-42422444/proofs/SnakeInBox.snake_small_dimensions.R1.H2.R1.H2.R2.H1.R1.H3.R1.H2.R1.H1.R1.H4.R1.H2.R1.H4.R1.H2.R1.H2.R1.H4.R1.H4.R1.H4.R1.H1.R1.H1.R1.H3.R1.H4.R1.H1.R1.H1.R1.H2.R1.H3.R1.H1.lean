import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s32371 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211615) (lf 155653) (lf 155653)) (node (lf 88521357631641) (lf 8265123235300205346880) (lf 88521357631641) (lf 88521357631641)) (node (lf 15235375299) (lf 1103500668712976446) (lf 15235375299) (lf 15235375299)) (lf 131407143526567)) (node (node (lf 385055) (lf 136349643374616) (lf 385055) (lf 385055)) (node (lf 15503581351) (lf 1130488177992351752) (lf 15503581351) (lf 15503581351)) (node (lf 1486246157188972619) (lf 104462731952136) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 62129856716849)) (node (node (lf 810733705035423876) (lf 8412580083304722071596) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12819226791) (lf 16442884116) (lf 12819226791) (lf 12819226791)) (node (lf 119311441748167) (lf 107762474844186) (lf 119311441748167) (lf 119311441748167)) (lf 2105589)) (node (node (lf 1270064574955216914) (lf 8855401025763917086774) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 12282290327) (lf 1130494776941264932) (lf 12282290327) (lf 12282290327)) (node (lf 6376087631) (lf 130856380121176) (lf 6376087631) (lf 6376087631)) (lf 3211553))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671490523280) (lf 123159664394326) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 56630687883331) (lf 134703462613062) (lf 56630687883331) (lf 56630687883331)) (lf 1630361895557480490)) (node (node (lf 2214731785) (lf 8265123213309972791320) (lf 2214731785) (lf 2214731785)) (node (lf 1342130966160048171) (lf 1130534357481406472) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 15839297676) (lf 7010501415318493364236) (lf 15839297676) (lf 15839297676)) (lf 2056437)) (node (node (lf 100615985488019) (lf 100067638165556) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702701) (lf 1103500666028621846) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769431) (lf 96768029491236) (lf 66526963769431) (lf 66526963769431)) (lf 1157561459784024256)) (node (node (lf 1946329101) (lf 136352327729216) (lf 1946329101) (lf 1946329101)) (node (lf 1116998272919437464) (lf 1130534359360454692) (lf 1116998272919437464) (lf 1116998272919437464)) (lf 6510338129) (lf 3309867))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 136354475212896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035945575462789314) (lf 138003608223824) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1941677)) (node (node (lf 5570207763) (lf 105563585773596) (lf 5570207763) (lf 5570207763)) (node (lf 1351106279510458404) (lf 1103486371706159116) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714439) (lf 6493992585651732906004) (lf 16040714439) (lf 16040714439)) (lf 2007269)) (node (node (lf 18143619751945) (lf 126455917625396) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466419) (lf 1130507970409906202) (lf 1466419) (lf 1466419)) (node (lf 136903762043081) (lf 7969849220534656024624) (lf 136903762043081) (lf 136903762043081)) (lf 3547567)) (node (node (lf 2214846487) (lf 123159664394326) (lf 2214846487) (lf 2214846487)) (node (lf 105565935550638) (lf 1130525563401519142) (lf 105565935550638) (lf 105565935550638)) (lf 140752589619360) (lf 3277119))) (node (node (node (lf 1155085) (lf 94568200896536) (lf 1155085) (lf 1155085)) (node (lf 12148056197) (lf 8855491115348650704982) (lf 12148056197) (lf 12148056197)) (node (lf 12101460473106039078920) (lf 6493884492663606050824) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 7449927727)) (node (node (lf 15944596496389) (lf 100067101294636) (lf 15944596496389) (lf 15944596496389)) (node (lf 3288719399) (lf 1103472078591655956) (lf 3288719399) (lf 3288719399)) (node (lf 6107586627) (lf 6493992586751244533782) (lf 6107586627) (lf 6107586627)) (lf 16577781975)) (node (node (lf 14563877015) (lf 105565330604086) (lf 14563877015) (lf 14563877015)) (node (lf 12148170901) (lf 1130507970812559392) (lf 12148170901) (lf 12148170901)) (node (lf 52232909840411) (lf 130854635290686) (lf 52232909840411) (lf 52232909840411)) (lf 3260687)) (node (node (lf 12819095703) (lf 131957099724906) (lf 12819095703) (lf 12819095703)) (node (lf 141300197630113) (lf 1130534359763107882) (lf 141300197630113) (lf 141300197630113)) (lf 8634112179769926238370) (lf 3424585)))) (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (node (lf 123708011454623) (lf 8855464081656258527296) (lf 123708011454623) (lf 123708011454623)) (node (lf 1459205866317692932) (lf 16845881406) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 131407143297191)) (node (node (lf 1302673) (lf 117657945423896) (lf 1302673) (lf 1302673)) (node (lf 1368229) (lf 1130494775062216712) (lf 1368229) (lf 1368229)) (node (lf 14698504387) (lf 111059801817096) (lf 14698504387) (lf 14698504387)) (lf 141303419363505)) (node (node (lf 47832446984211) (lf 119858310889516) (lf 47832446984211) (lf 47832446984211)) (node (lf 1450033) (lf 1130488178931875862) (lf 1450033) (lf 1450033)) (node (lf 135804250415303) (lf 7010555469509138186272) (lf 135804250415303) (lf 135804250415303)) (lf 2007229)) (node (node (lf 86871888846994) (lf 9150611981338590085174) (lf 86871888846994) (lf 86871888846994)) (node (lf 1499317) (lf 1130500274499485732) (lf 1499317) (lf 1499317)) (lf 123710025195679) (lf 3195173))) (node (node (node (lf 2483134469) (lf 3539313) (lf 2483134469) (lf 2483134469)) (node (lf 6644080675) (lf 131955757547606) (lf 6644080675) (lf 6644080675)) (node (lf 12027736550504451858498) (lf 1130525565549002822) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 9224444023324234301610)) (node (node (lf 5436088337) (lf 94568469331996) (lf 5436088337) (lf 5436088337)) (node (lf 129204227498147) (lf 1103466580496564236) (lf 129204227498147) (lf 129204227498147)) (node (lf 6376005711) (lf 7010555458514021908492) (lf 6376005711) (lf 6376005711)) (lf 2056439)) (node (node (lf 819742003801809042) (lf 105565196386356) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 132504104607919) (lf 16845553686) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426882073) (lf 118758262374436) (lf 66526426882073) (lf 66526426882073)) (lf 3219847)) (node (node (lf 86322065875085) (lf 126457259802696) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058221) (lf 1103486373450989606) (lf 12685058221) (lf 12685058221)) (lf 53332689952801) (lf 3244337))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 40133852274697) (lf 40133852274697)) (node (lf 29140078338053) (lf 136354743648356) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120453701) (lf 1103503968992739416) (lf 44535120453701) (lf 44535120453701)) (lf 62129856929871)) (node (node (lf 12013707411) (lf 109961632350236) (lf 12013707411) (lf 12013707411)) (node (lf 95119232770189) (lf 134699570298892) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434569) (lf 7969849205141493235732) (lf 62127843434569) (lf 62127843434569)) (lf 8121147495)) (node (node (lf 10330573015638421454868) (lf 8855401024664405458996) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12148170915) (lf 137999044706330) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930329) (lf 107764890763326) (lf 136904298930329) (lf 136904298930329)) (lf 3227913)) (node (node (lf 4228112411) (lf 126458467762266) (lf 4228112411) (lf 4228112411)) (node (lf 105015575691422) (lf 1130534359494672422) (lf 105015575691422) (lf 105015575691422)) (lf 6778806339) (lf 3440961))) (node (node (node (lf 1206988890464952324) (lf 8855211858086892765208) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 8412526040113556504708) (lf 8634112174264247173210) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502109321) (lf 7969669054559328321544) (lf 119310502109321) (lf 119310502109321)) (lf 132507192090799)) (node (node (lf 83417800140907063963435012) (lf 8043600165833586163756) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243499) (lf 1103475377126588436) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 104463671476246) (lf 14430134467) (lf 14430134467)) (lf 206716307161176)) (node (node (lf 119307280490633) (lf 8486403093894271664182) (lf 119307280490633) (lf 119307280490633)) (node (lf 9002857884217955877012) (lf 1130512368859136032) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126021967331868874) (lf 118760409858116) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3277077)) (node (node (lf 1318945) (lf 8486403099391829803072) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 134701986218032) (lf 5033730115) (lf 5033730115)) (lf 195719848296484) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (node (lf 123705863938193) (lf 117661166649416) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369576645) (lf 134703328395332) (lf 15369576645) (lf 15369576645)) (lf 1071983720075411622)) (node (node (lf 1695903) (lf 126454038577176) (lf 1695903) (lf 1695903)) (node (lf 11879620745) (lf 1130507969201946632) (lf 11879620745) (lf 11879620745)) (node (lf 1053962173398212802) (lf 122054918258696) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1153054011731837104)) (node (node (lf 10256777044238889312274) (lf 131952938975276) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 62125695672337) (lf 1130494776001740822) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002144061571270) (lf 8781505950983259668512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 210014640652382)) (node (node (lf 119857371898002) (lf 1572928) (lf 119857371898002) (lf 119857371898002)) (node (lf 2039991) (lf 1130512369127571492) (lf 2039991) (lf 2039991)) (lf 122610245099679) (lf 3211559))) (node (node (node (lf 9463472261) (lf 3539315) (lf 9463472261) (lf 9463472261)) (node (lf 11208532131) (lf 126458467762266) (lf 11208532131) (lf 11208532131)) (node (lf 118211393167559) (lf 134703731048522) (lf 118211393167559) (lf 118211393167559)) (lf 15906726117)) (node (node (lf 11879456909) (lf 98966515908636) (lf 11879456909) (lf 11879456909)) (node (lf 128654538801323) (lf 1103472078054785036) (lf 128654538801323) (lf 128654538801323)) (node (lf 7449731147) (lf 118756651761676) (lf 7449731147) (lf 7449731147)) (lf 2056419)) (node (node (lf 963870386419851410) (lf 128654940913716) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106114751766673) (lf 1130491477735243802) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426767385) (lf 8191327237512327004198) (lf 66526426767385) (lf 66526426767385)) (lf 3285391)) (node (node (lf 103914654638221) (lf 1785946) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564735) (lf 1130512369261789222) (lf 1564735) (lf 1564735)) (lf 53332287299617) (lf 3391797))) (node (node (node (lf 1188989885655097348) (lf 3506559) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 10773348923200854310916) (lf 131957099724906) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453641) (lf 16443490398) (lf 44535120453641) (lf 44535120453641)) (lf 7584211023)) (node (node (lf 14161207443) (lf 125354795368476) (lf 14161207443) (lf 14161207443)) (node (lf 6936768500368374268044) (lf 16845471756) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396644407632502259728) (lf 9932767252) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 974935)) (node (node (lf 84122774184073) (lf 117659958689846) (lf 84122774184073) (lf 84122774184073)) (node (lf 819754100241744018) (lf 16845586458) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1117012018962432152) (lf 111063425695806) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3178765)) (node (node (lf 6375858207) (lf 126458870415456) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028256) (lf 1130511270018580522) (lf 175926223028256) (lf 175926223028256)) (lf 15772459235) (lf 3195205))) (node (node (node (lf 10537279629) (lf 100065759117336) (lf 10537279629) (lf 10537279629)) (node (lf 1324087980348203042) (lf 9150639026026098540640) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 972888033719779464) (lf 87970057289736) (lf 972888033719779464) (lf 972888033719779464)) (lf 131407411994799)) (node (node (lf 86321931657363) (lf 105564659515436) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449600047) (lf 1103486372243030036) (lf 7449600047) (lf 7449600047)) (node (lf 981902380672499858) (lf 10066984982) (lf 981902380672499858) (lf 981902380672499858)) (lf 16712130777)) (node (node (lf 14563942553) (lf 123157516910646) (lf 14563942553) (lf 14563942553)) (node (lf 34638307581975) (lf 137999447359520) (lf 34638307581975) (lf 34638307581975)) (node (lf 794715) (lf 8781623065464292442182) (lf 794715) (lf 794715)) (lf 3293463)) (node (node (lf 53330676293661) (lf 125357211287616) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277955) (lf 1130525564072607792) (lf 13356277955) (lf 13356277955)) (lf 9003074083391570215076) (lf 3342673)))) (node (node (node (node (lf 1597603) (lf 3391851) (lf 1597603) (lf 1597603)) (node (lf 7084274890716363292816) (lf 128656283091016) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1026930679425286276) (lf 16443277380) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1925227)) (node (node (lf 1140957193) (lf 8043744270026546003992) (lf 1140957193) (lf 1140957193)) (node (lf 1400875) (lf 1130522262853320712) (lf 1400875) (lf 1400875)) (node (lf 15839346884) (lf 6272568601973985820684) (lf 15839346884) (lf 15839346884)) (lf 811059)) (node (node (lf 100615582834835) (lf 8634058105779951190060) (lf 100615582834835) (lf 100615582834835)) (node (lf 11216124826914795126800) (lf 1130507970141470742) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798002144061472918) (lf 118757993938976) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17249018081)) (node (node (lf 2214830107) (lf 125357211287616) (lf 2214830107) (lf 2214830107)) (node (lf 2039989) (lf 1130525563267301412) (lf 2039989) (lf 2039989)) (lf 1008928926440472734) (lf 3162411))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 11476983971) (lf 125359358771296) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 16845979722) (lf 127008023044291) (lf 127008023044291)) (lf 1974509)) (node (node (lf 792721505079361672) (lf 105563585773596) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 26941055131685) (lf 1103475376589717516) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 7010483405318030360596) (lf 13893198023) (lf 13893198023)) (lf 1859763)) (node (node (lf 48929945346069) (lf 117659824472116) (lf 48929945346069) (lf 48929945346069)) (node (lf 16174817457) (lf 1130494776270176282) (lf 16174817457) (lf 16174817457)) (node (lf 12691900407449987383320) (lf 104465013653546) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3350935)) (node (node (lf 846763051944411276) (lf 1917034) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592303) (lf 137999850012710) (lf 4362592303) (lf 4362592303)) (lf 140752589668568) (lf 3408183))) (node (node (node (lf 10268844169) (lf 8264843990133075312664) (lf 10268844169) (lf 10268844169)) (node (lf 125905692565667) (lf 9150566962934502342742) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 16443621486) (lf 48933166948361) (lf 48933166948361)) (lf 61030076833839)) (node (node (lf 1220629) (lf 136349911810076) (lf 1220629) (lf 1220629)) (node (lf 8707709974640019669132) (lf 1130485979774369812) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 8191048005539336503318) (lf 1728595) (lf 1728595)) (lf 7986667575)) (node (node (lf 10805780631) (lf 126456051843126) (lf 10805780631) (lf 10805780631)) (node (lf 169328347856916) (lf 1103473178908606496) (lf 169328347856916) (lf 169328347856916)) (node (lf 6376087627) (lf 8191327250706466537534) (lf 6376087627) (lf 6376087627)) (lf 3293453)) (node (node (lf 14966595743) (lf 131956697071716) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 1130522265135022122) (lf 106115691323553) (lf 106115691323553)) (lf 15504007363) (lf 3211591))) (node (node (node (lf 11610988677) (lf 1245208) (lf 11610988677) (lf 11610988677)) (node (lf 10847144912193109418018) (lf 1130480481410842632) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 58829979639883) (lf 6494019600652427411464) (lf 58829979639883) (lf 58829979639883)) (lf 1080995317913600174)) (node (node (lf 6641530511650192507012) (lf 128654404042796) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 134700107169812) (lf 16040468655) (lf 16040468655)) (node (lf 52232641470487) (lf 7010483408616565243930) (lf 52232641470487) (lf 52232641470487)) (lf 2056411)) (node (node (lf 50029725442067) (lf 131953610063926) (lf 50029725442067) (lf 50029725442067)) (node (lf 11437512780695877238806) (lf 16442982432) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034775) (lf 118760812511306) (lf 53332690034775) (lf 53332690034775)) (lf 3244315)) (node (node (lf 87045020344130017658339344) (lf 136352327729216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13624729795) (lf 1130511271360757822) (lf 13624729795) (lf 13624729795)) (lf 61029808136231) (lf 3178841))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 286725) (lf 286725)) (node (lf 106113677910173) (lf 8634058116775067467840) (lf 106113677910173) (lf 106113677910173)) (node (lf 8338874188302428700867) (lf 1130522266477199422) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 127008828350631)) (node (node (lf 647199) (lf 105563317338136) (lf 647199) (lf 647199)) (node (lf 15503646887) (lf 1103469878763061256) (lf 15503646887) (lf 15503646887)) (node (lf 12175328519692063694914) (lf 8781505937789120135176) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 202317723713616)) (node (node (lf 1237015) (lf 8855301941074556616748) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 16845537300) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748119) (lf 10335420442) (lf 119311441748119) (lf 119311441748119)) (lf 2105581)) (node (node (lf 87421711769747) (lf 9150548930943806783542) (lf 87421711769747) (lf 87421711769747)) (node (lf 16577388695) (lf 1103475378200330276) (lf 16577388695) (lf 16577388695)) (node (lf 105784551419033653416149022) (lf 130856782774366) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244321))) (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 125358687682646) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 138001997496390) (lf 56630687948871) (lf 56630687948871)) (lf 131407411765419)) (node (node (lf 3288473609) (lf 8855464059666025971736) (lf 3288473609) (lf 3288473609)) (node (lf 1342130966160039970) (lf 1130484879725854732) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 1695823) (lf 90169349013516) (lf 1695823) (lf 1695823)) (lf 2007267)) (node (node (lf 118208171532435) (lf 7084369478396991160372) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751783085) (lf 1130522263792844822) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348761) (lf 7969849213937586257956) (lf 53332287348761) (lf 53332287348761)) (lf 3162371)) (node (node (lf 88521223397525) (lf 1638472) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953559221) (lf 1103475378334548006) (lf 12953559221) (lf 12953559221)) (lf 6510338081) (lf 3391789))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 126459138850916) (lf 1351717) (lf 1351717)) (node (lf 1035945575865450695) (lf 2007120) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1957999)) (node (node (lf 1812127763) (lf 7896071240443822080028) (lf 1812127763) (lf 1812127763)) (node (lf 1351104630041640972) (lf 1130507969470382092) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040845519) (lf 6494019607249497178132) (lf 16040845519) (lf 16040845519)) (lf 2007221)) (node (node (lf 48930482233365) (lf 128654940913716) (lf 48930482233365) (lf 48930482233365)) (node (lf 3691421747) (lf 1130511268944838682) (lf 3691421747) (lf 3691421747)) (node (lf 119311441666201) (lf 104465416306736) (lf 119311441666201) (lf 119311441666201)) (lf 3383707)) (node (node (lf 4228128799) (lf 125358687682646) (lf 4228128799) (lf 4228128799)) (node (lf 105565935550622) (lf 16443031590) (lf 105565935550622) (lf 105565935550622)) (lf 1859683) (lf 3350935))) (node (node (node (lf 24740152582149) (lf 7895981166252251250712) (lf 24740152582149) (lf 24740152582149)) (node (lf 15369412773) (lf 8486511200076538052698) (lf 15369412773) (lf 15369412773)) (node (lf 119310502125765) (lf 7010429355525432049672) (lf 119310502125765) (lf 119310502125765)) (lf 110620845065368920025317422)) (node (node (lf 29139004497941) (lf 7379517379178834346028) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 1130493676355878932) (lf 4228259887) (lf 4228259887)) (node (lf 6107586579) (lf 6494019608349008805910) (lf 6107586579) (lf 6107586579)) (lf 16577781943)) (node (node (lf 88520954912905) (lf 7896071254737473241142) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685058197) (lf 1103489671583268896) (lf 12685058197) (lf 12685058197)) (node (lf 122610245066955) (lf 108864805060676) (lf 122610245066955) (lf 122610245066955)) (lf 3293455)) (node (node (lf 14966579351) (lf 136355146301546) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595480224) (lf 1130507971886301232) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1876069) (lf 3539273)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 88521223381137) (lf 8634112159970596012096) (lf 88521223381137) (lf 88521223381137)) (node (lf 13490495683) (lf 1103512763341062206) (lf 13490495683) (lf 13490495683)) (lf 135805189808295)) (node (node (lf 1433745) (lf 119856968712216) (lf 1433745) (lf 1433745)) (node (lf 1450151) (lf 1130496974085505032) (lf 1450151) (lf 1450151)) (node (lf 15772246211) (lf 9127460872) (lf 15772246211) (lf 15772246211)) (lf 140753663541484)) (node (node (lf 47832447049751) (lf 123156845821996) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737416622125) (lf 1130491477466808342) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311441649815) (lf 96767761055776) (lf 119311441649815) (lf 119311441649815)) (lf 1941693)) (node (node (lf 981871590655615122) (lf 8855473083357955145782) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12282405017) (lf 1103486373316771876) (lf 12282405017) (lf 12282405017)) (lf 123710025162959) (lf 3227941))) (node (node (node (lf 2483200005) (lf 3359091) (lf 2483200005) (lf 2483200005)) (node (lf 2886000675) (lf 136353804124246) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504854519879) (lf 16443293766) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 9224435015574619766954)) (node (node (lf 5436219409) (lf 94568469331996) (lf 5436219409) (lf 5436219409)) (node (lf 129204361715875) (lf 1130488178260787212) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449747535) (lf 96766418878476) (lf 7449747535) (lf 7449747535)) (lf 2023651)) (node (node (lf 963857191877664914) (lf 1474612) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12953460909) (lf 1103512760656707606) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769417) (lf 104464745218086) (lf 66526963769417) (lf 66526963769417)) (lf 3227907)) (node (node (lf 103914386186381) (lf 131954818023496) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058205) (lf 1130507971215212582) (lf 12685058205) (lf 12685058205)) (lf 6510288977) (lf 3260721))) (node (node (node (lf 1188963496839159812) (lf 3383707) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 55528894341157) (lf 128658296356966) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 16443441240) (lf 48933166964805) (lf 48933166964805)) (lf 62129856929839)) (node (node (lf 14161191059) (lf 117658213859356) (lf 14161191059) (lf 14161191059)) (node (lf 103915728511141) (lf 137998105182220) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192777) (lf 104463537258516) (lf 62128917192777) (lf 62128917192777)) (lf 8121147479)) (node (node (lf 10330573011789929414664) (lf 105565330604086) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12148170899) (lf 1130522264061280282) (lf 12148170899) (lf 12148170899)) (node (lf 1117015867454570696) (lf 8781532989073698357310) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3260681)) (node (node (lf 6375596059) (lf 128657491050586) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 1103478677137915946) (lf 1581121) (lf 1581121)) (lf 7181492323) (lf 3522881))) (node (node (node (lf 1206988891270258692) (lf 9150359763266782461976) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1368103) (lf 8855473103149164445786) (lf 1368103) (lf 1368103)) (node (lf 118760746303684) (lf 82472499068936) (lf 118760746303684) (lf 118760746303684)) (lf 132507192058063)) (node (node (lf 10182728842672787832836) (lf 8486322023603420708908) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7449468971) (lf 1130496974890811412) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 8781505945485701529622) (lf 14430134419) (lf 14430134419)) (lf 25233924214)) (node (node (lf 14563877013) (lf 8855337975369133785142) (lf 14563877013) (lf 14563877013)) (node (lf 1499191) (lf 1103492970118201376) (lf 1499191) (lf 1499191)) (node (lf 1126021967331868826) (lf 122058944790596) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3162391)) (node (node (lf 35736342749209) (lf 117660629778496) (lf 35736342749209) (lf 35736342749209)) (node (lf 5570601027) (lf 138000521101360) (lf 5570601027) (lf 5570601027)) (lf 125909316706469) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 123708011454621) (lf 119860189937736) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490495621) (lf 138001863278660) (lf 13490495621) (lf 13490495621)) (lf 1108012517094375590)) (node (node (lf 1695919) (lf 128653061865496) (lf 1695919) (lf 1695919)) (node (lf 1351817) (lf 1130512367248523272) (lf 1351817) (lf 1351817)) (node (lf 15906463941) (lf 7010429357724455305228) (lf 15906463941) (lf 15906463941)) (lf 140753663541424)) (node (node (lf 10256777044239291973655) (lf 136350985551916) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 62126769446929) (lf 1130496975025029142) (lf 62126769446929) (lf 62126769446929)) (node (lf 8191327264458147414166) (lf 108862389141536) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 210014640652350)) (node (node (lf 1286173) (lf 117660629778496) (lf 1286173) (lf 1286173)) (node (lf 16711606425) (lf 1103492970386636836) (lf 16711606425) (lf 16711606425)) (lf 1008928926708973774) (lf 3227943))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 11476967587) (lf 128657491050586) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 138002265931850) (lf 127007486189767) (lf 127007486189767)) (lf 1941739)) (node (node (lf 10805715081) (lf 98966515908636) (lf 10805715081) (lf 10805715081)) (node (lf 128654404575394) (lf 1130493675819008012) (lf 128654404575394) (lf 128654404575394)) (node (lf 6375989319) (lf 7969669061156398088212) (lf 6375989319) (lf 6375989319)) (lf 2056403)) (node (node (lf 1253401) (lf 131953475846196) (lf 1253401) (lf 1253401)) (node (lf 132504104607917) (lf 1103472078994309146) (lf 132504104607917) (lf 132504104607917)) (node (lf 12691900407449987498056) (lf 118758396592166) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3293443)) (node (node (lf 720662262378037388) (lf 1835104) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356211759) (lf 1103492970520854566) (lf 35738356211759) (lf 35738356211759)) (lf 141302345490649) (lf 3424565))) (node (node (node (lf 1188989885655154697) (lf 3539327) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11611185315) (lf 136355146301546) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964745) (lf 16846143582) (lf 48933166964745) (lf 48933166964745)) (lf 7584210991)) (node (node (lf 12013756563) (lf 126454307012636) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 1103512759985618956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716465226540187664) (lf 118757188632596) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 974903)) (node (node (lf 10268893333) (lf 119858981978166) (lf 10268893333) (lf 10268893333)) (node (lf 1482805) (lf 1130534358689366042) (lf 1482805) (lf 1482805)) (node (lf 1117015867454455960) (lf 972881979022901310) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3195149)) (node (node (lf 10805829787) (lf 128657893703776) (lf 10805829787) (lf 10805829787)) (node (lf 175926222913568) (lf 1130512369530224682) (lf 175926222913568) (lf 175926222913568)) (lf 15369789635) (lf 3227973))) (node (node (node (lf 11611021453) (lf 100065759117336) (lf 11611021453) (lf 11611021453)) (node (lf 1324114368627269666) (lf 9150639029324633423974) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 118760746303624) (lf 6272631650169745866760) (lf 118760746303624) (lf 118760746303624)) (lf 1080995317913796814)) (node (node (lf 99516339626131) (lf 1409068) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 1130507970007253012) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 8191327228716233981974) (lf 1761367) (lf 1761367)) (lf 17249018073)) (node (node (lf 14563877001) (lf 125356540198966) (lf 14563877001) (lf 14563877001)) (node (lf 65425170161687) (lf 1103500666699710496) (lf 65425170161687) (lf 65425170161687)) (node (lf 745501) (lf 122059079008326) (lf 745501) (lf 745501)) (lf 3490073)) (node (node (lf 35736342700049) (lf 126456722931776) (lf 35736342700049) (lf 35736342700049)) (node (lf 13624713411) (lf 16443113520) (lf 13624713411) (lf 13624713411)) (lf 1099008066820014244) (lf 3277139)))) (node (node (node (node (lf 106663500726404) (lf 3441003) (lf 106663500726404) (lf 106663500726404)) (node (lf 8265006124671624773784) (lf 136352864600136) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1630279) (lf 1130534361507938372) (lf 1630279) (lf 1630279)) (lf 61030076604459)) (node (node (lf 2214731789) (lf 8265105198911463276568) (lf 2214731789) (lf 2214731789)) (node (lf 58827026571307) (lf 1130525561388253192) (lf 58827026571307) (lf 58827026571307)) (node (lf 13557596300) (lf 6493929530858903093260) (lf 13557596300) (lf 13557596300)) (lf 679987)) (node (node (lf 118207768879251) (lf 8634112148975479734316) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494649641645491191824) (lf 1130512368188047382) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9076798001593970114710) (lf 7010528450110397169700) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17248952545)) (node (node (lf 15944730714125) (lf 126456722931776) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581209) (lf 16443015204) (lf 1581209) (lf 1581209)) (lf 1004422578034032798) (lf 3195179))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 12013854883) (lf 126458870415456) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 1130534361910591562) (lf 127008023109831) (lf 127008023109831)) (lf 16175177901)) (node (node (lf 1204243) (lf 1277980) (lf 1204243) (lf 1204243)) (node (lf 26941055131661) (lf 1130496974353940492) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 7969714097152671875092) (lf 14966972619) (lf 14966972619)) (lf 1728691)) (node (node (lf 18143619768329) (lf 119858847760436) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174686353) (lf 1130496975293464602) (lf 16174686353) (lf 16174686353)) (node (lf 123709622509769) (lf 11409162282) (lf 123709622509769) (lf 123709622509769)) (lf 3449251)) (node (node (lf 846764701413179532) (lf 1966192) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4362592287) (lf 1103500667102363686) (lf 4362592287) (lf 4362592287)) (lf 123709958062240) (lf 3424567))) (node (node (node (lf 13490069641) (lf 9150287705672744402968) (lf 13490069641) (lf 13490069641)) (node (lf 12148121765) (lf 8855446079352376918102) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852041) (lf 16846274670) (lf 48933703852041) (lf 48933703852041)) (lf 7449960527)) (node (node (lf 15944596496403) (lf 8855473069064303984668) (lf 15944596496403) (lf 15944596496403)) (node (lf 8707709976289488437388) (lf 1130488178797658132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 7969714098252183502870) (lf 6107619411) (lf 6107619411)) (lf 16712130791)) (node (node (lf 119307817394327) (lf 128655075131446) (lf 119307817394327) (lf 119307817394327)) (node (lf 1387137825643986964) (lf 1130494776672829472) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376087579) (lf 118760007204926) (lf 6376087579) (lf 6376087579)) (lf 3162383)) (node (node (lf 10671579287) (lf 128658296356966) (lf 10671579287) (lf 10671579287)) (node (lf 12953559201) (lf 1130525563669954602) (lf 12953559201) (lf 12953559201)) (lf 15504007331) (lf 3227975))) (node (node (node (lf 11611119757) (lf 119856968712216) (lf 11611119757) (lf 11611119757)) (node (lf 12282290339) (lf 1130484879457419272) (lf 12282290339) (lf 12282290339)) (node (lf 58829979607107) (lf 93467615510536) (lf 58829979607107) (lf 58829979607107)) (lf 1080995317645164718)) (node (node (lf 702645114753925252) (lf 131952938975276) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11745452199) (lf 137998642053140) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 96767358402586) (lf 52232641372183) (lf 52232641372183)) (lf 2105595)) (node (node (lf 1270031589472165906) (lf 136351656640566) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12819292327) (lf 16845635616) (lf 12819292327) (lf 12819292327)) (node (lf 6510338139) (lf 14496235600) (lf 6510338139) (lf 6510338139)) (lf 3277083)) (node (node (lf 87046200935750735069642768) (lf 8043744292016778559552) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161600707) (lf 1130512370872401982) (lf 14161600707) (lf 14161600707)) (lf 13208400242012121219142) (lf 3211609))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 123705863954589) (lf 8855419045659984740416) (lf 123705863954589) (lf 123705863954589)) (node (lf 1613893) (lf 1130525565012131902) (lf 1613893) (lf 1613893)) (lf 135805726941383)) (node (node (lf 647215) (lf 9150449835259330035736) (lf 647215) (lf 647215)) (node (lf 1035927981531652258) (lf 1130491476527284232) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14698537163) (lf 107761266884616) (lf 14698537163) (lf 14698537163)) (lf 202317723713584)) (node (node (lf 30238650343447) (lf 109962706092076) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 1103512760522489876) (lf 16040583343) (lf 16040583343)) (node (lf 122610110881991) (lf 8191327230915257237530) (lf 122610110881991) (lf 122610110881991)) (lf 2105533)) (node (node (lf 120407194837147) (lf 8486484158687564480566) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642742935) (lf 1130496975964553252) (lf 105015642742935) (lf 105015642742935)) (lf 123710025195735) (lf 3277089))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 2617548835) (lf 126458199326806) (lf 2617548835) (lf 2617548835)) (node (lf 12027664488512367419458) (lf 1103500669249847366) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 9224444023324234498250)) (node (node (lf 5435957257) (lf 8855491081263790243864) (lf 5435957257) (lf 5435957257)) (node (lf 96218878664867) (lf 1103464381473275916) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465227) (lf 7010528436916257636364) (lf 5436465227) (lf 5436465227)) (lf 2007251)) (node (node (lf 118209782145171) (lf 100067638165556) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953460911) (lf 1130525562327777302) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882121) (lf 104464611000356) (lf 66526426882121) (lf 66526426882121)) (lf 3187075)) (node (node (lf 88521223397517) (lf 117661166649416) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559213) (lf 1130496976098770982) (lf 12953559213) (lf 12953559213)) (lf 53332690018385) (lf 3178801))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078338083) (lf 128658162139236) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035945575865442498) (lf 2056272) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 62129856929895)) (node (node (lf 10134659219) (lf 8043645193033766928412) (lf 10134659219) (lf 10134659219)) (node (lf 97318390292645) (lf 1130512367516958732) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978770998051014) (lf 7231979442191768993812) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2023543)) (node (node (lf 48929945329673) (lf 131953475846196) (lf 48929945329673) (lf 48929945329673)) (node (lf 3557187619) (lf 1130512368456482842) (lf 3557187619) (lf 3557187619)) (node (lf 136904298930377) (lf 8191327243009885143088) (lf 136904298930377) (lf 136904298930377)) (lf 3178761)) (node (node (lf 6375612447) (lf 126458199326806) (lf 6375612447) (lf 6375612447)) (node (lf 105565935485086) (lf 16845684774) (lf 105565935485086) (lf 105565935485086)) (lf 6913040483) (lf 3375425))) (node (node (node (lf 9887652997286160605188) (lf 8412490000317058220056) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 15369281669) (lf 8855446081551400173658) (lf 15369281669) (lf 15369281669)) (node (lf 110514274869385) (lf 7969660047360073564168) (lf 110514274869385) (lf 110514274869385)) (lf 132507192090855)) (node (node (lf 29138736029701) (lf 100067101294636) (lf 29138736029701) (lf 29138736029701)) (node (lf 7449485359) (lf 1103473178103300116) (lf 7449485359) (lf 7449485359)) (node (lf 12470404365078690807826) (lf 7969849206241004863510) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 16577650871)) (node (node (lf 10805780629) (lf 8633941017687197483062) (lf 10805780629) (lf 10805780629)) (node (lf 12148056213) (lf 1130511269347491872) (lf 12148056213) (lf 12148056213)) (node (lf 122610245066907) (lf 111063828348996) (lf 122610245066907) (lf 122610245066907)) (lf 3326223)) (node (node (lf 14966841503) (lf 109964048269376) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 1130512369932877872) (lf 1597507) (lf 1597507)) (lf 195719848542276) (lf 3162443)))) (node (node (node (node (lf 1161964990027153412) (lf 3424613) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 123705863938201) (lf 8855473088855513284672) (lf 123705863938201) (lf 123705863938201)) (node (lf 125907571876035) (lf 1130534361105285182) (lf 125907571876035) (lf 125907571876035)) (lf 1108016365720846534)) (node (node (lf 1695889) (lf 123155503644696) (lf 1695889) (lf 1695889)) (node (lf 1368201) (lf 1130500272620437512) (lf 1368201) (lf 1368201)) (node (lf 15772377291) (lf 8191327221019652587528) (lf 15772377291) (lf 15772377291)) (lf 1153054011731837104)) (node (node (lf 10256632915856673923090) (lf 126455380754476) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 35737416605713) (lf 1130493676490096662) (lf 35737416605713) (lf 35737416605713)) (node (lf 135804653068487) (lf 855771895499833376) (lf 135804653068487) (lf 135804653068487)) (lf 1153058959936815292)) (node (node (lf 119857371906203) (lf 9150620988537844842550) (lf 119857371906203) (lf 119857371906203)) (node (lf 1581239) (lf 1130507971080994852) (lf 1581239) (lf 1581239)) (lf 123710025162911) (lf 3309861))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (node (lf 3422871587) (lf 123159932829786) (lf 3422871587) (lf 3422871587)) (node (lf 12027736550504854511682) (lf 16845946950) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 9224444022773874507946)) (node (node (lf 9731940489) (lf 8264916049926136627228) (lf 9731940489) (lf 9731940489)) (node (lf 95669055742114) (lf 1103469879031496716) (lf 95669055742114) (lf 95669055742114)) (node (lf 5302214727) (lf 104463000387596) (lf 5302214727) (lf 5302214727)) (lf 2023635)) (node (node (lf 963870386017198226) (lf 119858847760436) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11879686289) (lf 1130534358420930582) (lf 11879686289) (lf 11879686289)) (node (lf 53332287234073) (lf 108862791794726) (lf 53332287234073) (lf 53332287234073)) (lf 3252619)) (node (node (lf 88521223348365) (lf 136352864600136) (lf 88521223348365) (lf 88521223348365)) (node (lf 12684992669) (lf 1103489671985922086) (lf 12684992669) (lf 12684992669)) (lf 6510288929) (lf 3309873))) (node (node (node (lf 9740205143287027277828) (lf 3408255) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 55528894275589) (lf 131956831289446) (lf 55528894275589) (lf 55528894275589)) (node (lf 40136939708425) (lf 1103512765085892696) (lf 40136939708425) (lf 40136939708425)) (lf 7584211047)) (node (node (lf 10403111059) (lf 119857237147676) (lf 10403111059) (lf 10403111059)) (node (lf 97318390243469) (lf 1130525561656688652) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750363153) (lf 8781505944386189901844) (lf 53331750363153) (lf 53331750363153)) (lf 8121147447)) (node (node (lf 10330573015638421454856) (lf 109963377180726) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12282388643) (lf 1130525562596212762) (lf 12282388643) (lf 12282388643)) (node (lf 1008925627905540248) (lf 108864402407486) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3293449)) (node (node (lf 4228112407) (lf 131956025983066) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 1130500274902138922) (lf 35738356162593) (lf 35738356162593)) (lf 7181459523) (lf 3547567))) (node (node (node (lf 9731940485) (lf 98966247473176) (lf 9731940485) (lf 9731940485)) (node (lf 56628540137507) (lf 8855491117547673960538) (lf 56628540137507) (lf 56628540137507)) (node (lf 972888033719779464) (lf 84671522357256) (lf 972888033719779464) (lf 972888033719779464)) (lf 132507192058031)) (node (node (lf 10182836929063844724740) (lf 8633895976193365557292) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4228243495) (lf 1103478675661520916) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 107762206408726) (lf 14698569923) (lf 14698569923)) (lf 206716307161176)) (node (node (lf 10805780617) (lf 117659958689846) (lf 10805780617) (lf 10805780617)) (node (lf 34638307680279) (lf 1130514567882424352) (lf 34638307680279) (lf 34638307680279)) (node (lf 1126021967331803290) (lf 13288210502) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3227927)) (node (node (lf 35736342732825) (lf 119859653066816) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033746499) (lf 1103500667773452336) (lf 5033746499) (lf 5033746499)) (lf 1099008066820260036) (lf 3211601)))) (node (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (node (lf 123705863905425) (lf 123158724870216) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907571875973) (lf 1130522266879852612) (lf 125907571875973) (lf 125907571875973)) (lf 1108016365720617126)) (node (node (lf 113261375897744) (lf 131951596797976) (lf 113261375897744) (lf 113261375897744)) (node (lf 1450121) (lf 1130514566271811592) (lf 1450121) (lf 1450121)) (node (lf 13624713357) (lf 81373255860236) (lf 13624713357) (lf 13624713357)) (lf 140753663525040)) (node (node (lf 10256777044239291965458) (lf 8412679162496524402732) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 11215908654132681342992) (lf 1130500273559961622) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9076798002144061571222) (lf 10738073632) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 210014640521278)) (node (node (lf 18143888236565) (lf 119859653066816) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581237) (lf 1130514568150859812) (lf 1581237) (lf 1581237)) (lf 1008928926708973726) (lf 3260711))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 12013838499) (lf 131956025983066) (lf 12013838499) (lf 12013838499)) (node (lf 127008023060679) (lf 1130525565817438282) (lf 127008023060679) (lf 127008023060679)) (lf 15906726061)) (node (node (lf 11879456905) (lf 100066027552796) (lf 11879456905) (lf 11879456905)) (node (lf 128654538793122) (lf 1103473177566429196) (lf 128654538793122) (lf 128654538793122)) (node (lf 7449731143) (lf 82473304375316) (lf 7449731143) (lf 7449731143)) (lf 2056371)) (node (node (lf 18143619768341) (lf 105565196386356) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030833297) (lf 1130493676758532122) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691792317210438467608) (lf 7010555475006696325162) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3318163)) (node (node (lf 846764701413228692) (lf 1867876) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738356211743) (lf 1130514568285077542) (lf 35738356211743) (lf 35738356211743)) (lf 123710025179297) (lf 3522869))) (node (node (node (lf 10268778629) (lf 85772107743256) (lf 10268778629) (lf 10268778629)) (node (lf 12148056227) (lf 136355548954736) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852101) (lf 1103512765488545886) (lf 48933703852101) (lf 48933703852101)) (lf 7449960551)) (node (node (lf 14161240211) (lf 128653330300956) (lf 14161240211) (lf 14161240211)) (node (lf 8707655931444491223180) (lf 1130534357749841932) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396716473473078771728) (lf 130851816718356) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 7986798679)) (node (node (lf 119307280507029) (lf 123157516910646) (lf 119307280507029) (lf 119307280507029)) (node (lf 29140480991253) (lf 1103472079396962336) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 12751339582) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 10805829783) (lf 136354475212896) (lf 10805829783) (lf 10805829783)) (node (lf 12953575601) (lf 1130514568553513002) (lf 12953575601) (lf 12953575601)) (lf 15369789603) (lf 3342661))) (node (node (node (lf 95118293049477) (lf 105563317338136) (lf 95118293049477) (lf 95118293049477)) (node (lf 1324114369164140578) (lf 9150666050922397696102) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 118760746287240) (lf 6493992579054663139336) (lf 118760746287240) (lf 118760746287240)) (lf 1080995317913796782)) (node (node (lf 86321931657349) (lf 119858310889516) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879702695) (lf 1130512368053829652) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 118757322850326) (lf 52232775721031) (lf 52232775721031)) (lf 1153058410315284696)) (node (node (lf 7969714099905612644488) (lf 126456051843126) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437512784544503578662) (lf 1103503965234642976) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 794653) (lf 130855172161606) (lf 794653) (lf 794653)) (lf 3162395)) (node (node (lf 53328528744465) (lf 128655746220096) (lf 53328528744465) (lf 53328528744465)) (node (lf 14161584323) (lf 16845766704) (lf 14161584323) (lf 14161584323)) (lf 1892455) (lf 3359063)))) (node (node (node (node (lf 1089541) (lf 3457387) (lf 1089541) (lf 1089541)) (node (lf 8265006124671624773776) (lf 9150593976835685220424) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 47834058006599) (lf 1103492972668338246) (lf 47834058006599) (lf 47834058006599)) (lf 1630363545429098570)) (node (node (lf 3288473613) (lf 8412679151501408124952) (lf 3288473613) (lf 3288473613)) (node (lf 1342097980676988962) (lf 16442785800) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 15839346828) (lf 7010456379322219577356) (lf 15839346828) (lf 15839346828)) (lf 1666396739890462770)) (node (node (lf 118208171548823) (lf 8855473077860397006892) (lf 118208171548823) (lf 118208171548823)) (node (lf 11216124835161333678096) (lf 1130514567211335702) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1777753) (lf 93469494558756) (lf 1777753) (lf 1777753)) (lf 17248952513)) (node (node (lf 18143888187405) (lf 128655746220096) (lf 18143888187405) (lf 18143888187405)) (node (lf 2040001) (lf 16845668388) (lf 2040001) (lf 2040001)) (lf 1843297) (lf 3244331))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 12013887651) (lf 128657893703776) (lf 12013887651) (lf 12013887651)) (node (lf 963883583378350274) (lf 134704670638160) (lf 963883583378350274) (lf 963883583378350274)) (lf 1941733)) (node (node (lf 1543675923) (lf 131951865233436) (lf 1543675923) (lf 1543675923)) (node (lf 24741897609229) (lf 1103478675124649996) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 87970862596116) (lf 16040714443) (lf 16040714443)) (lf 9224480056518695862450)) (node (node (lf 48930482233367) (lf 123157382692916) (lf 48930482233367) (lf 48930482233367)) (node (lf 132504104607889) (lf 1130500273828397082) (lf 132504104607889) (lf 132504104607889)) (node (lf 136904298930391) (lf 8191327239711350259754) (lf 136904298930391) (lf 136904298930391)) (lf 3482023)) (node (node (lf 1302559) (lf 2031736) (lf 1302559) (lf 1302559)) (node (lf 11732417495893667069982) (lf 1130522264866586662) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1153045214564909216) (lf 3522871))) (node (node (node (lf 13490135177) (lf 6715389545532692463640) (lf 13490135177) (lf 13490135177)) (node (lf 11611185285) (lf 9150593984532266614870) (lf 11611185285) (lf 11611185285)) (node (lf 12101460469257547055112) (lf 6051162634893771505672) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 7449960495)) (node (node (lf 29138736029715) (lf 98967589650476) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 1103469879568367636) (lf 1433647) (lf 1433647)) (node (lf 5839151171) (lf 87970996813846) (lf 5839151171) (lf 5839151171)) (lf 16712130775)) (node (node (lf 10268893321) (lf 131953610063926) (lf 10268893321) (lf 10268893321)) (node (lf 12685058227) (lf 1130496975696117792) (lf 12685058227) (lf 12685058227)) (node (lf 6107586635) (lf 8781623061066245931070) (lf 6107586635) (lf 6107586635)) (lf 3211535)) (node (node (lf 12819095707) (lf 131956831289446) (lf 12819095707) (lf 12819095707)) (node (lf 106115557105825) (lf 16443064362) (lf 106115557105825) (lf 106115557105825)) (lf 15772442819) (lf 3293511))) (node (node (node (lf 774704907479523460) (lf 126454038577176) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15503515811) (lf 1103464381204840456) (lf 15503515811) (lf 15503515811)) (node (lf 1486237360290619458) (lf 96766150443016) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 1076488969238724782)) (node (node (lf 810733705035423890) (lf 105564659515436) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819226795) (lf 1103500665894404116) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 8191210137324945391642) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056429)) (node (node (lf 10404368998033204142098) (lf 8043744286519220420662) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819292311) (lf 1130534359092019232) (lf 12819292311) (lf 12819292311)) (node (lf 6510338135) (lf 14898937936) (lf 6510338135) (lf 6510338135)) (lf 3293467)) (node (node (lf 87046201075363972919820304) (lf 8265105220901695832128) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235342531) (lf 1130514569895690302) (lf 15235342531) (lf 15235342531)) (lf 13208400242012121219110) (lf 3227993))))) (node (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 123705863954585) (lf 8634103152771341254720) (lf 123705863954585) (lf 123705863954585)) (node (lf 55530236715075) (lf 16443228222) (lf 55530236715075) (lf 55530236715075)) (lf 135805726941351)) (node (node (lf 1216014783430770704) (lf 109961363914776) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 11879637157) (lf 1130493675550572552) (lf 11879637157) (lf 11879637157)) (node (lf 15772278987) (lf 108860778528776) (lf 15772278987) (lf 15772278987)) (lf 202317723467824)) (node (node (lf 47832447000599) (lf 117659287601196) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 1130534358286712852) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110881943) (lf 118757591285786) (lf 122610110881943) (lf 122610110881943)) (lf 2007277)) (node (node (lf 120407060603027) (lf 8855464076158700388406) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 1103478676735262756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025195727) (lf 3178789))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 2885984291) (lf 128657222615126) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106405347394) (lf 1130522267014070342) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 9224444023324234498218)) (node (node (lf 3288604689) (lf 9150666008041444212760) (lf 3288604689) (lf 3288604689)) (node (lf 129204361732267) (lf 1130485979237498892) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465223) (lf 93467883945996) (lf 5436465223) (lf 5436465223)) (lf 2007219)) (node (node (lf 118209782210711) (lf 9150404814656219037748) (lf 118209782210711) (lf 118209782210711)) (node (lf 16174686383) (lf 16442900502) (lf 16174686383) (lf 16174686383)) (node (lf 48934106505241) (lf 11006509092) (lf 48934106505241) (lf 48934106505241)) (lf 3195139)) (node (node (lf 103914654638235) (lf 119860189937736) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953559197) (lf 1130500274633703462) (lf 12953559197) (lf 12953559197)) (lf 53332690018337) (lf 3211569))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 55528894275619) (lf 131956697071716) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 138004682096720) (lf 1646665) (lf 1646665)) (lf 7584211051)) (node (node (lf 10403094675) (lf 8633941003393546321948) (lf 10403094675) (lf 10403094675)) (node (lf 97318390292621) (lf 1130514566540247052) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 855765298430066708) (lf 53331750412361) (lf 53331750412361)) (lf 991351)) (node (node (lf 48930482233353) (lf 136351522422836) (lf 48930482233353) (lf 48930482233353)) (node (lf 3557187603) (lf 1130514567479771162) (lf 3557187603) (lf 3557187603)) (node (lf 123709622395033) (lf 118759067680816) (lf 123709622395033) (lf 123709622395033)) (lf 3211529)) (node (node (lf 2080595991) (lf 123159932829786) (lf 2080595991) (lf 2080595991)) (node (lf 864796144030826654) (lf 1103512761730449446) (lf 864796144030826654) (lf 864796144030826654)) (lf 7181475939) (lf 3408193))) (node (node (node (lf 1206980094371930116) (lf 8633850929201975492632) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 125906229436549) (lf 9150593986731289870426) (lf 125906229436549) (lf 125906229436549)) (node (lf 119310502125705) (lf 81372987424776) (lf 119310502125705) (lf 119310502125705)) (lf 132507192090831)) (node (node (lf 29139004465157) (lf 7896026213243641315372) (lf 29139004465157) (lf 29139004465157)) (node (lf 3154468903) (lf 1130494775867523092) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 8191210135125922136086) (lf 14698602707) (lf 14698602707)) (lf 2039929)) (node (node (lf 10268876937) (lf 109963377180726) (lf 10268876937) (lf 10268876937)) (node (lf 103915996881045) (lf 1103490771094913056) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610245001371) (lf 13153992772) (lf 122610245001371) (lf 122610245001371)) (lf 3195157)) (node (node (lf 8191210140627843104918) (lf 8265042170506912530496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4765294659) (lf 1130514568956166192) (lf 4765294659) (lf 4765294659)) (lf 195719848542244) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (node (lf 106113677893777) (lf 8855491103254022799424) (lf 106113677893777) (lf 106113677893777)) (node (lf 15369543875) (lf 1130512371275055172) (lf 15369543875) (lf 15369543875)) (lf 1108016365720846502)) (node (node (lf 1433759) (lf 125354526933016) (lf 1433759) (lf 1433759)) (node (lf 1450149) (lf 1103486371437723656) (lf 1450149) (lf 1450149)) (node (lf 129207314800843) (lf 118756383326216) (lf 129207314800843) (lf 129207314800843)) (lf 132507124990128)) (node (node (lf 10256777031044749778962) (lf 128654404042796) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 62126769446957) (lf 1103473178237517846) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976533143) (lf 104464342564896) (lf 122609976533143) (lf 122609976533143)) (lf 7449862207)) (node (node (lf 119857237680274) (lf 9150666024534118629430) (lf 119857237680274) (lf 119857237680274)) (node (lf 1499289) (lf 1130511269615927332) (lf 1499289) (lf 1499289)) (lf 122610245099727) (lf 3162407))) (node (node (node (lf 4630814725) (lf 3424627) (lf 4630814725) (lf 4630814725)) (node (lf 6644097059) (lf 125358956118106) (lf 6644097059) (lf 6644097059)) (node (lf 127007083520195) (lf 1130534361642156102) (lf 127007083520195) (lf 127007083520195)) (lf 16175177963)) (node (node (lf 10805715085) (lf 8633850931400998748188) (lf 10805715085) (lf 10805715085)) (node (lf 1053937981860438178) (lf 1130491476795719692) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 6375989323) (lf 8191327223218675843084) (lf 6375989323) (lf 6375989323)) (lf 2023603)) (node (node (lf 963870386419859607) (lf 126455917625396) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16174686381) (lf 1103469879971020826) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769369) (lf 11140726822) (lf 66526963769369) (lf 66526963769369)) (lf 3260675)) (node (node (lf 103914654638229) (lf 1753174) (lf 103914654638229) (lf 103914654638229)) (node (lf 864795044384964764) (lf 1130511269750145062) (lf 864795044384964764) (lf 864795044384964764)) (lf 6510223393) (lf 3375413))) (node (node (node (lf 1188989885118226436) (lf 3441023) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 10773132750418740527108) (lf 136354877866086) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933703852103) (lf 1130534362850115672) (lf 48933703852103) (lf 48933703852103)) (lf 62129856897103)) (node (node (lf 12013723795) (lf 123155772080156) (lf 12013723795) (lf 12013723795)) (node (lf 130304007577741) (lf 16442818572) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843385361) (lf 108861583835156) (lf 62127843385361) (lf 62127843385361)) (lf 974951)) (node (node (lf 88520954929301) (lf 1490998) (lf 88520954929301) (lf 88520954929301)) (node (lf 12282388627) (lf 16442933274) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454570648) (lf 7969903271426765963326) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3326217)) (node (node (lf 6375596055) (lf 125359358771296) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 1130507971483648042) (lf 175926223028272) (lf 175926223028272)) (lf 15504023779) (lf 3178821))) (node (node (node (lf 95118293082253) (lf 98966247473176) (lf 95118293082253) (lf 95118293082253)) (node (lf 56628540203047) (lf 9150621011627589025888) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514207752328) (lf 7969714090555602108424) (lf 110514207752328) (lf 110514207752328)) (lf 131407411994831)) (node (node (lf 10182836931262867980292) (lf 9150404810258172526636) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7449468967) (lf 1130500273425743892) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 108861718052886) (lf 14698569875) (lf 14698569875)) (lf 25233924184)) (node (node (lf 119307817394313) (lf 119858981978166) (lf 119307817394313) (lf 119307817394313)) (node (lf 30239992635415) (lf 134700912476192) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126020317460381850) (lf 118760544075846) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3277079)) (node (node (lf 53328528777241) (lf 123158187999296) (lf 53328528777241) (lf 53328528777241)) (node (lf 5570617411) (lf 1130522265537675312) (lf 5570617411) (lf 5570617411)) (lf 1099008066820260004) (lf 3244369)))) (node (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (node (lf 123708011454617) (lf 125357748158536) (lf 123708011454617) (lf 123708011454617)) (node (lf 15369543813) (lf 1130525565414785092) (lf 15369543813) (lf 15369543813)) (lf 9076870067985174806694)) (node (node (lf 1187857) (lf 136349643374616) (lf 1187857) (lf 1187857)) (node (lf 96768164659336) (lf 137997836746760) (lf 96768164659336) (lf 96768164659336)) (node (lf 15906414733) (lf 6051207673089068548108) (lf 15906414733) (lf 15906414733)) (lf 811091)) (node (node (lf 87421443301523) (lf 8855401020266358947884) (lf 87421443301523) (lf 87421443301523)) (node (lf 11216124835161333678124) (lf 1103486372377247766) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9076770979996205891734) (lf 8191327234213792120864) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249018097)) (node (node (lf 18143888236557) (lf 123158187999296) (lf 18143888236557) (lf 18143888236557)) (node (lf 1482905) (lf 1103503965503078436) (lf 1482905) (lf 1482905)) (lf 1008928926708908190) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 15235063971) (lf 136354072559706) (lf 15235063971) (lf 15235063971)) (node (lf 118211393151171) (lf 16443326538) (lf 118211393151171) (lf 118211393151171)) (lf 16175177957)) (node (node (lf 11879587985) (lf 100066027552796) (lf 11879587985) (lf 11879587985)) (node (lf 1417261) (lf 1130494775330652172) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 7010456383720266088468) (lf 7449862223) (lf 7449862223)) (lf 1859795)) (node (node (lf 13745439023113) (lf 109963242962996) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953460881) (lf 1103473178505953306) (lf 12953460881) (lf 12953460881)) (node (lf 12691900403601495359512) (lf 96768432144426) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3326211)) (node (node (lf 846764701413228684) (lf 1884262) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4362592311) (lf 134701315129382) (lf 4362592311) (lf 4362592311)) (lf 141302345441441) (lf 3359031))) (node (node (node (lf 13490004101) (lf 8043483061248158040088) (lf 13490004101) (lf 13490004101)) (node (lf 15369281699) (lf 8855419057754612645974) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 1130534363252768862) (lf 44535120437257) (lf 44535120437257)) (lf 61030076833871)) (node (node (lf 7748434236364146507923) (lf 131951865233436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488486540) (lf 1103464382010146836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553901350691461298454544) (lf 7010456384819777716246) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 7986798647)) (node (node (lf 88520954929289) (lf 125356540198966) (lf 88520954929289) (lf 88520954929289)) (node (lf 169328347856932) (lf 1130493677161185312) (lf 169328347856932) (lf 169328347856932)) (node (lf 6376087635) (lf 1071961172301447230) (lf 6376087635) (lf 6376087635)) (lf 3260685)) (node (node (lf 12819112095) (lf 128658162139236) (lf 12819112095) (lf 12819112095)) (node (lf 12953575585) (lf 138000118448170) (lf 12953575585) (lf 12953575585)) (lf 15772475619) (lf 3162439))) (node (node (node (lf 10537246853) (lf 109961363914776) (lf 10537246853) (lf 10537246853)) (node (lf 1324114369164197927) (lf 9150666053121420951658) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1663051) (lf 91268592222216) (lf 1663051) (lf 1663051)) (lf 8855513644349823500462)) (node (node (lf 99516339626117) (lf 126455380754476) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819243183) (lf 1130514567077117972) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470535) (lf 8781623039076013375510) (lf 52232641470535) (lf 52232641470535)) (lf 2056427)) (node (node (lf 1269787) (lf 128655075131446) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578646) (lf 1130525562998865952) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 13556645962) (lf 1826911) (lf 1826911)) (lf 3195163)) (node (node (lf 53330676293657) (lf 131954281152576) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235326147) (lf 1130534360165761072) (lf 15235326147) (lf 15235326147)) (lf 61029808365607) (lf 3490135)))) (node (node (node (node (lf 872488965) (lf 3244399) (lf 872488965) (lf 872488965)) (node (lf 8265006124671624741008) (lf 119861129461846) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 56630687899719) (lf 1130514570432561222) (lf 56630687899719) (lf 56630687899719)) (lf 1630363545429098538)) (node (node (lf 5435957261) (lf 8634040080386325397528) (lf 5435957261) (lf 5435957261)) (node (lf 10994736874783114616866) (lf 16845438984) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 129755929673868) (lf 7010483400919983849484) (lf 129755929673868) (lf 129755929673868)) (lf 2023669)) (node (node (lf 118209782161559) (lf 8855491092258906521644) (lf 118209782161559) (lf 118209782161559)) (node (lf 11216124835161333661712) (lf 137998776270870) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 53332287348809) (lf 7010555471708161441828) (lf 53332287348809) (lf 53332287348809)) (lf 17248821441)) (node (node (lf 2214830101) (lf 131954281152576) (lf 2214830101) (lf 2214830101)) (node (lf 2039961) (lf 1103512761596231716) (lf 2039961) (lf 2039961)) (lf 6510338137) (lf 3260715))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (node (lf 15235113123) (lf 131956428636256) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278210) (lf 134705073340496) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 15906676909)) (node (node (lf 1812111379) (lf 136349911810076) (lf 1812111379) (lf 1812111379)) (node (lf 26941055082509) (lf 1130500272888872972) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 6272631656766815633428) (lf 14966972615) (lf 14966972615)) (lf 2040053)) (node (node (lf 48929945346057) (lf 125356405981236) (lf 48929945346057) (lf 48929945346057)) (node (lf 8855301943827497320592) (lf 1103486372645683226) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709622509721) (lf 118758665027626) (lf 123709622509721) (lf 123709622509721)) (lf 3514795)) (node (node (lf 2214846491) (lf 119861129461846) (lf 2214846491) (lf 2214846491)) (node (lf 864796144030826654) (lf 1103503965637296166) (lf 864796144030826654) (lf 864796144030826654)) (lf 140752589668512) (lf 3244351))) (node (node (node (lf 900803498022609028) (lf 7084324427007554584600) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 15369347237) (lf 8855464093750886432854) (lf 15369347237) (lf 15369347237)) (node (lf 12101460473106039095304) (lf 6272523563778688778248) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 7449927759)) (node (node (lf 29139004465171) (lf 98967589650476) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719403) (lf 1130491477332590612) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 6272631657866327261206) (lf 5839151123) (lf 5839151123)) (lf 16712130743)) (node (node (lf 119307280507017) (lf 136351656640566) (lf 119307280507017) (lf 119307280507017)) (node (lf 12148170917) (lf 1130500274231050272) (lf 12148170917) (lf 12148170917)) (node (lf 6107521051) (lf 8781650082664010203198) (lf 6107521051) (lf 6107521051)) (lf 3244303)) (node (node (lf 14966579355) (lf 136354877866086) (lf 14966579355) (lf 14966579355)) (node (lf 12953460897) (lf 16845717546) (lf 12953460897) (lf 12953460897)) (lf 15772442787) (lf 3342663))) (node (node (node (lf 253969) (lf 128653061865496) (lf 253969) (lf 253969)) (node (lf 12282355879) (lf 1130485978969063432) (lf 12282355879) (lf 12282355879)) (node (lf 1486246156383641666) (lf 7969849198544423469064) (lf 1486246156383641666) (lf 1486246156383641666)) (lf 1974385)) (node (node (lf 810731505810817156) (lf 8043645201829859950636) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16040452267) (lf 1130525562193559572) (lf 16040452267) (lf 16040452267)) (node (lf 103367511405016791359471638) (lf 104463939911706) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2056381)) (node (node (lf 1270064574955225115) (lf 8486466144289054965814) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16577454263) (lf 1103473179177041956) (lf 16577454263) (lf 16577454263)) (node (lf 6376087639) (lf 122060286967896) (lf 6376087639) (lf 6376087639)) (lf 3178785)) (node (node (lf 87046201075363972919787536) (lf 8412679173491640680512) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161633475) (lf 138001460625470) (lf 14161633475) (lf 14161633475)) (lf 131407143526599) (lf 3277145))))))
set_option maxRecDepth 524288 in
private def p32371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x398625884b5183d1f7e3ef8739810e1ce43b247358f1e1e5c39287350e8a1f747304eaf8ebe021a755c1e11d553986730804e9d5b0b241584eab85fa3aa61be83c89d4f1e5c40287dc9d4b0b94752868113b93a9637c8bb918463a7425a87970e6a1f74213842b07da13cc6198ea38976166a750c2731d3f088c15a4e9d845609ca74dcbe51d3317e41f6842c9d2f186c2b084809d2b0fb427d842c9d271be47444e918bf2109a747c01505693a3637b82711c0a088c5e682fd05693a2e7228b5e9d13143c2cd4e878df21bdc25884b51cbf2f9c6e08be485370c0414d81bd1cab0f1471fc38d0791247e3408c44923b1bdc48e8655123d0a6e62d8e3f05360c0471682eb06020a241bd828d07820f241e581e503c239547438e5f155e2a9c5598e5714f13a1e5af8b89151a395c58a4e5f8576027472f4e558df21bdc25884b7096a3954742cdc1185138fe14d8e3f1d0738245ef4e818eda043273fcb451b822d1a73ec04b0002043218dc31b010d399e73384ab152d39ee03283151cf31d4c73bc8450f4d0a6e144829a9ceb39bc0434e6b9cd6021a739c8330ed9283637b8a0f0caa2832738c6fd0df61a32737c76d1cdb20cc3af4e6b8ec239a611b810c9ccf0b9472e8a97010e1a0418dc7630636399639a87ac9cc7071c0e58b249cc300142134e5f85ca380272ec0ab01462a5a14dc3010536396e1bd83c89cb306b46fc4e2b90861daa14dc6ff0dfa0c0472982d318b602240de81e503c207740eb8bdf05d60a6c5c48b0d166a2d5c5cc80a7096e3964715813b051a2a1a72cc193032a01f401c8ae28537316c1808e5317be0bac0eb81e103ca06f414d8b5f162a2fc425b8e57051a2a3272bc023014204ec71ac04b1bfb021c48dcdfd0e890a6e62d83011ca60a6c5ef822705d6075c0f281bd0df21bdc35886a9057224641bd83c1050a0f2c18a860d0f4a37043928799053e186c72a4919814e02ac5b8477b90421dea14dc0151c0e006400886ff0dfa0c0472982d318b61bec37c86f704f609f41e0882507920f2c03e8091037a07940f081d703261244146868d1c6a0a6c58a8b0d16122c7459282b90c36158448c429b8dee395430d829b123e193448d429b89620a6c15c8b9c85372d7c59e8a8d17e204ec050829a9c6b38d45894b8f971e2a1c2268b909cab0bac5f38b9516da30d415c80a7096e380271acb5d179a2cec5ed8bd5014e0b9406184b70ac238d2729c6f704720ad2728c5f50859393e1ea837b07813936288812a9c970b840438e010ebe0f2c39683c10f260dac1384e499c0a0f2c1b583c09c3b38743c74e47838e0432722c1a51c61390e18a8dbf04e13906421878e9c7f1bfc37e86f705ae0b6c17e8e3a9c7b0b6c71dc233056938e642187d69c6f21143ae4e3582fa1ddc3948e298eba021a1ecc1d705ee0f641e2429b81861be437b8e29010e0a6c0bd89cb0eea15ec3928e338efe07ea714c0c31c51385e70b87629c631be40c64e2f8e4a1d140254e2d83ae0f5c1e24e2b8186021c714c75b0eba1d7c39287290e5a1dfc3bb876d03f605f42bc810e9c0f07746c64731818a04a2264c0a71c0e07e43bf87830f0a1c9439687310eb61d243d5808700a60c742648c469c4f09c4712c76f1c4720843ca4e21821a012c70fc76b1c3b210c3a24e1b908a1d9a704c6f71c1138663b8822b1c2f09c470ac7350f2d384e10985be9c23370428d4e0f909a206642388189c1b1e5c04387350ec5382e37c8e029c130bf41584e07837a1be40df81c116a6380c5964e05845609c2701c0cd0321380618a8dff810e1e946fec8430eb537ee37c86f701560c543d287250eb6021c25284a71be937e601c807c9bef1be437b84b3095e37d66178dc118752096044808b07911cf639e88249be71b1c3a187129b1b1be40c847bd8d8e36321e1c6b30d5210fc22084bf0a290f061e1808f07811d063a087bc8e871d0c4244df180e212826f7c405094137b636387149bd71bb41ac8de9906e1ec642387b08e7720e439d87c9079d1d0e3a188350dd9379e1d5870c9bcb07941e280930b31378e35f87170de9378636386ec9bbf1b4c38a4ddd8f8a1ede42587b69bb707c41e84dd99092212c3d74dd786860d626eac05d08e520be08383768ee720bc34e473f8e7e1dca6e9c6bf0de9374610985c08feb1cec3dd83768f67212c3fa433d90761eca194c33d065202526e7c071042206da6e6c6b10d4636626e5c2fd0559372618981f307a5371e17d82ae89c7138c3e7c409001a1f3c42187229b8b18cc24684989b871b4c1db83749b8312e41fc84909b7f1e3c42187a49b7b0e943864dbb889e321a6dcc43f0dc210f20b1c0b302c6017a11bc8210edd08d611a82370d7936de25c843c9b6b12ec2484db3816607540ab82189b631a2c34a82f91b5f130c04a44f1819613c26d6c4a509a90886059816f08d2017a10dc2210112086a6d5c0b7067d36a621284d11b4f1f5c6d2c8430fd5146617c867a8a27146435685129b472a542b08a9a8b2b1b0c13185f28b27165404885929b431b3429786ec9b3f190435986a51b3b0eb43864d9b8d661a946ccc3a70e19365e11c82ac9b2b1bac2f38d93906e202e423880a9b231acc35286410e19363e06580d5036936363758713106a362e42588489b131b343764d87861e1a1a6c2c23905f60a12160c30f0581) (ReplayFast.packedGroup 6 0x3aa479f887e86df278c35086b10dfa1bdc1b78b41051e2cd42f789d7049624c41ca8389133a2e761db895a86df382c18486a10d6a1ac435486fd0dee0a2c14783870bde256c4eb836f133a0e545ce893086df0adc7998e0b076e0f3c58c8bcf17561f1c173836f0f623c9a4f1c6a10d6a1ac435486fd0dee3ca45a88e0b13c62f8c6d0899d076e256c1c38389051224c45c485ef0496275a6d0c2b71e662f347058b1517c61bfc37d86f7071a0f8c4ad81d31e5e0dc41448ba693c70adc79986f70dfe1be437d8f47133a0e341ce839507360f8c4ad89e3126221fc0e98343031a39141098ed513a6090c6d08de99bd20d5a7a3c6fb0dfa1bdc187869513c13d1610983e29e870c7433f86729e8319fc33a4f29856e1bdc7048f231e3e2cec76e8e2d1d523ca443f8b311e7f2c2409d8a809e731b442be87149e6b0a241458b8d05722f8a793c36b1e6a0adc7998bcf1c162c6479382b9057a2f8c561829515223ce40de81df03a630145b08e571e7b12bc25984a91e771c945fe4f398162382c58c86f90dee0644722801716c2070472b84a3012a124417c8f3797fa12c46064f338dee3cca793c2b70dee2e341ab8293051e2a445f18f2715860aec5e7823305653c9e0518f251c162c647908af3017a04dc75587671e4d3cd679181dd07913cce15982b1002a023c6c64f3184460aca5cec24b17393cbe14c83df1c8a3b5455f82bd17113cb60e98e449e5717146ca4f29852a0a4c59e82b91669382e0ed8e0a9e4f1be47908af301d2064c0c6818f0112003c03e4f218df23c82792c6f9003e00845618af31e43031c0d4818e9e3f3c8c0ee8f1f1e420f12791c30505ee0c42790c3d517e93c7e0ee830906220c1472a4e59815e396278ec13b026e2b7c7228aa29093212c4248dec8ecf1d9c42287469e372cec30d8b469b47368c5404f1981863b8278bc6b10d521bdc78ac6130cf93c4e16f82e117493c4626185969e1f0c2437d86fd0dee0c441828e551e1b0244785c6950cf13c2625984af1dc53aa60f08ea89e0f02b475d4f05818e381a6fcc0891bf13c0e571813516193c060f0837d02513bfe0b683d70166086276cced9161206fc5854eed837a2d740df81c11676382c5894e699cd21d843ca80870cbe09e276aceed1daa2aea77ec13b00953bee37c86f717aa37045e94e4b85fa1bdc15882b5056e088c7254ef987960c7277bce6d1c093bd641987929de72c4c5758a8b1de304dc0864eef8146027453c4eed857e0aec5c24eeb8f063ba641987489dcf186c5da4ee58df21bdc25884b51dc72ed46e08bb09dc3021c7378114903f1be427984fb0b362f02188c311103d3b7e055808686230c4462d829b0dfa1bec35886a90d1a183c61c86f70df23704724cecf14173ae44ee491987e61282396c2bf00d11ca604883c88e4b1be437b8dc11845198e05380a315090c465fa8663014e0c441eb8b7a8623198c40f89190456316c30d8bf505ca1bf437d86f707820dac70287910e521e6c14f830d06221a34507466398b6246430d8663103e12c45fa82e50e5a06f40e081c70e4a0aec5bd8ad11c8a2d423ccc6f714161934506472584560a7c3cc879b0e4a1ca43d287911c920c5276ec39b1d830e3c1e0472d85ca021c3ad875f0e4a1cb43d287931d3a3b047024edb86ae3a0e6f486ea92333a0c5ef82b70cc6207c62d84b117ea1bdc17e82b51c5a00541118e071db224647254ed98382071c59846638cc62ca276bc79b1cee0c6276ac2b91565058e01981629d57008402546639d56198a769cbb50bf2307a331c663103d3b4642287529bff37fc18c481f85362f12331c663103e1be437b8ed11b8230e2768cc5b1d9f17e46164ecd86d63812765c6f90dee2ce45a385f91b822d1240fc1e11c16207c5a84ec581562ee240fcc5b103e186c331855f0dfa1bec37c86f71d893b266118e9318813b1e5628e9315993b16326868d14d9207e0f08e0b0cc6316c5fa82e505361be437b8ba5167617e45e98dc11d263b145ea8bdb0962072c2b080870eb61d743af87250e521cb43d287e70f26207c1388ec186d60f041e5864d0639207e37b86f90bf22f4c6e08bd50962207a75fc03b00f9198e0f08e0b18b62fd4172829b0df21bdc75f8dc11d26198c7558ba517b62cec5ea84b703c23a4c5ed856103963b040438ec581562f5a760c75d0ebe1ca439687e70f2609cc40fc00b08f9198e0f08ebf1d26382c62d8bf505ca0a6c331881f0c363b0c59c8ec117813b0e1158e9d053e1e44422879a9d83316c14d8bf51d7e0784331881f0c361be437b86b10d5215843078a68903f078474986f70df237047058b47176a30d40e5822b096e3b0472546639d261bdc37c8dc11c160b9433186810622207c5a38bb5186a072c74e84b71c1939b67368792903f12c4620881f0e5a1e4c74e8bc4903f1d7c04381cb1691198e7498e0b05ca3b0c258861b0cc6207c39687931d8a3a745e04ec58dfa1bec34686f90dee29b474e856116713b0e74986f70df2370470582e5168e2ed461a8e9d096e072c3c9872d0ebe021c760c0ab18653a4e25f8e929d7f316c14d86fd0df61ac435486171d721a344ee4ebd8eb6210c3a84ebb806201f275cc6f70c8e276a75bc6ff1d6a017c0ab815103693ad637f8eb3806200cc0dc4eb1803e1cd402782730e8a002c39287d7084d)) (q (ReplayFast.packedGroup 6 0x23c37c86f706d608c45e08c0516ee3d4c050813b17b60ba41448b990046089c72b804b0e8a210c3eb87231f3230d46e08491185200641f283f3050a003460b85f5021211342144f998122023c37b84ad096230a462b8f978c1219f27c9c61b186908c67ba8e9f03a607740de808f0df21bdc1188f2d17562d6c09d8e951dfa3c245d28f33056a0adc00a818f03263e4c422875300ca2adc7b58ba7079a0b8c7004f938eba1e0404383b303f13c2674f8efd1d2a3dd40e98b5b027607745d58f2d037a0ba471a4efd803e008455b8f2115cd3a5637c86f71e1108c6048808f0dee08c4616c4b7096637dc33e8609185908c67ba81d303ba08c43eb88430e8a3a540118f931dfa2d827c9ce95004608c43eb88430e8a3d4c7ba81d31f262d7477ec0a11df93e561788be09f2708c43ed88330ebe074c0de804705d2021c05086631eff0a2c5af4e9584621f6c419875f03a607740de82891efe2e345ab82e90142021a5c7c3cd063908c67ba82311d2a0a2404880470df21bdc5ca8dc109222e441f283f309f62e3c2124f7f9ea60a245c24e959eea07741b582311ca23d4c74a8bde9ca3024404786f90dee2ff46e0849117f600641f284fb1ca20a1274acf7503a606f41748e5716f508c67a98f7502ee09fc0e981dd037a08c430d8bcf16ba0bc41448e57170908c61b58f751efe08c42fa8e951f0e18241448b909f0f0a245d042318122023c37b82850cfa08c45d04f7f9ea63dd40e981dd037a024404786f71f0e19f47a985f51d2a18245fd8b691efe2f4a7c3cc0d16fa2f847bfc2e91cad3dee22684269eeb382c5944f518b52135a74fc1d303be077470581bd1eea3d445858b19164a02841768f7b010e1d7c4198793011e1bdc70282711d3e2c4a7a8c1d3008e3e1c7a880a10cc62d7a7a8cf7503a6077c0de8f7f05da388409d8b771f221e5c4028f509f23023c37b8e0504e23e3674f8b5c9c4339f4402879704e2001c0018e209f0f3dd40e981df037a023c37b8f7f05da3e347c38b77027639f440287971c0a09c47c7ce9f17b539f63a687711cf93e367bf82ed1eea074c0de808f014202645578f211ed62b7c5ae8137017a38147c5ce2502193e1e7bf82ed1eea06f4048808f0dee3e1c41087610f2a09dc2fa80870cfa3e2625b8df69f0f3dd47c38f811f1139b673682769f13074c5bd4f879eea382c0ee86b50d5209ac1c38f849eff3dd40ee81d303be06f437c8f2516c23014050813b00961d143a4884310661dac3c1810d022602ec2be8f7e9f0b1be44a94f8396da37045b44f818f0a1dbc0de86f90276043408980bb0af23dfe0c7819303f53de60de86f9027604340fc80bb1ef13dd67ba8e0b03be2c947bd81dd16320bb40e98b0b014206f437c80870eb6210c3a88f7f154e007c7c08f4915b2031c0c7819300cd3e067058f7f154e007c0ef8b251ef6077458c82ed03a62c2c05081bd1c6938be717875a9eff382c0ef8b251ef6077458c82ed03a62c2c05081bd010e1d6c42187451e422b640108f7d8282012a7bdc6f90dee12bc2598b1d1b822c6a7bac1d303ba023c37c86f706e23c945b080a10276012c3a28747108621143ad87531eea0b841738be3179e3ccc7b582b5056e2b0c00a80651ef3064c0c74f77895e021a7bac1dd03a62d8405081df180a06f479e80869ee72f8c1b88b149ee3070471886ff0df2064406381e9037602c405d819305ce08ac086876b0ede210c410877f0ec21e540fd808704f2167437c84a30cae02542cb82f91bee315a7b7c0c3038e0dc4739c17b1eb639cc3bc4e37801a021c71b87268f4320143d04e3b8dee2e2471d8bcc9edb0be433e4f6184663d823e9c8330fa53dae37b82c705613da675e80869ecf13446d2875a8ecf0be434540e9804202840ca804d0ece03a2796c0a101322d6c7968ab69ecb02fc05e8b391c162c427b1cf2f07a53d8637b82c505653d2609b8f489ebf3bac0fc49e38d621aa437b89e295c702647af4aa3803e00845718aa3059a2bba7afc065009a3d7677487549eb7030c0864f5985ee0f1276ecedd010d3d5e0a2813f15b13d5617982b49ea71bdc7944f518ec6021c25484af09661c945b64f4f814207040fc810d1e9b39cc3c14f4b8dfe1be40c68d8d018e06ec0308e0b1e3a2b647a4c14116153d1e3d088050eb10b3605882cd1d7d3cfe10b85c09e5f20e43e447398e721fc2794c23905f60ad24a1c9431e4f224c07188d49e4720143994f1f964a1c3c5964f0f88a2246e043891b00993b7641087609ca70f541e0487f8d8e1baa41cc83b107121463b18086900f2d047058b188fef1fdc403885086df04d41ac427f86de21fc7298b5104fe30223d3cbe30dfe1be437d86f707960f8c0e98191031a391400a80c703262b0c579809d004e01943a988450f4e0c5416e82df1b430ad45e7427f9c161bfc37c86fb0dfa1bdc13f8edd1e1e0f8c0e98191031a391400a821305ae0ad404985970df21bdc4e589d30af6314a13fc6ff0d6a1aa437e8edd173a0e1c13f8da0973b1bdc5ce4f0f8dee267276ec6f711f13aa637b8e0504e23a7c59d4e5390fe3c7c7878b3c9b43394c14482d290ff0dbc37b88f906560c844ce887f16a2382c37b86b50d520a2c1c3895b076e30224f1c60f0c26130433c487f878a077443f436f9e520dba43fc3d916623c8c37b8edd052a) (ReplayFast.packedGroup 6 0x3a7427d85f508862f92263c01f0006007405081bd0122023c37b82e1098e0c740438273032619fc3278679099110761b981e5027602840de81ff03f2064c20e876b0ede210c41087450f4a1d843ca804b003a000c00f84c717e216a45f544c7837a0244044808f0dee0b8418a831d010e09cc15b867f0c9e01f433c8ad4883b06f4050813b03f2064c0ff87bf06e6079408489c10186107408787a90f5a15f4419880517e21d243b182e100a6021c2638c4093832cd45a685a70afa2d2c08780bb017a2b6c01f836502d603e23dfc3730276028408481bd011e1bdc78487450e92210c419876b0f061ea40ff81f9083a2cf41708315056e0ae41588b3a883b064c0f281bd018606540cb810f0afa2fc45668aff05c20c5415b8df886e727041b58e5286db08c409d80a1021206f41b683731e5a10745a08be301863d6c7a7876b0326065c4218f8115861d1402682cd00462e3220ec1bd06da0dcc09d80a105da38821b9c36d03d2040c08481e7046204ec05081bd011e2ce45d580c31eb63d247a7876d156e064c0ca883315ce1efc6fc8f9f174a0ba41de436d83d2040c08481e70aee08c409d80a1037a023c20e8b391756030c1b9836d1e922adc5fc8193032a2b9c6fc82b71f3e2e941748ee5185a0b3443a8b8102d6008c1138bbd053a1e743cd8833108a1d243b68781009a043c28f81fe9dcb2eac5d282e9056e2b9c0de86ff0df61bf45d383e305a60d9449483590f6a1f344298e011dca1c427cfc2b71ed60b245d38b8105c6008c18a804b1ef33ba43d44bf982122ce409d80a1037a2fe27a4c109167204ec05081bd032e2fe2616c1bd0122023c37b8f6b059a2e945c082e9044e2fe40ca8ae71bf20adc199829d0cf21e6c5e488451dca38a25fcc0c31e9205ea20ec1e9021204ec05081bd0122023c37f86fb06e22d046d080c317f2064c0db8f7903f20f8c3c187851ed620cc4108bcf0e561d243b6876105ce043c04384f3185a01340068447083a0f9421e8bfa985b008c1478b8c97f30dc46d080a1020606f40448f8117fe3e7c00e801f004600945618b8d17f201f416682b7092a3dcc5fe82e1094a3802118c13b0142040c0de83cb04620dac1e08c2d06e23de47c08da117fe3e7c00f8023004a2b0c5c68bf9059a12547b98bfd05c212946fecdfd00a53e7e0848b41018607a408181e7027602840de80910df21bec37b804d0e8a210c391876b001a043c1f284f30922164c5fe85c107d20fb45fc8bfb1f37118c21e4da1811e1bdc111822b1b413e060f481030212079c5ff845108b63e045fd850518053de6084836b07820dc45a080c3027602840de81931ef207ec3c188330e921db47ba810f09e62ffc7c0c4470122114422b8bfb17f23dfe1f8843c9ef307a4084836b07820dc45a080c30206079c09d81bd0df216742c984f3021e1dac42187451eea3de4601850517f611445ff4f798b622ffa7bac13b1ecb02840294f498df21de43bb8833108a1db43c0810f03f63a06279859d0b2530b61e5823106d60f041db8baa846304ec0508103021206f411889c116723d6c3b5876f108620843a28761185a021c7408b811e13008c0254e8181420224025801d003e2adc166807d174e0b247894e73803e3a02616c091011e1be435a86b10d521bdc7728e9517922f0433e81e5070e2eac7c28b9d08f22ed46e08612938304ec0508109037a3cb44e08b3d1ce62cd47b08c2d167539ce09d80a1021206f4048808f0dee08947108e7d05de20145a987971e1127060de8f2d138204ec0508f5b0ed6210c3a28e73157e007c0254f2d827602841708e209ce704ec0de8f5b0ede20843ca876b10861d140508091011e1bdc7398e2100960bbc00180231cea3c2613a8e9f8bea19f2740c19700c939d65f08f61174139ce09d81bd014230b61738e20846308c437f81e9021206dc4e0c13b037a27047ad876b10861d143b788210f2a04ec05081bd0122023c37b8e2100960b8417382ef0006008c71d82751ed617d433e8be0938304ec0508109037a023c71082e105ce2cf47b58b3a846304240c9813b037a2ce40618e72821306f404786f90d6a1aa437b8e0b03ba077c0e98e9f1eea042411883871e5a2eac5e08b5b1dfa3c245d28f33056a0adc00a818f032627041e68f85174e3e047b58821156e1d5c03249c182763bf479681f91e9e1e147b2882115ce1d5c7908065156d08c6048808f0dee08c461682311ea604247ba81d303be077470581bd1cea2f3c5ae80a102762704043875f1e9220cc0008e8093833d4c5ae8091011e1aa437d86f70d660bc45f0867d0c1216fc5eb851b13822f4a7a4cf7503a63d4c5ae813b014238ba73acf7503a6077470581bd0df23de473a8f4902762d847cc8adf05d2007c0638087031e1d6c0c988430ea2019415d8f7e9ceb3de40848f7503ba06f47cd80011e4a04341748e749f3b0ba416f8be29f3708c47ba81d303be077470581bd0122023c35486fb0dee1acc7bc8e2f010e0ba41758b61181a19f430485bf17fe146c5fd89c18b5213ec4e04f99955e3c8456f4f7983a6395e0508429814a2dc2118cf5302123dd40e981df03ba06f46028b7717b602841748231010e1d6c3af884310661dfc3b68f79079a0a2c5f8423183be1be437b8f99186a370461484a7188104267ba8e9f03a6077c0ee81bd0122))) (q (q (ReplayFast.packedGroup 6 0x24437b808f0cf206647a9864717c20ae47c34e118df61bfc0f4819901221bdc04789c10cf20a6c1f18e11133e3d4c1e68f35179d38460cc8f5301221bdc04789c10cf20a6c18d86fb0dfe07a41f1899f079a303470884ab096212d479d4e11837a37fa706ce61185e12b461d4df98eb6021a4e0c6fb0dfa1a52214c3cd11e10c6e7ce82e3179d08c67a98bde83332f144e08091011e1bdc0cc867d0bea08c40ea831b08522ddc0508df901221bdc047867d0df21ac43548613188237042528c349bf306f4043875f10661e4c04786f709923a747c744299382024404786f7033219f42fa823103aa04240de8429166202845668c2d1b430ad411184c8985b2cec60bc22b09912b3637c86f7095e12cc73f44299382024404786f7033219f42fa823103aa06f437c8acd17f210a426484af09663e0a5fcc08f0dee088c1158bf8959b2704048808f0dee066433e85f5037a1be435886a90142184c20d8dc1159a088c003822b056a3bec2578561010e1d74422877703012b3626484a9095e30ca4e0c0910dee023c0cc8679046207844e082ed05c20b9c5e787ad17c5270604886f7011e066433c823103c22eac17482e3174a2e9c3d6c32f0561066611881e103320db61b682ef05e22eaa1b6cbc905da30320cccc5b0f5a0c6c37c86f703322f041b684b1096a1e667428c3486db0db45ed822b037a024437c86f7010e1d743af884510661e6c3ed82a30c3630d46e0849118520f941f985f90c9f3dec60b436d837a024404786f90dee0ad400c8223046612445cc8c35004612c426480870bea17e43ad8c29108625920ccc7ad04620784327819906da1e640f0870f1b411e6625b81bd010e1d6c42187a503c21324387808f0dee2f3c5f182b1056e193418c41998df61bfc11881e103aa193c1f184b7021206f40cc8b3916822cc459e822b079a1e62327c4b70f5a04240de80910df21bdc327827f1672270459d8f1b010e186c6e084910ebe3b2c5a283e507e620cc5a187db1ef5270608481bd0122023c37b82b51ed600641118aab003e021c264875b0bea17e44218b4512cb1d14566464f846207540f0864f0e1e2d82327c4b70f5a06f404381990eb6210c3a8823103c21c3c04786f7179e0ac47b582b71ce62b0a0ccc7ad01221be437b823103c2075425b81bd010e1d7442287770fce066424883e51b821d7c41987db0c9e2d6c5b88b6908a23a42327c23103aa1bdc37c81e1096e06f4043875d108a1ddc3f381991b821d6c42187eb0e1e2ffc5fd85a908a213420ccc4b7037a193c3878bfd0ac2186c0cc464f8df21bdc32749518c36272a3d6c23103aa395a327cb6d0c3615844e5423184622ca2264ce0d04e506662418009033205f218dc23103c62ca2118c6b50d52040c118831b0c9e25441d883870f5a13223dfc70f17c113261b889c105da0ec4081810912ca079c26487be92cb07645bd494d8df21bdc25884b51f051efe1d8810903ce2fc41ef894a8f5b08c418d864f12a20dc408186b50d520ec41c3830901461efc4a6837107621bfc37d86f703b20f8c26387ad12c9253617686f90dee254c4a6895a8f7f0bb41b889c109921efa4e0c10916a125464a88c088f330bbc05180870eb61d7c42188330f4a1e4c18e82730cfe19142fa879892a3023c1188b9d12a2193c18d810901221bdc7168b31138230b417082e705de2d7c5ae8b7d1c120ccc33c4c2d8122023c37b83d516be028c56d8b7d0cfa19e42fa867f063a1ea4419879304e63a747c64bf9856a2d7256dc6430621193e1188109011e193c5ce8adb168238b45984b9d83b207945b04adb811e08c43278951079627046044acd887e111c027482d908e20b434e49c1863608c4048808f0dee38b41e0836b0f7e0b8417382ef16be2d745be8e09065e19e23dfc0c313822db425781bd0f7d27060de8091011e1be437b8dc109222da400c84fb056a04545ae876f05ce388c7024951980a38b45bb464f863608c408186b50d520ec41b883871f0a2e7432787ad18a525360de8091011e1be437b894d04ee1e5c4028763010e11e432d8c3518ae370478b494d8122023c37b85f50caa19f462b47ad86e20bb40ec894d16d22dc40ec81bd014a129c3d6494d83b206f437c86f71b822db423c87bf96e202943d6c0870ebe20cc3c98f908f572d340ec8b308c9f0dc4176810916a20ec408181090aee079c264cf85018615dc08181bd0d521acc2c0857b0afe3b844aa8951040e145429d88710092253218dc2310206042404786f90d6a1aa437b86b316722d6c71681d9070e2eac5e0831b06e615845da8dc11762146c27d841d876e25421b9c3b71f090c6e1188b5b03b22f0474a808f1c5a2eac0848b39037a024437c86f706e62f2433c867f083a2e9415a82b100320adc2488bb50ac2131c1998ba701460b8c18d44c78df2265220ec23116b607645e0810302122ce437c86a90dee1acc20e89950ac215fc5da8e1113251076047823116b638b45d582e901221bdc1b98bc90cf219fc0ec8bc11d2a080c20e83df174d10760de808901460c6c15b82bb05722adc75f8b8086e708c45ad81d91782023c716836d8e1e2eaa118c36d04622f140f2813b01420dcc3df841d0f061e1441988210e921db43c987610f56012c09d81bd0002043c279813b014202440478053088e131c71d8bf105ce) (ReplayFast.packedGroup 6 0x8c425584b1186508c61188da09f83042437c859b09e610942288bd69b433a7c17881c9010e1d7c419876d0ab6042437c8fd31b422ef42af8c1f1d2612fc7e78b1c977b042437c8bb11d2612fc588859b018613cc282810f027e2ef25c8c75f10661e4c3ad88430f4a1d1417881090dee2f947e082b705660054111823304e22e441b583711e122c6c09981289f830bc418c86811845368617881c9010e1d7c41987930fb61d6c42187450212106c6d08bb51da609cc13b800b00060dac1b8842d00962c742798fc09b43021c3af88330fb6042437c83ed15663684049859b09e610942288bb89b431d7442287270eb6210c3c387450dee0ac415a82b70022005411182331702008c006804b049e02fc099835301fe2b9a559c3ed010e1d7c41987db02121be437b85f9085a13cc2cd80931b4105e6043855b02121bdc1798f611ed60ac415a82b7044605e45598fab8df21bec25f859b1f9a165a559c75b10861d447d58ac482f3021c3ae88450e4e1d6c42187511566008c7e38bb5156e0fb40bc4ab38eba2114393875b10861d445ca8ab307da007c0bcc17900c93f4e17881c9010e1d7c41987db02121be45ea8ba51d5a2f4c74984bf1f9e2c4a756c5f91f4e2f5a74fc55b1d3e0ec408486b50d521bdc5f08c3b1ea62f247568e0d08f23a4c1c38b2d06e2256a756cbe11ea62f241d8836d0392042437c80870eb61d7c42188330e8a1f6c7568c2f1d2612fc5968fcf8b36030c1b884f31dc13ab61f68ead08a2311a756c1090df21bdc212804f09e6007c011859b15aa2e840498eac9ceb1d7c41987930eb6210c3a28be11ea62f241d8836d02121bdc73a82f3044a3c2415a8271026600541b5837102522cb274fc2310df20424261859b03923f3c7c68e9f1fa63a4c2828fd1174a2f645898fd7827e3f561b88e209fa73f4c60f84a518453f4e25684a718653e3617182ed174d3a7e0848fcf0986072437b80870ebe20cc3ed87931f1a3f4c5e98ea105fe3a7a7e9c6f90986166c27981c91d263f445d28fcb16253f4637d86fd0dee0bfc7854ea18dee2ec45e982ff1d413e3637c81090986166c27986f71f1a0fb421684250bea114433e82ff17ad3f3e37c84c30b36165c35886a90df61bdc17c867d0c263f3628285c1016e02527e5c0c31f930dc4770455b8ab6314a7e3c5f909913f1637d86fd0dee1a043488fc38caa27827e0c133025d3efe5e08c570d621aa437b8c291f7b185c7ddc5f913b53dae1798f6a82f305e40064fb988a23ee432284d29f731144215857909a13ede1ec8b709f6b3ec45fd4fb397563ec61ea83c49f5f0fcc7d6c0b1094137de6178df718353eae00f806892cb1bdc7a982b5176a0064111823305de2e5404380230eb6132442185f512ca3b4a7d4cee90f3936fe18e8dbf1c093e9e25283ed1f4b11442134fa39c0a1e3c39a8f95908617d43d28f950ce93e860518099157d10a656382d7057610a27cfc425009a3e5e279813302553e5633f831c9c2f385c0434f938dee0bfc15a80190df212f42484f8f8bea13227c6c6f717aa30cc7a982ff014a0ad42288bb504660bb45ca8e73810e008c7394f8798ae13ec5964f85979e1efe3df8bda9f07311c3878c409f0330ec7bdc70f18693d6e27d89be821304247a7c0a518893d2659680c303013cf658c8b1d054238b279dc47d1df53cd630d84809e3f1c3c7c94ee5964a158458e4c0d9dca0ba41758bfb0c9e3032772cf53179e2f4c3278e109d7f20cc3954e979c223a5a6fac6f90dee37d274bcbcf05d63032748c18101863c7a742c09101121be437e86f700fa004c01e8491093139fe0438e738eb6210c3a2804e9cc3114409b804c833304dc087410983320a2c0844e5784fe3c6c5a94e2d8c36120a708c2e91f2937de012844d009d2e764218b658fd6134a327c6f71f2d0a8617480090016060423d82a282132fd4048808f0df61bf437b8f0b1c2204240cc8f53037a0a6c18d8b9d054206647a9829b063638440de86ff0df61bdc6fb8e2d010e2d943af8b5d07c620cc4ce87db0c36193a716c4b11cad2d960ec8e1103320a6c7a9831b054237dc0de80870eb6210c3d2870f17b60a245b28b989bef06647a981bd16fa2f840ec8c571bee021c3ad88430f4a3e1c5b2c2b906290a860cc8f5305360c6c7088109037a024437c86f705422d4c5be81d503b22cb462b80c31bee021c3ae875f108a20cc3bb87db0302158461d8dc1092230bc1f283f309f610942268c1a854304240cc8e1105363d4c18d8e2d037a0a84730861b1cae021c3af88330fb6193e72b80910df21bdc38786550c9e07645b68dc109222da41f283f3084e11345b2464f81221be437b8c351b82124461483e507e6193a72bc6f90dee253425b8e56854309fc1508e6196ba0764729c70f17b50a860de86f90dee1c3c72982a10f3621143ae8087129a395e25a81d90f310a8637d86fd0dee0a84187868d13c1394e37c86f71ca3157c4e54e2d9ea606f45cecb9d16c22d046068bcf180a075479e8b19010e030c3ae88450fce3a5c0de8f3d010e1d7c41987db0df21bdc5fe8e511b820dac5fd8e2389f63b82708c1990122023c37b89c10cf20a6c70883cd181138464e0819901221bdc047867905361bec37f81e907c638447118f53063606f47168dfb188d38b60de86511c01388e18786f7133a)) (q (ReplayFast.packedGroup 6 0x165c3f68da71f66316c2558f5309e61bec17a8c0d07920f641b583851d4a17042828bd316360bac78c4c0d812e05e43f68da71f66316c2558c0d1e153ece08486fb0dfa1bdc181864f0cf22fec1e283d50d29369e0848da718b612ac7d88f6706213ec61b68f0a9ecf0bdc7d84f0b8fda156c37c810902f2166c279809718072fec74985051632300c06181c7027e3bb60438e6f021d369e0bc855b0df61bf437b89e11b4e0b747854da78ab6025c0bc89e10fda1be437b8ed917f6369c6e084a517f93b6637d86fd0dee37f61828f0a9b4f1fb42ad86f9021205e42cd809717f63a4c2828b191806071c09f845b1bf927860848fd88fdb05e404b89e10fda369c3e8829b17fd1f4637d86fd0dee1f426d3c7ed13c2025c6d3831117fd3b2620d8f169b4f1fb420d8179012e3c5c1828bfe8fdb278437c855b021205e42cb859d0b3613cc04b84a708a21fb46d08c5b05362f8c34084d70fde20cc3ed8fc5085536861818da08fdb11444f086f90ab604240bc85970b3a166c27980971d5a316c354841b0d62185c3f68da69d5b11442538da105ba0c1417f8bcf175608ac756842507ca0fb47278bfc9d5b1bdc3eb87dd108620143f5879709ae09cc33f85f50ce5278614589e09d4b05dc0df8ed916c236a61c283c89b43129c37b86790cfa19fc60ac5f51b41278620d8179012e156c0848bd118b612d44f08da9182a1f6c419875f010e06fc7528fb716c13a961ec8bfe982b12d420d86f90212166c2798c1507ca0fb47278ed31e2a10aa727c6f90dee12426d4c2dd1f620db260ac4b50df204242cd84f3085a17e45dc49e1812e106c0bc8bd118b612d437c855b0212165c2ce845113c2305472785f91b522eac17583d9010e06fc5ad4e4f82f2156c37c81090b3613cc2cb859d08362f4462d84510d521ac430b8da69b53106c37c86f71da617e42488ba500323d526d3c4b51d7236862158da709ad305625a8f6693c3114420d817917a2316c25a86f90ab604242cb859d0b3613cc1f68da893b71fac2684179812e156c25f84c302f22fec18881090126025c2ad84bf1f6a05e604b855b098605e45ff83110212024c04b81791f622ffa0bcc0970ab6130c25d89db02f20a6c2af8bfc82f3156c26186fb0dfa276c3488c5b02f2114425d84bf0d621aa437b8617182a186c505864d13c130560848be71da63a92565c75f10661f6c3ad88430fd6114437c83ed1f4e10942fc84f3174e164c3408da093b7025c2ad84bb1596276c7278bfc93b7156c2618c5b02f212fc37d86fd0dee186c60a89db0c9a1a2c4f04c158d621aa43064acb812e156c0bc84bb012604245658fb117f92b2e2ad84c30d5212fc3588617012e316c04981090dee186c4ed85f91f6505e62ad84c3012e05e45658f5305362f3a565c55b09861bec37e81790d22316c25f86b10d52185c50587ed8bf23f145d3472585ca0bbc5d34179812e05e47a98e4f179d05e604b855b0986316c25d84bf0946024c08486b10d52185c39287ed02f23dac5e78ba507b20bbc7568eed0fbd05e604b8ac302f20f640df8aae8fdb1bf4030849c8e4b1bdc5ea8ed317fa0ac475c83c5066627720bcc55b0986316c25d84a315762adc17781788463007c1f680670eaa1d4c41988450fb61fb45c840978ab604241188097014602640528beb1d3e2b2c60a8fdf0e4a3b227f0c3711f7b186c4ad4ec9982a0ec42bb86b50d521bdc6198ec91f9e2ee41c383711fb2256c30d8c46982b12fc6114acb8ab608c40508099014a2b2c0518beb1d3e025c08480470df21ac4354841b182a165c7ef8bd11f7a311c30b8b71177212542da85f9182611b44d44fdf85ea025260ac55b097630527dec41b17a21e3e6198c470c361e3a74fcacb1ed62f5a5e8c6b10d521bdc5e84c15846202942af8c328f1f106c35886a90dee3ef45dc42319d3e08c43c74c0f8df61bf437b84ab1bea1f461818f0a8f1f1be437b855b097612441f98dc1181e0f94392802508ae013c3a388450fa21022118cfdf0ab6042474f84bb04621bec37e86f7096a129c623878f06063eb4785478f8df21bdc25d849107e60f9400b878e9827114c2268c148f1f0ba40848bb9182608ac012844d009e1d1442187230f1e003470280bf01860dac57d8b1f02a604a27efc6f90ab6042474f84bb0b2e16742cd84f30dee12441f983e51b8208c417481c9010e1d6c3af884310661fac3ed8fdf181e1c9422b84d09f5b1be437b849107e61bf417a8fad0129309e613845b09a13f7e5c88425089a304a327c3030c9d3f761e6899c9fb71bec37e86f71e153f6635886a90dee0be433e8fab0c253f3637c81091f82166c2798c2f1f9a1414061810f027e313a7e7cec9163d3f366178e9316593f2e0e48fca9f8312fc2618c2e9e2b11446194e9f8abe30e2740c68109a537de002804e9b43167426b4c179da6305a5e8c2f91e292ebe2618c4697231be422884251d021342118c1c90ab608c423b8b91175e3e4c5e88df509561c925e8c4b5094e311a5d7c4771df6129c5eb4b918df2042425d859b09e61bdc24883f307ca00646e083b117a23d4c7c982b506da0bcc043875b0ebe210c41987450fb637dc5d78b9117612ebe212842d089a17e45d74bd18df2042425d85970b3a1bdc24883f307ca11dc77d8bd11f8211343eb88430fd613445eb42319d3e) (ReplayFast.packedGroup 6 0x5e437b8e2d17b20ad4119830117562f8c5c682e11ce50c060bc86fb0dfa1bdc7c68087060239b62fa8e558d2a19d2716c4bd012611440bc86f71bef3e74043875b0602210c2fa87eb0cea19fc2694bd982f2025c0848bcd179e0b8c043875d1caa211427984fb09ea1ddc589855b8ab62f626d3c4a3094e12ac2528df50c9e3eb460f4da189863102551c08715461d724a8c6f90dee30a45ed8c571b82254461a4c2788a2042437c859b0b2e13cc2ce8da0981b3d340ff4c038df2271c4dfc57d137d2ef61f6847c97230604000804e958b021c3ae88450eee1e6c3f381ee94c707240e58c0482f30a2c0bc43018ebe20cc3ed875d108a1ddc7d38fa506022ff20bcc1091ece05e24f0ce6d010d0a861738e0483df0a8423e4179988a05e40f784a3094e12ac25289e11be907be0f78bab02f2025c08486f914c6166c2cb89e109e616741b68c5b18061be435886a90dee106c228842b0bf2185c3eb8a691086191c3f584d694c7025c25f84c309762fec62d8bfd0bf20fb46068fa692cb21143f341ef82f204240f784a3094e12ac2528fd91be907be0e48179012e042437c86fb0dee07bc2cd859709e63f641b680870eba1d7c42288330eee1e6c3f387db0eda10ac4b28fcd177a370474985051f963cf42e08fd3016e2726179809492cb1be4084859b09e63f640e480870ebe20cc3ed842b0eb6210c3f585970b3a2ec47e58b1b0a0e309a215c451085507be0e48179097e130c25d836d010e1d6c3af884310661fac3ed81ef17622ed41f68b9083df0724043875d108a1f9c3ad88430ea212ec25f8093012e1bdc0f784511f82307c240847d0c36001456241ef8392021c3ae88450fce1d6c42187450d52130c35884bf0c2e12ec04b81ef183e37dc23e41ef8392021c3af88330fb61d7442287770eb6210c3a2809702121be40c089c90176002400080c30bf210940268f97165905e60f783d902f230221ecc6f90dee12a4252879882f305e40f783d906da3a947d986f70df237040e480870eba21143f3809712ca116c73a8da71c5a072404b875d108a1ddc0c080bb0212298c7a48c4f02b6142c0954da78eba21143f380971b4d39d622381c907ca002c7c7843e92cb1bdc37c8dc10eba21143f387770eb6210c3a281c9012e3cdc4b2817f0302064c000804d026638b40848efb14c5259637b86f91b821d7442287e70392025c73a8f3b05e611f44b24efb816e3c2a1ecc6f90dee2f4417c867d1b8217d41ec8bc50392025c17680870eba21143f3847d18713a46043875b10861d14027800309910f661ec8bc4866b1bdc158833501290f6600581c905da13220bcc1ef012e1be437b8093094605e46028bfb039637042608bfd06da316c043875b0eba210c42287510fce11f400283d91e6a2f3a1ecc6f71ed60ac41ec8ac282f3128c0f780970df21bdc0e48e9106da021c3ae88450fce3a946e08f8102f2369c716ce2d1ef5369e37e847d1b4e3bea0bcc1ef012e3a4425181c906da021c3ae88450eee05e27c0c75d108a1e6c3bb81c91bea39d41508f809f672f047d8c70f17913e063ae88450fce128c04b847d1be93cde3ad88430e8a37da785c3df04313a96614870f185d3a460e484a301261bdc25e84c1183e2ec417680870eb61d7442188450ea21ddc3cd87e708fa00141508ac597a63dac1588ac507b30adc03441ef812e1be435886a90dee106c253845107b22f441b6861703de30145d58c5b039617e40438a690eb61d7c323884310661fac3ed84d70afa10aa0f7c41b07b22f441b68451094e025c08486f90dee0724043875d0ebe211441987770fb610ac27981ef1d4a124400b8e9102b204aa752c75f10661f6c3ae88450fce106c25380971d4a3e94785847d1da53c665d28f6b156d3c2e25380971d4a1d7442287e708fa30ea752c3ed1f01120e3878c3a83df129c228841b17a21d7c41987db08561d7442287e70eee1d6c42187eb0e8a072435486b10c2e1be437b8a6303de12441f284d30c9a3e920f7c6fb0b7e1144253841b012e07bc7d28ed30bf2120c5e08b5b0c8a3d42531c6fb0b7e025c37c8c5716fa10862d489c683df025c37c800500120fb4210804d02fa2db40f78a628857106c212842b07ca0fb47278ed318750f661ec8c08981b1f64551c8450fce11f21ecc451094e0c2408481c9181a0db4043875b0eba1d7c421884510661d143f587770fb63c2c2798f1907b22a8c099814f009a00140108fa5160e17e45734aa39d4a167426843d9812e05dc08486ff07b204ac0998153009a06d40118aa29e330724043875d108a1ddc04b8e909e171d7c41987db0eba21143bb81c908a2129c04b817908493a9604683df043d39563ae875f108a20cc3bb87db06021092606c4bd0392129c37e8c0d010e0ba41768ba51b4f3dac24e4c0d88a2129c20d80970212011c37c875d0ebe211441987770fb60c0421284f315b6156c23989a695b7314c27d8b288ab70f640b0812a87b3072405d81808603072404b81798012060204bc109012e05e405180a517fe3d9c5f5417982120f640bc83011cb50f661ec855b15b6156c3f6c1091ecd156e1ec86430fda025c37c86f717f63ec46e08f3687b305e462d8385860a042472a4179812e2ffc3f68179012e369c7d98c5b09560e1414d8be305ca3c2a1c2c09702f2156c37c81090b36)))) (q (q (q (ReplayFast.packedGroup 6 0xdcc26349cd879a131a3ccc6f90dee1e624a8ce8717ed1cd62518fd082f33b9c5e4409785660adc6ff4081810e1d7c41987930eb6210c3d286f71c0a3e3c1db8f42800b31140bc86fb0dfa001425184a7095612946fa8c0f1db21a5425384a507b2025c08486f90d6a1aa437b80811b823a4c5fe8bb5070e2c74215c37112a5020625284a7095637d437b84a30ce61ac4354861280131be437b8e5e800b05e4004831102f21bec37e80090d22025c37c842b139a00240028f531d2e025c04081790df61bf4348842b158a0724043875d108a1f9c3cd877714d100164a8842b02f21bec37e80090d22020404b81090df21cd400281c9038e2a8c531400580120db421581790df61bf43488081012e1bdc0028c5b17562b143408bef0bea37fc26482b71e610016004842b02f21bec37e8691012e1be44e6800906da021c3ad88430e8a025c04081790df61bf4348842b0e6a25446fa8bc9000a013c223845b08ae313c60d83f1087a13cc2858fcb16590016043875d108a1f9c04b800508f9254621581790df61bf400486910102025c5368f531d2e2b140e48950958b1be437b8c5b17f62f3c3408dc117b12546043875d108a1f9c3cd87771ea605e437d86fd00121a440408097158a12fc4a84ac58df230bc4e6c681139929b621581790df61bf400486910102025c39a84bf14c61bdc37c8097010200240bc86fb0dfa1a4421587351b820db40498ac518b62ff43408a6d1bfe186c15b82b1179d2b1604b8081001205e437d86fd0d221cd425f80930dee2b1415a82b104460adc7d980870ebe20cc3c980971c0209c41b58372958b021c3ae88450fce1e6c3bb80090102025c4a8c9510e1e29a66fa81ef17c11cd635886a9185e185c5f7442b82f21bec37e80090d22025c39a400981020424004830507920dec0bc842b1db2042418283c906d6130c2608bb118520b840e58e4b010e3bdc5e9442b97ca130476c4009810205e404b842b00123d4c3e8831b098612f42608a63183e2fec5628bd28013020421581090df229a400481c9038e298c5fd8aa39d122c62004c081085629a40bc80970dee00245d58fd105c22f3c043822b0eba3e3c422867d0ce61ddc045867f1bfe0adc15d82b915862e3401d807d032605fa004c1790df61bf434a808108560b8c043875d108a1f9c3bb8a69012e1be437b8673030200240038f8f08fa3b8a534c0970dee024c26184c114c62ec45fd82ed010e1d6c3af884310661e943c98a690bea19d433f8dff063a0adc1b982b106d638145e94a6997623a74750442b82f21bec37e86f717c62f940e484c11fa2193c5e68ba71f1a08ac7c781558d2a19ca040c179012e1be435886a90df61bf437b841b02aa1a44040829b18b6185c5f78a6b174e17e43238a68810305e437d86fd02aa1a440408451012e042437c87350856298c62d859b0b2e1a045f784f30b3a3052215c15508563d4c74b809702f21bec37e869115461cd2215c1790df61bf40aa86910102106c04b86b10d520db430b842b010e072462d8bef17c510ae20d86a90d62185c1b686fb0dfa1a4422881090df21d6c3af884310661d143ed8793085613cc2cd8acb17222fbe3408a6a972313cc0848bc91f0e013c0298003026609c41b5812e95972f8c180cbf70e1e2fc20aac08102f21bec37e86f71bfa05e404087d102121be40aa81c914c6166c2cb84f30b3a3ab20aac45102f205547ce830082ab05e40aa8acb1f1a0b845d54acb88a20c06043875d108a1ddc3ad88430e8a025c5c8415582f22f8c5e68f9305fe0c02040c179012e1be437d86fd0dee02047a9815505361a4439a8acb0392298c62d8bcf09761a045eccbfd0c3629b2565c09702f202047a9815505361bec37e86910e6a3a5c551c451010e1d6c42187eb1d02316a39ac6f90dee2fdc4e586471399055604080930212130c0aa8a631b52398a0aac0810126042472d81548e4b2fc427d8b1482ab12f4049845102f21bdc6fb84bd01023d4c0bc8097179e2f345ea82e307da2a8a040c451083605e404b86b10d521bec37e80810d22185c0aa87250392316c53586810e6a2f8a535c6f90dee29b432a8a6a8e6b2e9c73985f90e691c960bc8081062205e40408155010e106c35486b10c2e1bec37e869108a22f643928bc1179212ec5658ed314152f660bc81550e4a3ec45d547259d2217e462d41558e4a316a040c09308a205e408486f70986055404081cb14c62f045f883c507920f2c1b58bd91f462f6a5ecc0930dee0ad41588223056e390a0aac4c3012605e40848bd907920dac0aa8bc117e20b840438ef71ce905560bc815505322fbc78982e7174d2fbe0aa810901262f641e4836b097a021c3af88330f262fbc7028bb497df021c3af88330fb61d6c42187eb08a2025c37b83ed1f4e10942fa84f30cea19fc26b87498b3a300a0aac09302122f641e283cb097a11440bc86f71c5a0ad41588015044608cc15b8e7502aa0b845da8b810046013c3a28749108620cc3eb87a91f4e0c7c2fa8f4082ab024c0bc810917ce38ec1f68023009e1d1442187d70e46109400684f309f613d405f8b1517de2bbc0aa812a9ceb1bdc049845102120f141e58e2d05620adc043875f10661e4c7008e738212024c1e4836b1d1a2e9a716c6f7179a2e9417080871d223e543ad4bd98986314c25e809308a2) (ReplayFast.packedGroup 6 0x1f7e19a836d05e2001413f81090df238ec7058191185202ec06382f31c321f7c7058bd5162607347214e19965a2f845e481cd06e238646fe4e438df204240c880c70176382c002827f0962186c5d28aeb162604dc1b8810d0ede20843b08087014202645ae8e451575388e0028aa30df204240c880c70176382c62b8dfd1f121dbc41087611c46021a71dc1090dee2e3417982b115b70cb404a47dd866a0db4178800502121be437b8adb0b3613cc71d84770922006400b83e51b1a2d4c59c8ecb096a10b43ee88050f2e3d540028e9d167538ee17886f902122b6c2cd84f30b2e106c19a836d000a09fc35486b31c76382c614851705e614fc29d85b51e9e3d2c721887708a23c5430d8bd69c8704247a58e0b000a09fc5968be117922df41b88f709c77106c706800516a62ce45a38b8d0bf20fb47b0842d166a1f7411288050f2e09ca56dc33505e2001408486f90dee38ec24880171b1a2b6a71dc33508360db4178800504fe04247068b6518520bcc3df8f1f1c5b1be408481910176382c0028aa3165a3e1c5e483711dc2388e05080991b5930a637f86f918512e360028e5685e30bc45c68c1f8126001413f81090df21bdc5d784bb169230cc0c8861b002a0ad45eb4b8d866a3e0c178c28b05e11f7e30d8c3885e300141788b8d15460cd41b687de971b024c002827f02123f047d584bb171a186c60f47df814a128c04981090df21bdc3ef8e0b0322005405d80c7056a36a46e08bb116362bd41b881371cd536a6251800504fe36a4043875f10661db46fe861b176a2c746138af69bfb2cb45838c27179136a62518047174a2c4c1b880871cde3bca3efc0a50946024c002827f0df21bdc5a28b531b823c6c7b08f6b05622cd455582b7010e008c75e80688e93114405284a30fbe2c7457b8021026e246a178c33505e20a2c0bcc0930dee1be40848191002a0ad406380bb1c16001413f8749097605e4629c1cd165a2c74565c61b162505e670880a50946001413f8acb181e021c3af88330eda05e42fc8b2d160e309e1b88ef09597029425180930fbe30ec5da8acb163a314c57b47499c161aa420d80930dee1be40848191002a0ad470880c70176114405284a3000a1acc551851b1b52309c043875b10861fac3a484d09b5b2df47228ad49b5300145518e1118ae2f6c5e08b2515fe314e1158371026e39a2613ce1108a20294002827f010e1d6c3af884310661fac3ed84d11f7215e45968fc91791303e5f085f917490bc6002827f16a60bc47a98c2685e300145a982f108a20294251827f167217e46078c279e3612ec1ec4c0f800a3dac7588aaa96cb001456dcb5307b31c3c5a64335800a042437f86f905f23d3c19a8b4117fe38c40c880c7184e00144038b410df204240c880c715e604dc79284a3097a130c2608bfd180a2fec1f68c0e866b0be400281090dfe1be456d8c5315b60be40848dad16ca2f4419a8fab07b12d9637b82f91b5219e219ac6f705f22b6c33c867d0bea2d947a7800502121ad43548bd11f560cd41948aa306e60e1c7058b39185b0bb46164dad8dee0be433c841b17a236a6084833b1fbd2b6e5b280050df21aa435984c3098236a456d8b491b42382c58f851b1eb536a600284c3154613042518f4f05f22e3417480870eb6210c3a28da895b70a2c56d4bd989f6066256dc00509862a8c25e84a31e9e042437c8adb176a2d1c61a82ed17b12b6e00284c31546128c17c81090df21bdc60a8e0b0322005415a8adb05d2306e1768ba495b70fb42288f4f010e1d7c41987db15b6109260ac00516a12d967a782f9000a042437f86f916ca2d045ff8e310322031c6138005100e2d0437c81090322031c57981371e4a09fc25184bd098613045fe8c05182a2fea5b2cf4f05f2001408486ff0df2306c5b28c53969230a67188191018e309e614809496cb3d3c60d800502121bfc37c8c2716ca193c5a28e3103223f7c0638c2896cb1bdc37c8f4f18362f446e08c2705f219e45b282e9000a04247ec809515460f6405b80870eb6210c3f58c390cfe3d3c6d68c530b522dea613c6f705f23d3c60d86790cfe2d9417480050836129c2288bd1184e2a8c5cec087173a1d6a60dc00509862a8c26084bd09462d9417482f902121be4043875b0ebe210c41987450eda36a460d8b491b42382c0c88b1f0176031c6fbc4fb03322bea6d4c00502121be45a28e0b03222c6c0638af51b4f0084627c1370095306e00281090df229b45a38c351c16064458e80bb018e13ec0cc8af697b3382c0c88b1d01760dc47114b6585f2001408486ff0df22f645b28f5317ae2cec6d38e310322031c60d8fdf185302c405b81ba9837001459d8e0b16261be40848191018e2bac09b802104fe12f426184c115962f6c5c68c1588f6303e22884fb009a2fbe2128b919c721d12562c00502121be437b8b41158a2f3a5b2c2f902121bdc5b28679066a2f7a5b2cbd905f2001425e84c309822d945c68acb15460bb45c84bd98132029474f4b9189460be45368c44971b001408486f90dee2d145628bd296cb001408486f90dee2ce45628ba49597001408486f90dee2d1c5ea8ac59d1e0642551c1cd03a22c947058b4c94db114437b87df010e17d43ad8675108619fc5b247df8fbe3e9a414c8290f9a1f2c1e94a698e1e314a002cf4f0009131e1e6899486e7)) (q (ReplayFast.packedGroup 6 0x42437c8b3d16122d4c05184b5010e1d7c41987db012e393c1f283f31686113421284f309f6166c5a64155800a04247058b3d16a6028c25a80870eb61d7c42188330e8a1f6c04b8e4f002e0f941f98b43004a11347cf4081897a1f42004c6f70df201346e080050212002403f8083154612ec2cd8e4f123613cc1f283f31c16141c5a18b45182600945f7804e80130bc47c686f70df201346e08477000a04240408009168a2ec40518e0b0322031c536408185e2013404086f70df204240aa8191002e12440bc84bb1f0505567c6808108ee00145a98b3d16723b2c25a80a3012e393c1f98b43089a3a4204bc4bb16c902060028109097a393c00b8d8d16a10136002827f0102025c7a98b8d1c16314c04080971ea62e3437c81090322031c17887df1c16001413f8e11009a05546fa8b1d15ee008409b8e2f0cb6021a0aac081012e3d4c5c686f90212064406382f10fbe382c70881550462021a0aac00504fe3d4c392875b10861d140aa861b1b4e2baa0aac75b10861d146d38b06812f013404082f102121bf41b680971c1605540e681c31616391424e415585e20204026836d012e1be40848191018e1f7c7058afb01020db4178804d012e05540cc82318962316a0cccf330df204240c880c701761f7c70580870eb61d7c42188330e8a1db46fe819904623bf45888c4f15cd08c6043875f10661e4c3ad88430f4a1d4415b800504fe0c6432284c904ee000c112837100d22c341648aa683332c545778c27174d055637c81090322031c05d8e0b1c86386204bc00502122d4c5c68b3d168e2d1459c84b1012e07345518e931611025e051800504fe1bdc043875f10661e4c0aa8b0906e2278413886450446025a0aac00502123a4c1ec404d81020bc4002827f02aa3d4c5c68e0b0fbe0bd46298b8d0df204240c880c71c16384420d8e0d033208c458e8af7004204dc043875b10861d1478a804c84631be408481910176382c708841b000a09fc35486b30e4a021c3af88330eda08c42cd859709e6145c2da8f4b021d08c670880870eb6210c3bf8745000a09fc70587250df204240c880c71c62064c60f87dd0462186c78e8dad079a07e20cccb8d0df204240c880c70176382c20d8e0d000a09fc19a80870ebe20cc3b687250e92186c7c38199160d1d265758bd917b51c965658b2c866b2c7457b8c35026e13ec77642f597ce2f3430d8bf682ab106c0408005182a382c0aa8aa3123605e460f415585e202041b68c150df204240c880c7017600543548e0b0fbe106c70686b302aa0bd42cd85970a2e16d429d853f1e9621dc2288f15188e2ee45598e4285eb02041b682f1182a382c3ef86f90212064400a80bb018e055420d8e0d010e1d7c419876d103e0204178836d182a382c37c8109032202ec3ef841b1c1a0bd419a8f33056e106c35486b10c2e38b46ff85f91d710cd67b98b150e4a3b8217acc151c161f7c37c81090322005405d80c702aa106c70687490f7e305c71141558dee024c15a8da881030bc417a87d118520bd4178800502121be40408e0b1c6206440c980c71fb60bfc0aa81cd03a2070c551891b162a2b645898b0b0b3614140108e4516462a9c7e78f570576116c571415585e20bd461480811c1604243ef86f90322031c05d8f8d158a166c279815516222b9c5da8137021e1dac3b7884310421d143b08335010d055617a82f10df61bf437b815505ea1be40848ac50b3613cc1788c290102382c3ef8191018e3f6c17f80bb1f1a17d45668e9d04561e5c7c788050e9a1dc419a8b1d06e2045219ac4a506692b1617882f51852020470581090fbe1be40c880c71f1a2b1477e8b1115ce2f0409b8e951c692b1617882f51852020470581090fbe1be40c880c71fb60bfc7c68acd164a2bd45624b258dee27043394af5845617d47c78e9d095e1e5c5928aff100a0dc409b8e7c94db2c6c5368af4959b2bac5368b1281033e3400281090df22cf45a28b39014602042cd850f0a0a2c245a581cd1fad02060028fd1167608ac59e80a315462d34566808098530bd417887d105ea106c60a8e0b12360bc43ef86f9021206440638f8d1d920bfc3a48afb976a2b1658e8af714db0dc409b8e209237001408486f90d521acc0e681c315462c2c2cd85970b6a145a3efc1090142028c7458fa08e930fb42568f8d0df204240c880c70176382c043875b0eba1d7c421884510661d14393876d0f261d243ef881f96222b9c40f81988fbf1be40848191018e02ec705822b001a008456c83711c091d2637c81090322031c7058aeb1b4e2c4a17ac2f1000a042437c86f70126128c26184c11e9e2a8c17a8e0b0322005406382b506361d2458d8af5004204dc71a474985e2024c37b86f902120bd40c88015056a0c6c0638e0b000a130c55187df0bea1d2218dcf9d06362f323a4c74918891f7e37d86fd0dee39523eecf4f15d62c4c5eb80211cc10cd67a78b1f1b4e2bea17ac00509862a8c7a784c10946024c59e8b4716922d141718a6c85e3001413f81090df21bdc19a82f11682201c62d81911e4a005c0638af3026e0bd4175861b17fa37042488bfb094612ec7a78bff180a11440e7891a85eb0bc456282f3179d0bc619a81090df21bf437b82f10fba3d4c17a8c29171a12447d78fde8fbb0bc400281090df21bdc3ee87df1b8212445a280170321) (ReplayFast.packedGroup 6 0xdc414a8a7e833308ac04780910dee19f42fa81bd0d421be435886fd12b6254c13c849908f21e5c1f8803d100a1d8c043819908ca0a442f78418866b07640de8bd716ba2e9458984a501520dc44f043258a8e1702118c6b50d5205e41c380630012024400286fd0d66079c03f823106e6368c018849908ca0fc41108515087908c604886f7011e19e410183331d0905e600481e303aa0a54040c6fb0b7e001437c8da315362a5c2108a8480c7025c354800901222f4435886170d6a018c5da8c3b1da60c940488bd11876078c7bd4063801202445e8836d0d521ac430b8e0d037a023c35a86f707b20e1c03181d918b605e414c8f611ed60ac415a82b7044608c419a8bb116222d6c78c8b8107da030c0cb8029013600340408064866b0dc458d8b0b154e17e404d84c884632f14767895882f31aa4358861702f20cd45e240638d6a1aa41ec8387001202445e8808f0dee08c47c2806305610f66004809117a2078c18d4325870e0f9458e41798dee3ef40bc4115800a0c94545406387b2018c08a43d98d521ac430b8bc50d661aa428d86f90abe26144be8ecf1f0e30ba18dc295000a2a843878a9a801300240adcf6b00fd0456195837281033afc3aa407f8dfa127200ecf6900d1002635886a90dee002400e8e570392071c5318bfd17562f3c62d8b191d26186c30b8fbb17f5007603f8b41039a2a8c00e8b0880ff07240e38a6316320076749807e80130014004815b1cae0c6c1ec80810d6a1aa41c381090df21bdc00e8bb5163a30ec11580c306e2256c3878655186a09e425f859b0f2e13cc40287710229007620d86b50d520e1c08486f90dee0c9405a801d0abe272c392861b06e22f22031c5611dca0dc45e0401d8df21bdc4a9895b08f21584392861b08f6030c5e48c571f8208ac2cd84f31f9604543b7876d104220cc397879f0ef2003414e817b003a018c15b819300fa2b521ecc00501021aa40ad86b10c2e1ad4004838707b22ed458e8c3b1da60f961b8895887b30c6c0ad86b50d5200241c3829506490e1645a83b711710cd637b837116362cb43928fba864b001437b8a8914fe3f84550431b82b6395c35a86a900120e1c08480050df22a2c5e78bd5174a2c4c5f080c306e205e472984bf0b3613cc08a876f10421e541488b850623089413841798df21ac43548bd30c2e303c2af898482b70be4004817909823eac17c831102b505e603f829502b71ad43548387000a1be45448a7f1522368c215400982f200240ad42f1864a0252174c327012908c6118861b0e1e3efa118c23118ad056e14a815a84631c3c62d415b800a1be435886a90dee2a2454a8aa10c36272c6d18e930c2e3eec549400985f2002405b8095000a08c4261800503de056c14a8a9a83df001414a8a9482b7128c0048179021207bc422875d0fb21e444008087052a056a0fac6130ce9056e2b084c10986128c00286f90df62a2454b8a9307da07d44e385830b7213cc0ad8ecd025d07d62be82f083df158426084a30fce07bc5de8bfa83df128c0f7400985f2042400281f515022d2459880b50152002404a41f585f205e408486f703ea2f4433e8e930bea0ba45e08c3516ee310411584a501521322174ce9305f200141748da3062302d404a42e98df63a4c2df82f9000a1be44e38c03012a142c05a8a990b4a2a5a0fac1790212128c26184c100120ba418881f516ee02a46d04311986602a45b641f583321bec2df86f90d521acc2b081ef138e300c422857d0a221f640af887b03ea2da45b883ed05e3133421242e997fe02a45b041ef8fce1e6c3bb856103dd06660028a8501522a5a0bcc005052a2a2a084c10905d20b9c5d5410998362f3a004c4c10986128c0438009021206640bc4231852a2a020ccc4c318120dac0028373052a368a0bcc4a3010e1d7c419879305f205e47548b3882ab055414e41798946021c3af88330f261d744228777098600140aa829504e22a220aac007045606045da85611781042617c86f70672278c33a4097800a020614a8a9080131d8441088030eba21143bb84a3179e2f5459d8bd317ae2f6c5ae85610b52160c27984f50ab50016004800501020c42041c8210ed102061c2800480ff130c5e8404d8c36316a004c7ed000b001408486f90dee0bc40048b4117c6201c70581910fbe005400b80bb018e01345fe8dc109222fec04984a3097a12ec15a8e9718b630140e78230809b0014004880716821be40848191018e2bcc09b82f10fbe3c9413f804d17563d4c5e7831b0c36316c03f8e35039e301426187d080ff128c256864f17f501360028009100e2d0437c81090322031c57981371c62064c17887df1e4a3aac3a388450ea601340e08b611c8a019c561404d85e200245f18005100e2d0437c81090322031c57981370fbe3aac3a288430ed61d6c17080bb010e043c25184af09e6166c602400985e2001408486f90dee01346e080091ea60c6c040809700fe020c55184bb0b36393c48d84f307ca0fcc7058507167a2d145a98c13084a2d243eb8da50331025e37b86f91b8211dc0028109012e37d45a28191002e124425d870f0f31025e37b86f90212055404b81910fbe005c05d80c70922128c25d830102f208c6043875b0ebe210c41987eb0eda066458f8df7188106662288e8082f32cb45838c47004204dc7874097800a))) (q (q (ReplayFast.packedGroup 6 0x2437f86b50d521bec1f1804d022a2ed45f38b6d079a120c61a81e3070e025c58e4115809a002408a81e30d6a1aa41c386fb0dfe0f8c0bf4115801200ec0aa8300809b002401d804d17ce2db41e68c3b0df61bfc1f186fd0dee26743238691133d013637d86ff00120f8c01d804d022a05540bc815b16f505fe2af837282b73e3400286f90df60f340cc8a89006202b40ad8bc90d621aa437d86fd097e1a445dc861702fd066605383cd03921be437d8199096207d401880ad02b61bdc04982b1056e38020fac1c9014e12c4043875f10661f6c1e680050df207d42cd84f31f9629fc7498e99152507d600286f701260ac415b8e6683330f340e480050df21bec5508031015a056c0c0c6f701262ebc15882b71bf505e62bb8f8d03921bfc37c81b70102024c2cb859b0b3a13cc0bc8b5b16fa2534557809d010e3f2c3af8b0b10663a4c3ed8e9916d105e60e483cd014e060455b819702f106060e48179032e2b542588fcb010e2a9c3af8ec710660fb42fc87db085905e637c86f703f90556004803b16f61bec37f83e30df21bdc1e681550abe280c3238e711409055662b85611399045637d8f8d0392001437c8a8d174e2d7c4a88bf70e1e2fc408a8031015a056c5af86f7012612fc15a8beb17ca088c0548fc6822b072437c8abf0136021c3af88330fb60204049859b09e63f2c58a8e931d35020637f86fd0dee38f4158404d8df61bfc00483e300763e340e486b10d521bf41838063010204540aa80ad012a12fc3488617033205e419a875d108a1ddc3cd804d000e157c0c0404d809a0a8a0cccbe116ba2f5c1e6817f8d0228320aac00900761bec37f83e300c606dc0aa86fd05ae157c0cc41798f1e308a0aacf8d0df22d7455d83cd032e09e42b888c4822b001437b8aa115162a1430d8fdc80c71be437b82f51ca100ee00486ff0dfa1bdc01d82ff05620ad411982db00c602bc08a86fd00121bdc01d82ff0df63c3208ac09509821ac435486fb0dfa1bdc34a81f480c700ec17f86f705620adc0048f8d0392018c5f38b6d079a029c39a8e0080c7002437b803b05fe018c04889c10cf1018e37e86ff0dee0bfc15882b504660b6c11182b71f1a0724002873500c6130c04a80ad02f22a32031c6fb0dfe0f8c37c81550b7e04545dc8b5b00c62f0208ac1c91f1a04543af88330f261bec37e86f71cda09ca0bcc005150a198c1e68e0082ab1be437d8b5f17e215842df842117d500ee37b803b0122023c33c80091381025e1b8894a8077002400286ff0df21bf401d8a9517aa025c03f8155098608c42cb415597ce3e340e48c3502aa21143ae8c33015612a40434155800a2a5405987770f36055415b8ebb1cb2064c0bf8af6812f001454a8be70dfe1be437d83e316da0f3418d80ad006205e437c8995000a2a5437d8c350afe15ec4c98997012e16f218dcbd517ce1bfc37e842884f3072437c86f7179a2aec5ae8197013a0f340fec1fd118e23143c284791db907be3b0808681031bec37f800907c63e340e486f701022f7c5fa81ef0ac22ddc1e680a7133a11e4043875d108a1ddc3cd815505720a4c5cc41ef8df61bfc1f186f9132a0f345bd41998df2265447a83cd05762aba040c0050df22a345428da3098d00ee00486ff0df21bf401d8081033207bc261859700fe08c6118831a83df07bc5e04199810200245d3803b0dfe1be437d83e300fe2d6c0568031079a26542b0817917810206004803b0df202040cc84c30b2e01fc13c831a866b129476f431b806202cc35886a90df61bf437b8ebb041a126402f84650d2a184c33942798dfe1bf4118c29305a506667c681c900fe2f7c11581ef188212940cc41ef80fe00c405986a90df61bf4359856102da017c24c822108ca14442dc8c02833302cc5f880ab010e1d7442287770f360a7415b8ebb1cb2064c57f817f817e05ea040c00900763e3437f86f90df60f8c03f80ad006202040bcc4c302b7165c2cd85c1012f14fc29d805e810302b40e48081045604543ae88450eee1e6c14e82b71d76025c0c9817f02f6030c7724115822a2fac5b88c41014e3dda08ac4a5010e02ac0548b5e812f02b437f86a90dfa1acc75d81b51d6e1264062815108d2119472640818df616fc37c8bcd16ba2f6c5eb8063879a15842d48a0080773e340e4800515122a5c5458a8d0156129411580870eba1d8442288210eee1e6c3e0829d056e0aec15c8a79150e00ec0318e59015e29ec03e80bf032605ea031c1c9000a1be437d8a8501020f3426185970b360ef42e083710a0e29fa004c6f70012023c0de806316822d1c59c82ed012e395c5a98f611ed60ac42588b3515560adc014801d01361c3c3d5409796720bb45a381bd0122023c37b867d169217d425280971ed60ad455582230229025e5a38b49094a023c04886f70cfa17d45e88b39000a2a040de80890d6a1ac43598c2d013e02a45558b310062056c0ea817880c7018c04b4179840206b402f829101ae10bc120801a82b7024437b808f04f219e208ac09f0991018e0f7815b02f2018c35a86a9070e0a5408a41798012078c18d80639872002404886f7011e19e43d686b50d5205e41c38009011e024437b867d0bea19e403181bd021208c40ec807f066a06645888bb916b6030c25280a9010e1d74422877702f6064c13cc32f1d0906660ec80050332) (ReplayFast.packedGroup 6 0x17441b647859dd607ea3c1c4bf08791dfe1ab87b10f8e0f3a3bcc08b01120f123bbc62b1c651dd600a82688ee703ac3b8c08308f51dbe1f88444846b08d4134476d9dd2013a3b5c4c107e210fa3acc0a308b61d623b4c6c30d7e0e8216ac3050cf50b4616a870b05a11d9616f8ed7053d1d8e319870c8ec33ea4027475f8c4e0f423aec3f707ea1af23adc1cb0c5510a60258e1f08511d6634084ab09a51d4e3db87ae8ea30b8404e8029057e39ea3a4c3650e6f00fc07f4735813a0b840148225057e09c43c88e411da21e94032831503260f2c6d947339d4e109a271c4e109c51cc61708dbe8e5f12a47a8472b85c62e3a393c2ed1f9503a605f80e88e4b070479642e785ce3b0a391c45b1b751bee41d87728deb20ec3f046a190761eea34ec83b1019198e42387a288f320cc23c464f90661ff2316c8330f1518ae4218df88857210c215462990861f92313c7cd0f9518963e687b48be7209c40e45f1904e205a2f7c827101d133642584cc8bdb212c40945798f861fc22b7c7c30fa915b6402878c898f2084263456b9042200a2b4c8210ffd157e4108784885b2114216455b908a1e22272c8310d391336415869c898f1fcc272400d8e6e0032241c733001911ee397800c88f31cac006442d8e4e0032215c723001905fe050817e8853030c723442183ae3bfa1f2c6c10bdd0da6361836887b31bdc31343bd8df215aa1b6c6f70c550cd637c856c86371be42b743018df215a217ac6c10bd90a8e36085f284ff1b042f842798dee18a2118c6f70c59088e37b862484431b6c6f141ff87f236da0fcc037044100160028a9883eb001454841998c7a1c320c0c14703f505e60ea817882ff3d7c025417982b204a20a7c1d5029e1cc20bbc5dd0035055e38d8694822b07540ab812882130ea432082d2810f39dc3cd40818c821262031c5970b32139c2b7401d90861dd2004c1150012382c002801d152a2ff45f38b1d051a0a4c7c68bb5172a0dc411282710f2e20143ac806303a639147188ac7032601ae04e82bf00520192031c009022a00740028a95051a2ed45fe8e0b163a0dc435a86a9070e2f9c37f86fb07c62db41e6894a803b05dc13f8e0b0dfe1a8437c86b50d521bf40c0828d05260e1c00e81d31c8a02cc0b68e3103220b6c0c981a3001e3ccc1b4805f02122ca40318ed500d60f2c10987a70df207340408e01094612bc23c859717820dc44744081813a2b42035c6a10d521bec10f83a10a8a1bd2031c109174e2bbc55f8b89179a3dcc01582bd044a09c43cb88050eb201aa00ecc090df61bfc1f18e0b0d6a1aa41c3818102ee09fc7c6837308f211ec0cc81cd03f2023c044801d16be2d6c5ab837117f23e443cb88050ec61ccc043809d1f3202f40bc401d839a3e34705801d1e4205fc05383cd010e38043ad82b710863ccc75d877f032607d200ec063010200741e68ed51c01007655f8b89179a0af400e41f99f1a066437c81910176031c0fc8b5b16ae2b7c1b88225005609c40fec00d1e461e5a0fcc6f90322031c7188193039a3e34705817f014e0f340438e010eb60adc4218f330efe07d60fc81351e060ae4575417f974e2bbc5c48f73044a389c0bf41999c162c2c58a8b0d0386029c1e68e01056e0ae47998b12830305dc13f8e0b000a1bfc37d8a91151a29fc0cc82e3039a0f8c3318a8503020f3479982b71c0211e44e6419983a638c40d181931c8a382c0028a8d14fe3bbc53c8a7b05c60734013819900ca1d4c422875d066a2a5a0ccc005056e0aec7998a8a8303382c0028a8d0cc629fc54281cd079a060453d80bd026a06640ef8a9b095e021c3ad875f108620cc3bf876d03fe0434087836b0af20dca0ccc0051c1629fc37c8e31032607e43c18785106620843b68761021e021c27984a3095e166c54d4181800a2a2c54686ff0df21bf479080c714f20b5c6c682bb11fe077c2ac8a9a82ff02f409a810c82f300ac006415b8dee3d5208ac29500750076014801c812f075404a407f87e21062031c0a701362afa004c009051a00ea026c4350a2d00ee0028a9e80132d446048009000a07247c6803b009a04540ec8063152a2f9c61d8c33095602ac34080870eb6210c3d287eb00fe05b40598219043e3ad42ce817880ff3be45f34063801200ec026811503b2025c62d8bf509623e340e4800500c62a247628bb9016605b43408219043e3ad42ce805f088e135c3f887c30eca0cd2031c1c900123e3401d804d022a1bec37e8691012e076462d84b100c62fd40ad86ff0d421ad435886a900fe02cc0b682930432087c307891f0b6a1bd40bf81ad06d20e841c38e931c9105fe0e486ff0df21bf437b808105b6024c159891d0b36088c18684f309923f2c0bf8ece80ff12c400286b50d52397454b80870d021d7c41987db00fe02bc0c0838714fe0dc44ae4181800a2a5c25881d91d260564549821f07da17e421385b5089e2a620adc6b10d52183c48f8a0c80c7002401d80630df61bf43488c5b0d621aa4307891f02b505e602f844709ad025e37d86fd0d223e340e486b10d52025c5fa860f123e05e20bfce93165105e637b8fc31415056e2af8a6a82ab12fc30b409787961be40ec800515422fdc62380b3052612940558ba1012e380456a82b705723aec5f082130302165a08ac03b14d2316a04bcba1013a0afc700404d8076)) (q (ReplayFast.packedGroup 6 0x5ea17dc2fb1b2d2f7e14a868e97b7130c5ecc2ff01292f5e25f85050ff92f562bb8b5697a7003c00b841897a30f7c10e4bcf900a1bb25e6c6b90c252f262e8863107c918560e0813b0c292f163438a8b0ddd19de25e82ff0c4619da5e0c4c303ca165a5c2c88b0ae62152391c0b70b75114e2288b84845f08bc6458723191d08be229822e8097007c025417b81aa05ea089ce2502252ef611282ed04e12ee60ef8100976b176c00d47438d8e1d0a53fc71d0d2108e611c8dc68097026453f804a976312ec2b38596975f033478046758c66177424582228ce719cc049867492fb17144c2864d12f92eae2ad8790974f00f403e45238a4614a45204b118d92171458886ea96972d2c37544d18bf213425d2c6a50d3e146a5d0c3bd09211d0e3a1871083f7009c0fd4b998ace062a5cac59d0a952e3e0e080a71dd92ade14e87a1156d1e160e080a100421e125c6cf2f0ddd2e2618783d2970b358c22b8d6c970306c43864b7d838205fa5bdc1c101421e125bbc19d0136019a5b8c63907c92db6372838683f706740fd4b69889232125b2c3710e491e1609d878500952d8631b8afa89ab1ce426a4b5f8c9a17ea5aec64d076e2a9a5adc6151a59114e228845296af212443f4b538d9a3a0c6eb4b518f0a3c22117cd6d08b635ba116c22f045a13325a6c6e91697133441a4b498b9e0f925a3c6b70d56145a30ac2ed1fa9114e2298d7a8c2318543558610968b1b1c3884b43891a088a5a0c64100f612823b6c2250ed92cf63d883568fe317142f2400b8016000c3f84b3b8c6e0bd23bfc3430efd23fe47f898496733de418c4b359ae617e46c14b31876e377c596c3cf150f189c42949cb875a272a3f7c13b028232d23e9c5cf0c251db617084c889a30bbc13940ad89a21db43f74031806202b402f477d894a11f420487d30fd11dee260843e8eaf19bc2eb860c8acb0234045867c82f715940c8400185761d5c0bd8001000e2a1a3abc77d0ef61e843ab829d00060192543c2df150d2c9605781a500f92c8e20086bc8d270fcc020801a8d1f1a3c3818692963f12143f34b1d901a1bba58dc3ad036e06ec0638190963301c424e4b1588ee1872589c93f11a2038c4474b11906e202c2f24b0d8dca1af2585c71f1b792c262e385e4960f139c180881b0a352bfe246849e95f7173c17a4af78dca144257ac703090e1272579c6470d3b171c34e861c95df19142e5861c95d70eb4320807b05ad1036206841500352b9e1db83d095c7171c2f388ff91fe204256fc25b05a12b66319849c95ab0ce434a4ad184c60f92566c5430a292b2e1a180e306b12b1e15e82b919512afe65082bb1a3d20be2e385e68db31b644174abb957e2aec65c819b193d1fd63fa884e957f2afc67c43a38d860e8a562c4e706352b0e3618de6957f32dc0ce8c9c957706540cb8c92847b08f411f86bc956f0b7c4284ab3844a10aa557c951092112be257862a95570bb40e88eae954f1b3c3894aa3816e2a860eb80948927124c3864a9f816e076404a4a9b8982110a54cc2f3058a2a5e11982ac806b00d402f4849909220d254acd930dd52a4e274850d07fa1af2548c8050c3d2a363428a8b8e7a20f2544c80d1b11283636e8a0c8ecb1a0430d8764950f0aec0328f4705392a163048284941b14f45064069805201a2540c01f00cd29fe7ae806494f718f417a4a79805a03aa536c2fd012929ae31983d8877f0bdc1df4a6981a60642531c42d0e8d283638c8dd2941702cc0b7805e940b02340458678810f0b7c18a808705390a7e16f822705720a7a034c2bf00d239e418c4a038d020c72500c1db019a04c24f1c505139b12fc221481b8972206a4e5c07b0375271e17b83c89383130c28c49858b8a179a4bec5fd0bda20224a8c4e707790406063818881fb040400780fc929b191c389481b87f210fa34ec5e50d3a206a48fc07b05b5247638b870c923718dc34a49199ba61aac1f248ff8c4a0d5a474c1e90b79231e24687d6918b20dc43f487b8dca146a43bc71d06721a32425c71f0b71211e05b85b903b236c2422c71b0e19210e38d85c090770d0c1db837687470e8c3864833891a0c6a418c20d0b7520ae2e88222904f123418048218baa006a40fc70b0e0a1a2a40ec05d08e9205e17e83c483331b040cc48138e3a1c32407c8070b7d203679783d0900f08441028094900b20e440d48038b8e1882400c0af01291ffe38584988ffb0fc47cd47f3923212420e4c1c9038e1fca0e4c1c919ae073c67e41c9839a07240e88cd88fe7072c0e48ce68fe3109c5c8804e8fdb175c11147e78b1e1f9627383008fc3076c06681888fbf190424f47dd8a8e16ea3edc0d303111f5e27385850601068e06381d3034606223c1c3f10a1e1e0a3c4c6310f111f560c4818d01aa0c023b2c2b9044e1d923e8c2ed0392385a3e6c07b036d1f2e011804e82ef177c0bb45ff8bfe181435e47c385ee0cfa3e0c1d704311efe1fe83fb0d7915b62b6848287c30dc405e8f8b05410f761f083dd0e191eee233805e8f6b12fc22247ad8e9e1eae2bc84d68f4b07543d247a783c604a23d2c3df02b208623d1c6390d121c323cfc63306d91e6e6ee83ce8f33174417a47979c2a0a823cac1c902f51e2e0f2878a8f270f9c21247818cce02520fdc1fb00ce3b443c0478f8eba10623c6c4c305a91e2e1828dae8f13) (q (ReplayFast.packedGroup 6 0x14a444147f38fe61272773c3b70f793b964378531126d3b8e482853110c1286650c853111253b8629888889dbf241c29488609dbb289c29488929db328642928a269daf1b843074ed59456225c2938a1a9da7145c3d385108c430a6423b86209d9f022c04483c69d9b125c0dc4ecb87e2110230ec5c70c3911c621a853b08e13a8629d8ea09d930edc1e74a8d8c8e2a346f04ec7885a0c347144ec58a8e210a75fc53b0b81379e1878de697d719145f54cd7876e3afa36fc6df19ad3b0e02e854708e93afe323830f1659260e36886d313051fce25d87f29d7b0edc3af8c169d771b6c75cc7190a8a374a75bc7190a8a170275ac08d0b353ac610683249d5b12540dc4eab8dc21af45dac5d91769397e2ed8e5e8fef1fdc27e48498d8e2122754c6390e393a9e29089069d4b0954130801a8df70d0c36986fa9d4310d42354e9f8c72128274ec6630f8d3a6e05580869d3309841b44e879d0e1bba55bc2df156d2d36055868105ca37fa258c6cd169911f6258847c9d2f0cec3474e958dd23a1e6c9882e9c6338c404a41ef83de15ac2c14de380ee06ea3bac24b1d0d00fe01f87748a831b742a08de294af15ec2be8a569d2715c44844dd997c2376465448998af615f444c49fb8af627ea748c5c70c3d2b8e1a1824b15c520a641486869d1f02cc0dd4e8d867e0a5a745c15302b206d2744c571145d2c8e25e8b2309213a1e1a188fe9d0b25cc447810714453a0634a829108dd39f628a8517097e165a73dc1b5036e39e601c80fe97ef1b2c5fb4e77811a166273ac52d143539ce068812c9ce3191c7134e6f88ee101424c426781ee099c1b44e6d807a06e2206c40d05e939ae3238c169cd30c3c342430b861a0c2c0f74e678c8e0c3c7134e63907a17c42fe4e538dc2394a730c43508e5397e13e86129cbb089c23c879d0539396e21a8c4e9caf18dc5a44e558c6e0a8a729c4350c25327631b8c9c9ca300dc14b4e4d84ca0a8a548ca910dd5392e36686c912e935c620882f494e315c45094a5d94ba27ba537c947127a14ac49b4a5d8a56279250eca1d14e22974537841f0caa35c2724c4850931391e49e8e458ae224ea5fbc5cb0c8a36a228fce4517ee147a51ac571146939165108a410a4a285228fca2b0a3e286a721c6130c1a0a0433c4e3d851e0f8a71dc6470e85258e36686cb12c538d60da81b9015e087a719c647168938c610783e29c5f1b8c14185cf0c1d27ee2be89fa9c5b18dc48e4b2d965a1c4a713ca8d10fd389632686829c47184c3078e21898210f257dc63d15f538662bf87109c2f28f42b88a329c23092c59ec6c716791dfe187824b0efd2cf643f8d95106e1a6459e4e0f8cc620da706c1290a35219e4768acb10cd382e01c80b100f938162bf857b14b938066c986e89bfb175412b83e49bf709f42ed82409bf312f43474a89814e1db22cfc3b7151216b42cf83d1150e377a544c3b71b122a2441a85a31b16377a6fbc57311a9304e31b8c1295ab18dc650471d8e3a2b5253fc63b14fd233646685710ae6233a466ca2d0aea233239dc73b0dd537d63218de986121a426f3c24b076e1dfa673ca95161130be1848ce693db30bc4f64ddd946e15c45204dc79926383c6dfc6550d9e1c425a6c343169936ee34f86a30c1936de3b38c469b53107c2928da89b670a3c34a4da99b521bb26d6c5ed106936a641e8da78be217ea6d2c5c50d9236526d1c3430dae13326d0c33b0d29365e2e5865517d5360e2ba8a4090430a8c1f28417104135ce2ba893c8ecf1d9c34a4d2d9eda1a5257bc4e715ed197604782188cb7197432d8d1f817a2e3a622cc451b1133f619d809499f3190c3454ce783d20f4a174c33b05d1336637084350a21335e2a28de299731b243754cb786121a3a65ac24b19530d0c1ab4b2387fe2c8a650c7170d15327e30882870d1d32761218b489927172c32a861c98af18b41274c538506184a627c6e10c19311e25e867c8ebf1d7c429496f876e25ba622c3431bd12f9e1d28be6988307b4544c3b7151130ee00a8017056a024c2484c3983ba0f1261ac017002603fa619c015032130be2b889ee86b70d0c1ad4c2d88222d02614c6bf0e321c32613c4e90035308e7b186ec983f1c6c2dc4c1b865e0b6a60bc6d3076e1c4a60ac2010129100620084909697172c3648b4a981312f417f8c08982710041f982f4981f08fc11983e498130ad400c8490979f1b245e78aee980b2ff441cc839109d2bee2088afa980703340c54bff897a19e25fec6cf0c9a1c425fdca510c9a292a5fcc6470caa29324dfc57b137d2fde290852b14212e365c683d297eb13ac35e487b89d6049443d491d8d7e24725f8c71b0b7d2fbe047821e909321243764beb883e17ea5f3c32b05b52f963238df297c7104c2504839907221fa5e8c64d154d29fe1998a7e96eb097c1514b7384be0f925afc05d02e92b1e29088888b4b0cb416d41fb83f616942d88b748b530bfc33c41fb96e616a462440ad814a02b2000c2e30001026e04d81fa8efb1b3c5af43e987d21df255fcac7157d280e0558a02830302840c043e1839a0f82398c0a30e612a8e05b8bd08e5b00a439642f785ee2a8a5d8c6390d291cbe054872e8e57029c39540e9828203a25ccc1df17612dde0ef8b98804f009c5bb4a8586062a125f0c3b71bbd1e9605b87a4905718c4415417b83be) (ReplayFast.packedGroup 6 0x3682344c81b0d12145a289c0630a261f966348e748a2718dc6fe8513082e1c74031840f0036031c06681830fca154c40f8983995e0e8240fc63707ca207c4af437f86fe1af24afc28f0d1d207e3218565006a087c63288990e8622023f2c0d5019a060c2a98e7d0d131b941d045138c6e37f420b8063081e006c06380cd03060f942a98df91056121c5cc881b0a2634f479d82ad012a0f6419d86430d2a1c144f481ab9eba26b2031c4170c6e37f403182f50d6e1ae42e981ab00c6351431b84990c6e15f672682a280c7105c31b8dfd081e1f9435b86b900c606ae00d80f11dee061c06b831b0236045c242859880c71f942f5840f0c6e20840d58062850b37046da851a835703c435586b90d6e147428f811b1cfa060c06b40638c6e1f942f5840f104203c435c86b70e3a018c06b811902363a2c40f86430b26152c1e08f011d59018e31b87e50bd6103c41085cf0d561ae435886b71a8a1c7420b8dfd0d820334142849d03560694386838f078203c4031854b0b2611040ba868917be190c2a5895f0afa345c4fc495f8e86378441a8d8b14ba257a031c98306121a3c79980630a35260e4de86c70dda2104313895f1e6e0f3a4afcf3d1e250a1606680f1081e351438e86371bfa1b0424a8c131b8236d44fd8b2306120c9c28d81bb0a9607a41c7828513ce0f4c3e28d8b171a260c50e895f14b1279e2a589e71e370a541174ead8afa27e44af8d589b6710ec627c66b189d19b6193866d0d1d1f9631b83e50fca33ce3828db293f7124425e881e8fcb105c31b8dfd081e006c07887e509de061c756831a8fcb105c31b8dfd081e006c1f28d450e3a1f942a5851f1c9a0e3c078819313f606d40ac81330782164c147828905261a3c67986431c4208bc784cf090af93a3e35686af01ad27ee07880cd052627ec24e4e4d851e304a3f2c4170c6e37f4207801b07ca1c74726838f0036090c1478293093a1a3c32187e5023613ac07881a5040205c406b86af1cf91f9608d80f102ea14743f28ddc9c9b046c078840f1a8a1c7424a8c13092237046da8f0d03760c9c25e8f3b078a3ce220bc637082e39326a2c6371bfa174417a83e5082e20ac24a84871a7a32cc786809504160cec7a54d3d864e19a4347471d8c6e1c72682c4951eae058c1174caf8dc60a0c711468986760c9c3444001995e34f46a28d051ab2027400049e9845e017c0188e8e8fcb1f944f4427b84f60902344c6891e35181e30386bc9ec70e9c10981ba9ec307941e245d594de26342ea8dd90ea615dc0818f3a8fcf0c0418d87e703be02527afc6e30c253d7644d87429e97016405c45d59e9625ea12cc5d504b20f925f7c08b17dd3d6e0e981909eaf06ec0db80c70e6d381602080fe94cf0d3c0c8457d9c0a15f45334f558aca1a42289c81b1732144a7a9c58512a13d4633283d897eb1b845fa4df98ba218dc5a4866510560f6469ac2fb1e99346e38281ba994b03d40224c3398660ab255fcabf1a6a329415f8d1a988b1c143464c13982637e42484b0d8df22c32470c3b711c12c3677d8b0c93d324a4622894a93cf27a44f34f4f8c6e20840c3881f036d3d363088ed703fd3ce60b8870e9def061c77b4b0d89ce2c32796c2f305f20f62782c2f30559381e1d887bc9a63076c0954cf39ab233cc6988f6f1a09336e0ed80cd025132ee0db81bb1c0e031c7828041001232ce1f9801a98d33cb44d94c6598d232ec632813b196531be05e810e98d331bc634814119b531be09a813718dd0f0e1e185169c0f006400a86f90322381c0488e4f9c9e002252cc7151e72381452c4f4b92e214ac4b348a18e2a377c4504eb581123ad27a4c3050cf93d1e25f843e8e4b34646478d4719ea1c946994f43830606d40ea80d69e831b4c41d4f3d932e15ec4ca4f3b8a3a144c28f459783ca165c04983c49e6f0edc79ac9530ae22552415c5d10c6e20ac1b682331e45323624484988e63323469e8d450e6234c268bcd171ab20f346a24f338ef61a3a3a9cca90ea620ea798c18507793c264d38742966b1b8c77d86bc9343257c4d049fb834a05d23f2c6c70dda1d0c41a85771b161f9478449e993f627a459a8d309e2b0fc478e4f139e263c52780cf0113213cb629589a29e4b1b945fa4c0f8c6e17441b68c0f1e470db433482ac9e430f9435c85d30baa0da478fc0f30035018e03184c303be061c2cb4f1d86920d2c00d4efb869a3bea6bfc58d17e11c3e6c08d5b0e1e35fa77dc34f0035018e2618063011e19f24dfcefb1c6915f62be8a58913726fc44d4e75912e39d45204f1b80363c7478d84c49e3b006c04a8201030606d278dc5931e33061c18d4f158e86267432a899a9e2721fc5ab8835076e362c4ad8f0f9b7e2562775ceeb13f13c360c180f1040206ca785c6e509d60d3c35e4f0994ba1c425e0c57710712db65e085970b26078c5b64a5d982e25542bd8952945b01ec24e49a7934e15fc4d2498d94ba27e2450c6cf1319226e510857f1459226644c88a10afe226a3e8c2250fa1257e1db895e9e07061418d4f019de6253a064c0c901961af277fc1b71dfb0234048821e982b07642cc420b8416305277dc1d903693be60ef81b696e7174431a8b729637201c04a806f16353bde27783bc968b1634093851a907320e45a24ef3876e37ca778c5770b713bbe25f84729ddb14a444a4eeb93d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3417f8303060a2f745e18c0707c205645934f0d8266111c02e8a9d004201443a68e650a3a372c6f5867f0e021c1c5bc8f0d012a0c9c5f9868d0e560c146034f0d96f2147406c8175023a078c62885a714413c2638087070d161d9c34f86a51b62025426085109e030a546fc4eff806e01fa756c6c100fd3a2e02b841308e939f634f86a503b2075428a4e758e021702726ca3b0a5e2242724c6bf0d86384e4a3889701c62362703c6a30d3e1a9421a860d0c26145c288830303c6130c04a805b08e537e634f86a5023a14540ec81749bd71c043838da09bcb10c42394dcb8e021c1c34584c108e52cbe5978175071e28026bfc7010e0e211a6b8c1ab0d15211e0ab88471085351638082150b811b8e37183869523172c3228a909a630c242f745638a0a07fa1ffc3ff0ac61242696c0c900352ee618d8bb906010f9612f863f07c906ae26181aa9a2f18dc3454d05898612ec3f64cf38df21c323fbc6d10fee1c52634c6470c3d311e2618c1a8afb175c2be4c458f223b441e242a38c7a0a8a61cc6650fd92cbe38481b4880712242014aad8dc2397c52c801a955302640274a8785fe0ad20ceca8715cd066e0cd8b2f033a2aa20cdc19b032a2ab260dc3050cf1304e061810e981f0e9c0db4c0d847a0ab20c5c5550315302611e8dca884f0fb4256842697bf11dc1804b9983be06225bbc1e3025d021e11382b9010d1d7600c801706a21d72086c1c1181a04325b0c3ad0c6a30a25a8c0b303aa087a5a3ce3503aa06d2066c0cd1a612ce601980fe964704bc0968089001e017a1fcc4b907f211124c1c63113052c36263847a95ff1c2c34a4ad182a62a2e062812c94e307840974a6381462ce40274a5d808609a2198c05d066129662ec84390c251c4636486550e210dd61ba8379039a043a50ec6f91239280e430852f12151c3e76f89128be7151c41845ef8b8e17bc2f9870f0bcd27ee3238e0707c60c2471349e9808632ca3a9c6d30ea51fd636987f51bbd279e0e98188884b12b41f68424847f0ac4156823f044506062d381c5030126b60668b76934f188c2d449838ba20f624bec0a3009d09be13785fc896b1b9c1d0437f896a08941bf495f889a359a44dc68515161baa43dc13507a120ae2e886311ae1207e09b813518e1203601180ac8e670294054814c8e63129c056472d89662aaa38eca63009d1c3e748824305320b4a344c23d056907f611281fd17791756367897c8b2f0b94501457d8c5e3d422b2c07b0fbd099e1d582668a271c7c70944eb8c4630221e2c09d0e590f0e3198afe84b318fc12c438381422d421bfc5f90e661342198c4350a8611ca191c33106460252143c3a90e190a1640686ea8367038c6f541ab85f22a7a091cd2d0d1504862e78ad0822f00f402081b280c7023c0488678800318dc00083ab04c60f9435c82671e41000631b8001075a01ec12f8c1a8003000403186370e361d9c3458b6105ea12642e88c4680c718dc000871b0d2a0cec09087670d161c7420b8dfd081e006c08b855100c6162c260887b0741045e31b871b0d2a0cec09087670d160834078853f17e236c426181831e1a045c24a8e8f181e19f45a485cf050e388a090c71b0b7217041028db080c7201c6bf80948003018c38e84170c6e37f40008b6105460bd435c86ab0ba600d4090812300363bdc724859903c60e846f281c88247154c5a381ab0035048631b8001093218dc17a85d10af900d640d84988003018c2a9871d082e18dc6fe840f0036000435b85d10b9e17ac1d080351dee061c7a3831b092a12140908599011e076433e8f4e824304945a3403587421aac35b801b0aa600d428f84410242048c2a9849d006208bc5388a148247125420089fb1dfd048635586b9019a031c0908123070e1de461c805f064e0a5a091c28d093a08bc0d28c65110d048624a840113f63bf40dd40358742049428b8f470a29000603180010c6e37f420b871d081e006c2778187063612142468ef70d8200d44c1866d030e3bdc37c86e10b22032440f40358c6e0f9436083a1161a1664047867d12bd000603187e50c6e37f400084170e3a018c207801b0aa61b0401a89830dc206ac27582850a2a165c00486bd1df60e8201ac6371bfa144c20b871d00c6103c00d86c1006a034406280cf0742048471a86ff07061af201ac40f0246110431b80010a260f9420b871d00c60e8477d80350d5a13c40e4828f06fe023c1828c451c690dfe1e2809103ae19f462281b483930a241c340358c6e0f942a986c103921de401a800506fd072631b83e50aa618dc6fe82b30b260a3c149828906d619fc0e485d50aca023c10f889b07851756147836b0b26154c33f82890526072433e8efd045e269c1e1cd170e6107262c985530e1d048e31b8dfd082e1c74031840f0036154c09181ab824a0e82091c4eb0d820e8477d86e507863c92000c5130c6e0f941218dfd082e1c74031840f00361b0437b8df91056121c40d8d3d055a0f6432180010a3e39d436385d51df63c92000c6371bfa105c38e840f00361b0400080d1019e1af41c183a0800318dc6fe871d0aa6103c20b801b0246206c24a83e507423bec00084f119e606e2000c55301ae00040448035045e06aa000c593092a154c0c98095078a0cec0e4869500021c146828f08824713ac34480c50246207e71a80950e0a) (ReplayFast.packedGroup 6 0x36e00380510d821a8c34f87090d7e1c1c36181390286051406d8a2b1446384476f80e1144a2c9c5bc8a9d0422084c0ea8295051a0a4c1d082d31ebe183c2198bd881c3001c35f8a2b0d82288c7088edf1972210431380e106120cac1e98eea81c31b0451186bf1456369412180071c223b7c02887090e0e247a06dc51d1c0e04e46bf844700a21b04384870101b6039c363887f106a1edc0708a4312ea38441a18377107624341d889f306563d12070c87f106a362c28e86c10e020384523897317fa2d742bb89f1042616f2070c0e501ba171407040e781ca037436086bf149229542998a4f12f61fe4073842b048e09b42ea40e78b8a1b3c32681110bca20242f68da307de17ea06dc51d1afe1afc70380e501ba050c22386c101b6292452a8533149e19343fd864f0d9e1714073842d022217941c68809102227e46c585ed0c4e37241e88bfd0bf61cb42fe41118b8a1b3c1f383eb0efa2054405882d06aa2612073c6bf0d8229241a281fa81b714747038d7f0d821c0443f88351b16036c5218a471de22ff206dc51d1afe381c0288e1101b626da070c87f106e202c41a86c70bca36541aa8247099a0fac3e740db90fe20f42f886c70d461c1c2e2809b1222036c20d84310bf6190c5fc8a5107b20a9c4038e7481b721fc41a8d8b0d461a7c38386a50a222d142bb858b0b0a20e46df864314a20f641538b1a813720d46c5883d0be21a7c352877d17fa106c2bb851080a3001c28e86c10d3e1b0c3528b130136014407381431c9214c429780db01c623244678e071afe234c46b85c51972193441e88390be215dc3be841b0a21036e724836b0d861b0458988b3126e24f407080db1c0e25041c6887f0d92171449a8837107a210440585f10c4e0f446bf89450c9a26143be8b110bfa0f9c0fe40e7800e1b0c437800701362154028851d0222381c44382831c92037c073836b0d861b045898b3d048e17d4360869f14b22f0c13a8791085a101c60c8419007a06845674111800e215472480df01ce1b0c3608b1311221b242e286eb106e202c4c28b1106aa091c41685730221014636188bb1256001c724809b0d861b04589851d0d7e038c07380df10e60e840ac8051110e2a7422d8c4280a3147400386c30d822c4c04d8e4901c6039c06f8159088e0d0c3668a9d00a21d1471586eb1db620d4121824b0f6e21841ba832b04d60a5a0acc3430d9a1c243838295051a0a4c5e18b9b044a092c43082db0062111c70388910b8a1bac5888837105a138c088c3eb1619026e36188891196038c49c40279832010c75640078736009c003805501363ab4360841907e604cc14a816d051a05746158c3717e62de45e18b27095a0b8468f409b8136306422a8c428137009c003851d0d821afc3618a11143624dc4f28a17167a3844121890500b21a7c38487070d4a0a540b6815d17e60b4c5bc85170a2a0f3425f8c0703ca29b2013c0070266009c54e809b022201443a58569188616ac29a411188b2116c60840eb85c209ca04dc1330136310c22d811101d6125428783e081d71c1c075849c8223147434f86a502b2145c50840eb8a3a036434f87090e021afc35281750b8206ec28f8511135a066c464409b8a3a009c09980d90e021c1c7568011007a010c24e81ff103603ac0ba85c10f06044450a845b16de2b2461f81c5013503ae1c781330a3a1a7c35281590a2a310c22d80510e8e1d3c7688579173606ac1458a8501d62fca0d5c6a30d3e0a5c0d5860e81d70f143ac8ad2804f008454e4007800e03ac01341fb848e23fa088c51d03f604445b7450f804201443a28e390a1e109461085b1094a02b2287cc1d186216c439843e196ce2a0c01080510e8a38e4212849516d5087625480ac8303384448541118b4e16c461f40eb80ba036428e838f02ea1a945bc80eb032606545a781db1402300c239850f0602125423a40eb8266111c02e8a9d004201443a5855f0a3a03640ba80eb0222143c239411181b2147459788ca804f0174003844702662a7401080510e8e3b445bc8027159d03b670888aa81d731440c08b78800f147434f86a51e1a001c0ac8516800f29f40108a7d1e1a10d41c783e103d2111c09986c10d8601443a3874b1c36156c2b485371c961bac41b88411016189c0758941128a24d4076893f130a2e24003824e81d7017406c851d1e1a3c4c2878435071e111c0998a7d00a21d2c2b485371c963c0437588410c4e20d43db88370f621d1c70d87451c5607a45208df9164e02f408880eb039a31ba075c3430d821c243838377017a03ac0c98ddb043a2a8c1ab89f1015e090c12582db11f929f602e8a9c94831afc3608971148228ec51c89ef0a6a0a1458887f90ad20ed40168e2b0e9631bc0288a7c9e273c3428e869f0d4a056428a4f0d8d7e1b0436189eb1456288c49c8b3d00561afc51581e900ba111c0998a9d00a20e3c0ac874512da2c9c7158285076a31ba780c59d00ba111c0998a9d004201443a585690a690f8628e87010e0e211c1f04deb8e02081c6e5c58d0b790f861f08dca850b1b341424dcb8d7e147c6f5851d01b2372c1cd8b79131a1a7c38087070d4a3c24780811d17e61a3428a83cd0f16301a6e5ce7d1e110f866f581330a3a111c02e8dcb153a008402887451c563c341f08095037a07546378b2687c304cc3808707064e)) (q (ReplayFast.packedGroup 6 0xf82095c12b072604c260ec4c30cf12dd62088b7494ef1b6c2e78b490512388a53ac419007a1272539ca7314ea195453b4a738c8e193453947e78b9619542fe47d58faa0cd2247c7e7091e0254608c5911e61176e2eb85db0569300e2e8800117fb104459d4bb9891a2ee427780fb008200e41e1436d86da088c508c2ff0cf50e8e38f83a2910f221c2928ee0910f221c2948a1097d335c434a4b67808210623e7cb670f9e32625ecc0b7043d1efe1f787be979b145c0628ed28bcf1934713409b8496202c3d8809b0bcd2e6618281e51c7e0c147b04b7d82762df25cac50716ed14de38b853696df1c7c38c83a096d710441514b69808230d420c4b6780c21f3c66f82bf19c52d6e3df843c96a3004400a80fa8cbb022c32e4b43802a00642188418965f03dc0798bb4963701043c74b0d91a62244071894095e700f43c74ad3836e00e40da4ac98196309a563c6c31e3a393c35e404d8a860132551c36d092a0b62550c63316852a1600c82ad05660bfc33a47818c722112334c6690f012a0e1d48f1d06d129f60f68b1c82931bbc0a4873f107d29962ec84390c19290632082868fbb08543ee4a3991ae038c4a245238a4628e42978a2091fb23f46558ca30572329a51cc523145528b652b8a64911b225c563888c942f1bdc6238c5a83670d0c0d942878d860a1a501c6450d05260e321898293f334cc1b88cf493c7029c6ff49e19bc20edc4208df30c4e190c65b83ce939b18cc37086ad1066209c0c28d050b3126b60978e8e92cb12343cf49579b0623624aac641145924d631f825f1691247e25481d10c5524761828aa090270e9c409487190e20edc43a48ff874e0f8a3ddc0330f751536020846307e215442a684190c7a30a247ec8fd1a6e0af469048fd857e0aec68e48f18ce619ec25e836c91c314844f547ad8f5a2082455c63505b5043e455810e919f25f400182708c170dc413846038c06182c35e46078c661fb2300c6010c0d1e4e224879291830dc45de48ab9c3e014a444c5d70c46183a41dc609088b130422242779c3a09da411c1e302552086052804e87ff12ec1ff48158a5e28e2408c63b065e09d2404c9a10a122c443fdc999076e255a284c99b076e2562280c5090a021af23fcc8e111e11f3e3e782bd0572326a3e7cc97057633823c1ca0312251d6609386e50a291d462198c4e8e63316461585f9178511fe4b2847e8e4f13cc5ca4687807a3ab2333c3ad07a514361db89548853268c38b862f0d2a0a5439386670e2e18bc34586650a1a1cc4214845118d5199e38b862f0d2a1a2c332850d1e36199c3b381e30a0e1a1c04a47278c5e1c5c34586950cca1434398842908a21c9c640833b0f151c9e38b862f0d16199428687310852114434a872706e20a2c63b47278c5e1c5c34586670ece1a54332850d0e622a7c214845118e2070405484a706760a2c6d88c7703be31b41768727083e2782214c62f0e2e1a2c33387670d2a2a7c6458d1501421d446d8878b03c6077c6aa8cf11a0604ec3ac828f1a4e008c21447598d2a0dc41458d2e8ea31c5c3178da08d0f3ad434385988e6b11445b4450d93c627342868dd28e6318bc38b868b0cce1d9c34a8cfd1ada1cc464380a50c5e1c5c34a81bd03c607940ec8cef1a9a344c09d828b16b51cc631787170e5b0a5434a46878c5e1c5c34a8589067636c2327c011003210622f6c20d1d89048631e81208bab098c72b45a78156021a0cec19d17c1162e31c868a8abf0af415d8cc08a6f0cbc34645358c823672299c6af0d721832256c4ad0a66317415c8c608a670aec15e8c748a5b18f45a4450f851a184a271c6af179912b662f8c73057e31e2218c63d10410fbe00c801706a10f8631d891c87a722ec2ba89b2878b005c276837586362e64180435593de15d446043479c022c22028c3ad00a10d164d8857311750c8e250849d080a11dc57942758752096c16940df868e037c1ac41fd8e0214fc2e04159953a056462141fb8d7e2952013c45108ae009a0d5c6a30d3e10d4629419b8e021c1c34a4027804e30aa0acc451185505162188516822302940518be881c33f7c30740db8d9a3a0c654409b8d320d5a028c3231c61001e003851d0d821afc361805110de24e44a3893f0a5e14c449e89371afe381c4a2809b1281014608880db00a2001c28e86c10e121afc38381451112223c44b852b110e381c4488e111b4a0384430414581b6044409c8143028a14bc5f986bf0d82292406d859d00a2064c0038b2716f22a74146829316a22f0c5cd83cb04961d44489807b159d044606d8051000e147436086bf0e0e0c240888159028614b42978a1b1456292452a8e07149e17140cd8913065627e41e987c71016179403d8dee8337092c4c2880b104616ac3434159800e036c088851d0d821afc444888f112e225429588871c0e22441848e111972218441e884106561cf431388830d0e16c41e941118d821afc1978111111e225c708886082230cbc36086bf028a14bc524891304962a741488b9a81b726cc00380db10f21afc4de81450272014406c85310d8e21fc41a87b702b23d8c088883b13c905663608a171c2201ec48241118e1206ec54e829505260a3459380e797e62e6c567873517850386121891e81b7001c28e86c10d7e35fc06d8889111e225c44a8e071122026e2e2809b10fd) (ReplayFast.packedGroup 6 0x126279fc71f1e7d3d7e38f821706493bb67768a2892e325c429788729ebb25c4290896c9eb70f0410d81e69e8f10d45564d0b9a160a5a08dc11b16bd3c8e3648f46911f207402e85431e45205640a888e902718dc36088129ea330442738ef71c193d3e1d583971da60da407b8ac917993b4e35d834b1da50cde1a483369e970ea431d881104b60cbc6c282db052e0e5c0184f478d961b344bf4f4584be360a789cf1314753cf603183c8929b0edc4a64f3b8aee20c279cc2430a593cde3d787b71b853cce4b88575116d3cc63218f009e5f07144f145d38a62223a207c5d3081d299e53383869d27023419f4a7b9d26242a207c40f14f53c9606480fa86f70dec14b4efb88223b0a08ccefb003604640788cde9b331c7c6cc4f2388de0fe424c4265947e14bc44a425784ca095c00d4bdf992615dc5ef479988221dbc3cc8dc108d521161d588449e430f742df4f1f8b1216fa222c4450d1505162a1814491c323844f74eb58c6e128258acf010c722c5465b4a239d6a288a78dca250a5222426dbc71b1e0218e46db8cb6946315c45184b158c862c52789c57511a528be517857311a130462738c10847f08fc13c4e77811239da71acdff1c693c3631c8cb695e71264579849c91d323a41e84f018e36162a728c71b17612db60218e508b2316342c88b6c9dc321bc2948938911b0cbc4464edb947e15d446b475f818e063a389c75f0e253b5677b8e7a95ef161457b4ec58816126275ac529111d3abe38285be8fbb3ad43ee4cdf830e337a5dacbb51a3d3ab64a68a069beb305c6fa8ec89d5713a47554ea7818e03ea2d3c5a70d0536761218d9c998316146604e9d8f6232d2747c3ad0f993a1e2bb8bf091ff1c7c10988fe9ceb191c30e4d318c8e34c2736c30f1d91398e337867101292b6620c83f315b11fb60118b7a8eaf19bc3ab84b90fd9393e5eb8610832f0c3c0cb4adb86422b6a725c1d5025d392604680910431381e70381b89c7f25446b54c2f9952375c12180d9139630bc6c14e319d0e24c26b5c3ad1ad502d605a805e968f336c5a34b5b87de2d6a167c031059e0a5a19bcb5106d10bc619b82f09b47090c6d14e2380f20b621f4c3e90d05285650a85751191284e4648573142536d664d807d002636d270fc47718a535ae320807b05b134c639e8d310d09359603d81b88a6f18ec29b4d019ad635942b08d009c3b3cb4058833e9b3729d46e240b9861202e24c1c299130506262468633104e0cd46cd84ef0311386e31a870c9c0f3d6c0dd4e03835a03f26ffc0f71e3d2fae2e58bea9ba31c7c6e8437f87ce0dfa0a4c52902910e8e31983a29bf33a741604def8c8a39a26f6ce410e8a25f2583c585160d0dbe1a186d3076e305c426884f1d7a1ec4350836f06ed37ae1318bc89b431b246d04ddb8e36246a6d1c32f1b053686322889a9b3b0c246c1c3ad00f6190416d4d7382d6272a6b8c0a10146308a6a8c5c51cc5351655086b7104d257e0208e6c88a7114c645895f1ad91cd65398d6088a7114c39a8c869a6f104453d4d2f9ac2354430d8d389a5b3a9c4854d278e0e1c043454d0b9e520b4a67dc7010b710a6e14d8008995735a46b784491af5065e6858cab032e33ea446c63b02ad148e291888c8a6710bc2994d218e06170268fc6f90d7a347627784ed0035345632084a099fb12ac34084d699df17040ec85b899c7174451bca3706d9285e50b800899c31bac41b881911360ae430f40878d92191465c8a911b4a226c41e80870e7a02ac3414a918d922a4263ec16b01f904fe63e86811915043e09f810e99bf13bc06b4113839a0dc4089848899bb00cc6964cc189ce145265ec87312da14a44bd455f8abe3252646c40b191932ee01080a11ef90b7e16f8eae996f1c6c653c695093a02c464d4ca38ebe2f42650c6af0d72183a64dc49d0bbf2e9c24c42a9875a22fa13dc2a90bbe09ea64cc2a90481215e2b8885698eb0cbc48d4c718b1a1d6257fc70515fd31861e88f2f10fd28de33887ec92a7254c2b988b492a3094c12e801a81a7034c1d683448fc315cc51b46678cce1f84638886e8fc3038c495466798e222c2069c3ad18ea1c143338c610a7e0ea429d8f530fc216141d283a10dca2c1c14180d3070e1de40ee82190b7d034e33383ad1ea61c14069895098c31c146308666992f0edc4904c7980f2011263bc575117d0b9e69582e71a7131d61d68a0d07a531ce6b988b2881b32f440f8cdc869f1ae41a7840c98e322ec071887898c316142dc4c5f8b0a307a62ec28d070d279e1128c45091125467a9858513ce16fa283c5070fc2254211ec6b90d5e1ad435d823d1e522a1c3074c5b895602b23f3c0d3031d182e36787e6809b1b84026448985da182a1e2c48907892dd63208b748f27129c3c94a658dc229923ddc1690f75314e31c849896c31bdc5b04c4f8a7e37aa554c01f1551311e2a38d4494b31b8452c49a7897a269a61fc63919411e663188798987318bc61c4c3183b6380a60dc6f70d521ac4339861309821be46e08c1b0011309e1d58f20914337b44504c218c5e3c8a5b6c4c316d92d362558b4c98271b2c6d44069813a01a25f1c6ff19752d163728b44910f221c76a406d80da2f8a3e9c1ff0939071e0e38c128acf159c6da476f8c7a104424c4149820e05221f0c6db16920a243e9439388ea1dbc2394131875a))) (q (q (ReplayFast.packedGroup 6 0x1e0218bc6e70a9e0e8418b82630c6e165420a861b19ea196461386568c37098c5b886b906a6111c0978a0115a207540748369052a2bfa18bc9630dd220dc40589f3062e101458489f0862f1b9c2a789eb0dce0e846b489630dd220f42f8826f062e172c235841b07f217ec6bc861b1a7e1d4467a8659820e220a18bc3530cfe0adc12d832f102234a46a38d85005e0c5c69987a904da315a32bc8c30aea27f20a5c1070292052c0f581f31cfd108e2e58657084617ea137c5cb0cb209ba44ec4050a3521f63268e6890cf067c5c44751825a04bc00a808f055d1b56620887c8cdb07b453e8371029919ae37c8762886302ac67e423d8d4e08f2013c447004d0e8e207843085b31bdc1d1415b8dfe1bf416d815b05b1123e273848e83671b340d9462180222d0a2e9c2e1119d172678d8a4e8b4b382460442ed85da244a2b2c6d517d51536417852b880a090c28dcd6b0c421592203c4070b921792238c0ad09690cde43388ae85db2414295890a856b220c29889e4854b21e429489ae815b0e5c05640738c8201cc2d240cb85b60b6419082b4815b0e54056838904b60ea43618337113a032c52c866d0dc210d41b48e5f0c2637fc358847107a5032e056833704b60ea444e866d06d20bb41c48a8b126a0adc1a985f501960a92176c25b065e174c6c18b50854b1b1c1e086eb106a362c28d82ed080a19aa065c0ad04b60ea419b889d0cda0da4373854f111a032c320854d054a2aba2a6c2b516a22d044aa846317fe1842065c0ad07121b1c28e86e9107a1cf4373854f111a190412d83a91ad6042416c8a1f06120a5403c8685007603ec3218a41002e032c06386110b6615342198ba1093119b65e6889e8ba7204433682b48a371b1c3738eed197a3b744a68eea88572a1c3084337815a24d412d889d0c8210ac52c87510752146c1c486e713460adc1a985f507820cdc17688b51432174c423c87f1a6220f2176cd331ab634a46b4822505da00bc1278bab04e50cde1d4825b0a36227449a8a590ea2190444f836912b60cdc2a98aaf05b201e44234aaf950e0ad4308808b06421eec685495b84b6360c2b28b2f06422ffc7a6484784b60ea41b486410d8635ac19b80fb1592031c4238f531ec2184244fc64107521b0c11e8e231e391d4632083a90d86106403c804105b208f41b4442b871224d437389a304b60ea415b8353110e15446948d33044a1d446b4842b005e0da41278a8b0f0e33d472084890782356a3a8c6e7110e154412d8389126a268c20286c70ea219ac007801715a22a0a215c02f0d860d4c1a5823d06c204b469f8cd319ea089c05e824f0f0e10ac2038e84913b096c794828b0211211e502805f007617fc2294751825a1b1c33585310a4a2274673889e8cd70f0467a8d331ab60dc43fd834712b5146e31d832f1a1600c416d40ad82420e2405644e98c72211a056c39701590e162ba8384815b0e5405687510e3613a43638f011762146c32183090e8615dc5f881e91846264228dc6e70a3a3bac65e85b9076e2f52274c71b0dc218e47808bb10cda19ac174858d17e2203c0ea81d3196e3d4c5578dc109d2146a3a8c0ad0dce0f4c3a885230a9e327e1e08c7a951b104c022c07700891d4637383c1151a1d442a98c7b9ab62f964c883b7129d2d1e3618b1b1d321e3a3a8c3c10dc210d45a386bb0d721d442878ac78816104c5634b478dc210d472f8b471bfe2cbc205850e968f1b841d58369168e098464f82890c262ab435b8cdf1e863c4428d4a8d8dc21b0c373851d0fca25c440a84350d9a3b4c72f8f4f048609846ca85c30b8e347c70b43cd9a320f346ad4a1f9dda27dc4bc89cf11ad02b605689ba939f0edc4e744ed805e13b24e7ca7d112922d629888948b1f04dc67a40ad87120e5c05689a3139e0e542c788b51371273e298887891eb232c2b98a1e915322a42b988f485870b0c70786e8933b10e476948ed9d12273a056c389015903a66838cd31a3203a464742b38a3a170429140ad872a0e5c37380ad056632f44ce87f917ca23b24cec95b0dce32f44a587ff861e2a32159c2b30ff23b7c5f288f885671b1c1598edd0dd221043138e6d13390ace36387ff0dd220d46c58ef30566383245acef313211ffe3738cd71dd502b6056858f92ee100e4728e6712c102b605684030782163c48789f5076e0c3c66e828f1a85163e47986cd1d4210142c78ce713e1163e3668cd68807169c1d586e1086a397c6088f510b1e390c20186b9165e38d41b481871d49169e4d88571136502b61ca80ac85671b34374883d0e7a20dc40c8e950b8e191c54685a718d102b61e983970b3a111c36386eb1082189c4da80ad10e625844728b8903da22d2056c6c70dd6210431388351b160f047568f6b13ea1014375883d0e7a20dc40c880b078220bc2e38243005e39d423b849b0ffe3c1c19b82b31a7612940568c7b1902186c67087f89ed70edc60b8ec90d023552756cce7137134ee3418d770c3634ea287c50f08dd38363fd8eac99bb14ec21a86e11cbe3d3a238c53b086a1b842384bcd885e138a2e6c28100c6307470644ed8f6e041c36c8379044a0bb41398791085a173426e84cc88071764217840b09da100a238cbcd0d6e13a45648cdd08e13bce3238ef29ed3195477949c783ca271a7b3c1071e813d8e1318b6a88e301042384f619b82) (ReplayFast.packedGroup 6 0x2d244db41098d9a1bac41e873d1bde23ca041c00d000a020c18b8c73081e1b9c2a580db0486395c2208d6f142a3c4c20f81090aea2882084c8cb11a6107c4644083801a00143738317000100364c880050106003436686eb1082189c41a8d8b029a0424043429d9272149449b80870bda05367358944810f24e4290893c801b04cc00689b48107264400283b5125604cc04184b30d9a0532041c6cd0dd620dc3d88dd701b600ac40c85c7068e021c57182470962037c2b9819f0106137458e847907661e743f4829d1d2211f440144b39de627620a6c14d0dd50ed61e989b503260014099892b010f1b3474a8347005e1bac41b88190b8e1ec46eb82470962021c26e84df0ee5042e1da810b06ed124640c851a890722c42b9892c88f70ba43484471800a11ae20a8637081e32dc7808e51097a0ba424882070b122fc220ac71b18e910260468392862f2bec2088637111d03a60ef8db0815b08342a38b5f140206d43828324800b02b44bb80ad1126001429780ad0a3a27d451e83b716ae15dc14281e90b7502b6056840910e502b620480050a3a1b9c29880ad197a25844b8896712a616142738cd901d225d2056c0050a6210243738961197a25c44b380ad01d22bec4ba40e990fe20d46c58837103219546498dbf0f7a11dc2ac87d712dd02b6204800512e221fc41a8d8b106e206440586c70a3a25cc2e38ce7105e090c074889d062e1c6c2dc8577015a3c3a074c87f106e202c4b9882f04861b1c67384050b8e206428d80e8881321e436689910dd620d46c58409182e195405689b68813001436686eb106a1edc41b87b10829003636686eb106e1ec46eb80db00560d0c2e38ce7048e11ac41680df0ae60fac23d800d098e15bc292840888d700ac37588370b8e339c123882d01820fac3b88a7888071bac41b8819080510564958dd702723d02201c5c719ce14ac6ca4379985a00021b9c3b50eed0d065a08cb312a90c5e2018978800b00144a7414d9082189c41a8d8b0211001600289b881df1c6c6fa4005829a12d4056800513223bcc4e780ee800b001425a8263015a05345b885c304ce0c5c6c4883710322c547b48f12862f001425a80ad04ce098c5b886b10b86053436683550dd2201420a426796ea3d2a0eaca39112905364c88ef3029a264425a80ad1ed227720a6c0050c6e12d41318b710d72033a0a5cef31265042638d86391be9001600280ad13223da44db40ef9ed2236a002c005136a1b34374883710321ec440584f3161220bc4958087996a020e01785c71bae091c25883eb0182120c23d87a1098e157430e880305d60a72002c9b90dce021c0418551000a12d40568f230dd220f439e814d01de099c0ea8f230dd220f439e81090296262c3ff88ea8297172c0a54267862e3b2c6b7896712da107c4ba40ef896a02b400280831e9603ba0eac96911c637bc4b540ef92ce25b44ba8bf712f103a649289731c222392002c0871b1220f439e86e70106154425a80ad000a03a413380ee800b12d400281d50682098c5b885c31b1220dc40c8b1507a50d060ea86cd010626d43738551068e10141e9871b1d3e314c4218cef068a1214189c65d1001075604186e70002053625a80ad0106268c4da89b7135e171c0a5c6551825001625a86e7010615441d4825b0c760cbc16d8031000a360c36183a90f020f4a0a4c5cb1bde19144828da9120d04264c0897f1bde239a041c94f0106021c6c4883d0e7a12d4056810901d328a45128def152236840748906821312d47b180ad0106270c6c4883710321b343738347080a18e424c847707f2187423586431e02153a041c0871b1220f439e84b5015a020c4f080ef912222546f78a911b422184074c29906120422041c087096a02b422380e91ec6362441e873d0292020c0774149875223cc4dd8def136d03be4db86cd020e362441a87b309fa13fc259883f0e7e20f42f8826f06262d2c52383411d2a0d1c121802f06d203640a5408386a6362441a86cd0d36137c0418a431d2a13b41a340838d9a041c6c488350f6e1a6c1bc84dd09be20fc39f831304da020c523866d1d2a008c6b8871c81070c4c0418a4681d3041c25a8353010e111c0778cf5025e28045388ad103aa0f3407482951a8d03be3738087096a02b42a7888d0e3619fc0838d89107e1cfc41a87b30d9a111c07784ff09fa12cc2bb8149029a1b54469414d9b1220dc40c85cb162905262ce81070b7e07a41028149029a04bc0108cf10e661eb2077cd89106a1edc41b88190d2e1a6c26d86d906e61052041c6cd020e362441a87b70d360de4136883d0be2108c36c83b309ba137c41f873f1d2a0d1c017814b08f6020c0774313820e362441f873f107a1cf42f886cd0b9609bc2118def152219146d08a030bfa0c4c1368ab7053a07ac3ce8149029a3ba40108820882b18e40688b14862f18dc2ca408792c227ac44180870dce1544133c107025b33d40978ad1164607546698c8f02823462067c267184d021e4a58471096a033c7b1899b133e021c4cc410984b60422067c4b51ec6033a068c6c31089033e18b888d096a1c6c4b186e9106e20644cd85cb019e27fc1a38405176218e46298b151e020c9c1458ac307f212f478b40cf896a266c43a81070b96258c374883710322c5436183ab082a04b40978ad1019e03447a144159652)) (q (ReplayFast.packedGroup 6 0xf044d189a103ea2cbc3d0412d832a0e5c1cc83950d86180438e825504c20a241af84b509be221c09686d48e3b0eac1b480450add18061b083991346175c37b83970d861e8211ec23d06d114060f3860309db2b6c14b44ad9a5e294a09bc7cf026e12b223ec5d70dee0bec30083d8832b0e640ca89bc86bb2aec45f42b588fa04dc640419790b6229c442819710d506563d98399072a268c1cb83c117ca0ad4392839507320e5c4d187b307822f9415a80050f1e167436188c709da0d743f3863b1ab6332c67f85b70a02065468745018e3a142c32e44ed8bae1bdc3618d5b0a02197215ac4ed056a31840cf8cca8f671b0c1cc8397072a268c00286f70bae0d8418b87a188b2114c280855089bf137c2a84273844a311413944b39a5e0b9a206c40d0966319a3cec3ab0ade00f4703478f87320e541cb87e50aa6327a2e6ca9b0d1511ee334847a847f07fc6294019903608fc00c85cc8f0b14244d088710ff61fc436385311c011dee6648c7f1aba354c0108c5a8d271a4c24e477399de08642e047719e5a0cfa39ac673000a0f0439a476f9966127232bc3c117ca1922173c65705cd1d8e4438d5a8ea31e3c20c86ab0ab9163e1e0858e8e7f154c3f28d5a8e6b268439a4437903608fc1fe843706d91cee54985010b751cce02d8e628817102c319848b09311ca644387258aa2356a38ecc811a1e33a43c28cca8dab0f044388d5a8a9b10e42a6469797f22fea344ccc718c6115c66246499a9a19246aa45dd8bba1576542855c8cdb022c046867a8b9b17742e6445585f20cfa20ec41d1325112e655844b1ace113c6b1444b88aa112c6b6465d990235542288d4c855b18cc3cf82ad04450a1e2db82868cb73bac1db8cbc8cb318cc25044c5890e13122c9ca8b0ebe164c7ad46579a72350c15d8cac8c97022c03e46498892352231dc6f70ec5186e357899c8bf7024c749456f9e3a2a142b7423f887e1dec40d8093047d17b62be85d71872199469a45cd8c5e3084111458f90e2163a2cac08f01120cfa2c7c593113235622b9cd091a221a04686456f8d72157478e44b99cc61842118c4b90461159604a843308e51576245879e8a9b2b2455686e1096a14ae2e68a648a4320547958e4c8a3f1a1452343f19036126a087c3f108b1030e061810e87e30fc420c44ff99a6163c64744fd8ac23222206c7ef081911f623e8c6a89db215429888d8896b1bdc2eb84b489bf1bdc37085d70a02184a25acbf51d56006a22dc85710b1116625a845b08b21154645445b990a116c6b344c78932206c22944b59ad235ec22b8c8e8967207c63544b19ab627e4392447d99e2115c676447983fe3884118412d825a323a238c8f107b10ab617f82ac88d7010479244419db2294a096c12d19a50fc61f8822e825b04dc0964423802e004c07d4403860a3cf21fcc225188a03aa1dacd811a8e1a046bd437394ae0dca1d9c6d11b2d0de63f088d886e7296c2bf8a2c868f024c394431780822d9c00b80fa85d736b4375429d8e36307c6298cef1d4509be38d84e8848b172c32a8dbf09ea17ea119c80b10322c24737861c842b1b1c3238ce0829b1fcc60f41099b0635ac179868881df360c5758b4112aa08cc4f48ef7187502b6441852f13dd02a679d8e32800b00144a7400d9c2223e2002c9b9000a264436686eb106a362c0564005801a00140548005132203bc00683970dce0de436686eb1082189c279813302122b9c0f481f1136614fc421414b833e2b9a084c6cd0dd6210431388350f6e362c41b87b11166375c1db8ec918c2305c32d8f4081df003400280ef015302a408483d28153001400680a91322167c4d941098c720422077c6390d9a264437588410c4e20d46c580ef000a26441e986cd0dd6210431388370f6230bc2018397127d05262e3854d19cd042629f884318be307c10a8db50fe502a629f80a881b3362c73540ad9cd626ea006c005072e0032041c61d10060bac72e400d8d9a264437588351b1600140068083015a021c14e846b01b224dc292893881b32bec06c8108815b020c0068005015a3bec085c9a30a4a26ba056c0db04861b9c5b5851e815308344214083801a26440028083015202b4235814a81b31b34375883d0be224e44a289410aca2dd449b40ad8152003431e80831322001405680d90212036c1218b490d9a1bac41b87b11bae2104313883d0e7a042c0a488d310ce2432085c6cd0dd620dc3d88dd701b600ac41a87b7068620f42f888d71452293448880df033e042c211826f1696091461184dd1d8d042631e854715f610443b784a107f23c1c23640d99df624d436686eb107a17c44dd89b7134615944d740ad8152003423880828153020c0068991000a1b9c054814b0bda0002054c109000a020c36686eb106e1ec46eb80d9015a036c121800d0c7a16745a486cd13221bac41b87b11082189c6178193107a1cf4002813313760524054890c82131b9c00280830d9a1bac41b87b11bae03640568001001902a636686eb1082189c41e873d171239a41878d870152192c32483730e75020e0848c730212020c00686cd13221bac41e80db048605344dd863d0e7a2dac5a481491e25053636686eb107a1cf42f88edb126a2dd47898a15140615942658a20821324ac006863d01061b344c886eb1082189c41b87b101b630bc12189bb0212) (q (ReplayFast.packedGroup 6 0x18cc53582fb0c22118c23386591c3a0a5c130864b152d03ee2eb860714d603ec17d86af111103ee02085d7072e1574550860714d60bec44486111dae03ec54b8ea5011e06344d640fb807a0e5c1cc839506d21c140b1863301ee3c1c23284a081ef18cc14b85951e5a36ac09785c118ca163a06ac6c3085e17fc06a8ea4805b352c6418d5f1aae00b410e40f38ae6050409f407f98c6331c6668cc5004a316a020c04101e603dc1b1836106ca175c01e839707320e54361863b0e42102c6ff827d04820aac15a83c101f601fc7a38a8b021211a43dd86590b6e16cc25c81a903cd04260ca84650972081408441958cb206b4084c5bb0aee327c3878cbd1dd60a9452a830f166103ee319808900e2373c24e848d1865010636183970dee175c01e804100ae3c943568ea710661b841ca839901f611a41e08be502c6356a07dc6c3072e1bdc2eb803d0082015c79286ad1d4e20cc370828d052a016c1cc839501f604240b18c9f0f761844275808082c70a941bc40fb80fa196203fc5d704fa09041558e8c80830e541e0836306ca175c37b803d07320e5c361807f008211ac07d8ea70dc218cc5dc80c502c601cc55182a717ca0654231854f050e29042d981e7012a398c26241958dc20f0422384730866181404a85930b3a065415289bc832b31fc6a98d231aba12ac4064163872e2ee431986c30dee175c23586e10d5a2d441cc836306c20d941ca82ad08fa121c14b863b0b2a3c143b887210b360f6439186430a3a04a65f28df306f101fe1cb842307320e541e0836106ca00f42378475086610d42a78a8b00fe1bdc31a82870d863714520875f09e216cc280407f872e00f4237843508460d841b286c30dee371432c84f11c16180c14b40659dda295201ec399072a00f439a878f00ca0eac01e8397072a01fc0188293025206ec0dc8369040a0844534805f006e0f0a094c0310dee1b0c1b080f701e6058c4d1805f15b20234767817717ca192421f873b088501fe3c78065073200f41ca83970252268c03f819704b606520cbc9a30dee0eac1b486b9032a18d413983c1075619741178871050e103466d81b4832b0f04202819680ff0e5403f89a28253019401e839506ca03dc07989a302522d9c31083f7091619d43cf866d1b0a0a5c1a0845482530e5403fc3c117ca0402032c399007a0e5439a8399007a0e5c1ca835300fe268c0948031052a0a4c14683c1025a01942028037032a1e1402f8d4d1a4a32b46a18d2b0cda089462284d11ac101961e08be51a4a332c6568d431a56352401682bf013a0894127862d0eaa06840324129872a0e6401e807f134604a4202823d04b60ea431a836907821ae413988090cb909ce40d876b044508f61ca8399007a268c0948397080a268c1e081978f0a19740cacecb0c6610da094c03d0c66131a080cc811a92115c6aa407f807a0e5c1ca807f0062268c18b83f10cad01fe01e839702020a2c6c2807f007204244d1807d0cda18cc263849504f1042631a827482030d9401e8397072a0a5c0808e0b059e268c18b80350cad04061cb807f862e196201ec78f072e0e641ca85f5007a00c414a8293051a04041d58109000a01fc1b483c11342328427184c10cf20b746958d431a4a09cc656407f806200cc02f8a05165e18447a6807f093504261d58031021206ec1b482050422398c650410980621b0c019816306c203cc02f84df0b821c0c6f886210d25040601e828d05260a541cb803107320e54084810102520ea411e8ade82530e541cc8397007a0a54149828d0212001408089a1078200c41588369069632840318a050fb608640948195032d0ac61ca8399072e1e3c01e829505260a340848705056200dc02f80b3140a16fc72785c0856300f41cb870b006212820cacccb19d204d46874101872a0e641cb878f007a0a54149828d021200c4019836300be022c044808d1d9e28140398611000a17d44d08101056206540ff84b2832b00144d08ed71ea61004256410980620424096c3a91155042637b86c3021204b435d86af194219c460680310bea0f0430c8be505cd04b637b80310d860da4385812d006e1d42096c12d0782137c5f28762825b0f0430c85f50dc22f9424f888905cd042637b86c300660d8402f87511346023436185d70dee137c2118f251b72112a01ec6c3032a0eac01e825b0a9a0da435d86b50d5e042401e825b032a0eac2a683690d5e1e3c31a87571b06272c1028ada807b1534096819507560e5c1cc83950d1200144d083c1134607d401e83690c022d1a01ec6c30f1e06541d5812d0a9a1a241ca8399000a26841e081f5072e1aec357834b0c36154401e8f1d1e2a14ac52c403d807a378c70385b709261f5a30dc76306961abc1d5861b0832257c01e8cdb1982381a344c12d0a9a06541d585d70aba10e474c84188c031b841308551021d15361cb8399032a1b0c07b80f306c20d94096862116ce15342a8810f134510e61a583490d720ab4246879c825b06541d5878f072e0e64361812d04b618041b489a30d761ad435781090c6a0eac1b486b508b2114c2a88287087206ec03a8a828c0306541cb8399072a1b0c1b08601000a1b5215ac5d704fa3262096c71d072a04b4002839707320f044d189a10c92116444b87290d12142c15a471d832a0e54096839707320d8400286c30dab) (ReplayFast.packedGroup 6 0x1840768163129e1b345a986eb1082189c0c0814b1321060607686cd0dd6210431388350f6e362c45c81811179058e0768061000a1b1c37588351b1624844948483091a24cc773828702c506065ae825a80c3018446680610d8e1bac41a8d8b01da00140c08f33043b305c02b8be0830303b41aa40618e3603b4002863303020cbc348864300c1060610e824701da0d5479981810b3e22b2123ce1118e50876076800504aa123478640ed848e03b41d2887f107a190469889bb10fe091c07683a50c8220f4199821c848f00b4133893110fe20dc3d889771bae0e6c79340ed805a0f2c0768267042a08ce487821790fe20dc405882f0b8e20f439e881911f623743238e7118d2091c74d8682842b21fc41b880b1c2224c42e3882f042a24ca076c02d042e03b40c0c575030231ca076c21701da31ca10bc639042e190c43b42178c72099c43f88370f6220e4119857712622fc47088217066d0a1e321860684cf099c1e942858cd61a9413ac6a304e9099e37b863304ce2c2c351871f074a364413a82d910fe20dc45d87b10736254c2418acb170909d6550882704e7190c5e0426785b2098e4958e1111e5095612a848284c3175c59a425b81b60d0c7738f411d920edc5f08dc30ca2073c5448284832b1f5c40d819484ab3844454424f9dbe288c7088ee0847b18c411e42418e3e3c8211ac02d046908f60498ce2845f0d341a7421d94fe190c2f7420b87d218720fbc9851282384448641f18dce29bc70882ec83db05cc22941178416045a0dac0751949065e25e8806832b1b94583850715ed06366188a66827f04fc498418387b61c320b1c92f16ba24a209fc9fb128904b62468aa106da130c04887d482531c6c679404b991e012c65841219dde0e4a084ca2b149e107c50d40fb80362b24062851481e7157c65f40d1891a0dd2067c4c306d900b61c4802c80ff28c451d403d946a28fa016c07f007a00b42ea826680ff00b401e826317922dc435c86370baa033c6db807e819f098c067407f872a0e6401e8263179200144d083c1072e3d8c39f403d872a2f9401e8395078200b403f86390e36034439681f480ff0e64079897b01f601fc1cc80f3005a00f445f81ed1e623af207dc0f3072e0e6444040f3805a00f403f8c6103d23a1c5ab407f872a264201ec395073200f41ca802d00fe096c197812d01f603cc03d838481f726cc1cc80fb005a01fc197825b025a01ec63b40fb80fe00b4197825b025a0e541cb807b01f614bc43c40fb81f621246f98de10aee190c4208d450c4e0f440fb81f108b503ee4248df30aee15ec3218d45132903ce286899680ff01fc016862f07320e5c07981090a4634f407d8ddc82130e541cc839701e600b41e0807f13421e3c6ee8d3d088e186433f8555091a04246a98d4f094a120431487eb09a602940558c7f052a3502084c62f091a12742a78071091d03ee2468b19091d03ce1ca8be5072a0f040798d550b5626ca079c02d072a1b1c37688410c4e0f046aa80f3079e0c2434786431be503ce42485a1132d01fe1cc8957072a01fc1cb802d0f1e2f9431786c7119a12345dc8dc51936104c74b833b0ade190c57f8369048614846f9407f805a0e5c1ca857d187219942eb85ed0b160bec243848d1cb63a5c3828ca11a7a2a5c04a859306d100b61ca83c1073203cc00289a100fe048401640f39bd600b206acb1f091a0db203fca730ce63582016c399005a26f2036c48d12a900b61ca89bb005a1934030cbe50f7900b601689b680af15dc3218d44808b3ca421540418c8e08ca016c395073200b401ec005137900b601e8395008201b41d5802d04b60da41e086bb0d5e18d43ab825b0bae360c6b5807b158e0a2c44487de805b01b41cc83970d86011412a835f00820eac13084b500ae153c2ce851d051e0a4c12185d70dee00f422383950aba0ab431d8ea50b6e16cc0dd81b51b1e0184038849503061af473186c514d60a6401687f905862682016c3c100fe00b443c80f31375015e361804504aa0d7c020806d0756098425a8289051e0a4c12183950782175c37b803d088e0e641cb82ad0c76121c390859d08ea11cc24a81bb037207a44038cdb01aa0c1c14c805710e2196c27f40578ef61c3c77580651bf20f42022c03d00da01042eb83ab06d20d2c1a4855d0872006c02b804480db01b431a803d04b601041d483690d5e1d5c35d83950782175c07d8109051a1824563846e821301b412d804107520da41a5803d0c6a1abc3ab8349072a0f042eb84e3085e006c02b83a906d21abc35d8ac718f103ee036825b00820ea41b4834b06921abc2eb803d0c1e14cc145801b00f204b207bc5d714d60bec307406d81ee147407d86710c860e541cc85d700da2a5c094406d807a03dc3198399072e0104084854f027e175c28e80fb0cde19c4321839500da0a5c17d812992ca04a209fcf0708d21282036c6330b2a11546d58e1d00da12742b7848d06d2166c75741098bae1b8421a8e5f0c260a34084841308dd0426361856f096903de07d86710c860e542eb803d0732042407b8a9717ca25943de837882130a34304847281ef00f402080fb0ce2175c2ae8109072a0f041cc83971d163c741b4870501ee016c3b9852318f503de31982971b563874159849d091a03da084c6e1086a184c146847281f700f407d85d7072a))))) (q (q (q (ReplayFast.packedGroup 6 0x2cf4718425b82c6001212ac44508dd093e317868c848f1044000423d8f1208f454b42178496085a119c3c10011066638f8198825b24d42e8863d091a2554096423196b610f210bc02d124d085612180da84070cac7a24155898605520fbc015001e09a20f8c1d50c9a2c320f6c0771681077e31b8dfd082e103c00d41198c6e37f420b840f0231064632181910d2d070e2e7840f195d06462e88aa0831327b41878a7a82ef18bc334868a82bb10141e14145992a157c15f8cc2827f175c73180950462185a08dc34d04a609ea026c6e714de01344a041179cc6183a07acc1109ce03d2087c6f704c1043637b8e1a81eb051404a407980f2104c68a40f1811e024433e404b80aa012c0308163000a0cbc57589550c461a3a06ac48b1d89015e102821100ad02e601683a0813710645b38de280af18cc38281b1093a121c23d4055805a098a025c0610096015c0b1800500aa01c60168b4112aa121c03b820500e101de03d83ad139601dc0db404b809600b402a809b1dc63844772409b80c2015c04d8211040a058c0028055005a012c2f1824f0172175c7318e5a817307a40b186c70dd6210431388351b1602e45f28aa70c9a0f444fb40b993e614241e8409b82c6001402b804b0a3a16ec02a802d0bc6093c2c6809b0bae396c3998e60813715dc0b186c70dd620d46c586e717ca228202ac06100ae012c28e88310aee058c5f28b56809700b40b186e70742018402a8057041a272c0b3804a80e3201c56d82a715d501560b186e7005a0e840b180050bc6035402a85dd00b312343198d9a80ab026c01685e301aa058c030800500ae015407886c70bae18cc10685c10b761c14682813f01ea163402c867514d610646f88a6d18f501663218e63113601c402c80b881eb018402b820d01361704382813f00aa058c00286330b76341406a85dd087a058c00285e31346177420c844a8137015c29f85e301aa268c0b18061000a0154106863301361c142df85dd1a0a166c04781df0236045c20c409b80ae14fc0b180050c66268c08d806101ea015a02ac02d00aa1b1c3748837128a026c48840558bc603544d1805700c201541068d19026616742e085bb1af61c14267813f021e0a3414a815d02ce34cc1da8d4719ea334c26182d5017a356c1e683710219015602b853f0bc603544d186ef106e202c0b180050c66046c20287f11d9617741e085090832015432e40f5841a04fc07a411b893207fc0f640f582c600142f185dd0831035602b8061041a058c00283250be61c1409f80d50c6612342c38589093a01c404a8a370d6e05dc0c3883281ab015c030820d0be601742a38163000a102c016863301aa175c1988d051baa1f742cd877103ca078c07883b5107612c2078c9111c22251206ac05700c2083419286ef106e202c3828163000a17cc02e8547081603542c680f1032206dc0b180050c66015c03085f3041a0c94382813f0a8e102c02e86ef106e202c06a80f102ee033c24a881c81e303c408d40d58c661ed423684050bca170c0678487092a3be42cd40cf819e088a02bc02d02c61b9c1d0805700c20eb40b186e7000a1b1c06a872105090356375806102c63cd472388410c4e20dc3d88c2f13d9015e02b8163000a018443f81f1106e017411987b1091a062406a85d7086a273472f82ac81ab01840b186c7046621fc41b87b1031200142468ac5030e2a540f881f701aa090c07a81768313021c7ae8cb51a59015e0b180050dee0184373872100ae14d40c48c4a80af08cc0b1800517ca015a07ac0f51519012e03d82b70266064c025818982e235ca0b1c02d0019035631980d480ef031c702400d80c2003403b81630c8201ec5f3824310fe20dc405882f1371058e107820306562bac1538095090e255203bc061001a01ec3208162801b01dc1e5800d1d52085410b400d801a24c20bfc1e503ba3b5209fc0f51bc50226437852f127901de09f806100ee022411986b70c66123441981a509390226030820f040604fc75482330c6612345508965055a398c5ed801106da062419a8b2515e901de09f8ea90c6601dc1a3882501121adc35186ab0bae169416a825504f10226123834700c208cc319848d15420a1c731836c80ef01840bf8077011201c41cd81c280ef01840bf825b073604fc03082330d6e12344198f03030e070c03b817684b7096c030813f074e0e6c0308233091a2a844b282ad17b600540ef8e7a84b704fc030826704b608cc143c48d030a0cd2133c6b7104e08ce1198e4684b704fc754863304b6121c24c8223080a398c1338e11162223da133cb111281096e3198095146e09562468e47091a08ce7088a7a8387346c60780c71c0a0f0c0c8417f874e0f2c0c9863b07c638f414a839b16f22e6c6038a9d0386008c0bf8b7d02822c9c5808cdb018a39ea0c0c553189504fe030813f00f619041098163874e0e6c7ab8be6827f018409f851d1ba104fe0b183cb030204fc3778837013608ca09fc0610302058c109871f074e04fa0c0c0610e3e18cc6e68181048e1c7c1d3863b0426095471e8b9a84ab1c7c1d3863b11fe0a5454e821316f20e6c2ce81931ba22e543f68b26848f07941e482fd060a29aa0c0c51300c1058e030821317e218e419c8877173223fa0a5c5851095015e6f9805710910186016806081db35342fc8d2a80c3) (ReplayFast.packedGroup 6 0x5c460f413f8c6e1c6c5f440f18e36345c6ed8e55027e02dc72b805701e2091c10c413f8672376a02bc71b12360cbc09f86370dee1b041ee871b0c7600b402b83ae827f17445fe86c10e3618ec5f88ddb005a0cbc19c842918060eba098c639194d02c60588f54825f085c4c4411f8e36006a01ec6410079046617c87a3027e19e207fc0e3124903e601881b6818f0e3402540398072031c0d480f881eb173c17a87fd07c103be48d82910c6e2cec74083fd04a9038636482eb0bf9028e051829f00461d8206dc3b7165903662a785231895022e04582f901c10326018849a815b15840be408980ba148a039c0c500660544039408786863cdc6eb407f871a04ba03ac26514a901ce01680fe80db071425482df1dd23d92026cb0316021c3201ec07b0645006e03a89bb009a26d401e836b00da01cc00283d3137a103c2d38639143a0eac49589b91322077c6fe84171dee006c2bb84771b8e376464e89b6809b00f41e9804d00e6169c03a89bb0c720dac0368005137a28741d5892b132232d43d787b11b161f1c5f08ae70b4626ca03ac1b5009a01b44c8830f007a0d0c03a863d00fe0d5c1218b49010e26da03fc03d00da01cc4c889b901b21eba03ac03d009a01b44c88de7136901ce2d383d300ea01fc02682b7136a077c039407f8b4e00f4036804d13220874016884d1d3a24aa01ec94f015a26ec01e807f009a0adc01680730722022203fc06d1322013418789b91ce20e444de403d807a01fc1c88ddc80ff01b402682b7031200b47238e271c22190c32688ed1c5e01fa039c073179102b62d38391005a02b4044c089136902b6016863900da013415b83d30002103c6fe84170232300c047824703be2dac5fe822f0036061c77b8eb50d5612140918705137e031472c81c902fe3d247ac868e811326f40268e111255021e36b83b70c9a2cb2036c38d00d901ce246823c80db01b40b189b5129e01cc1ca806d12563ce406d407387a6169c043806d0df2204c1c68072810f02241c68086811301b404486cd0b4e0644026802d125602b437580db107a090c39e8b6b01920ae434289ba81931b34375883d0e7a26ec4dc8a910d0626a426589d0815b169c1e9807503e102261c6894e810f01b4039c163136901b61ce89bc809b01cc036804d010e058c4de4087809a0f4c4798203136901ce1c6804c80db0e74026c06d137a05ec03688f302aa0f4c03d804b005a01cc0268da3167a02b4722404d8ae214bc026838f111501361e98da3167a3694026407382aa012c1e9807b026201cc1218b3d1b4a02b4026c089009a021a056c6ef1b260572039c155009604c41e983ad1ad6360c17980c900e602b4377883710162d044aa8405091a2c244fa40ad931a02b407a88e081930f4c6c1830901de03244dd40f58dca047c07a413187a627b4723803d167a3674098417b80da275403688f302aa0f4c0bd8185036b00b449541859b462cf20bdc5a70df2055432083d3075a26ec39088470a6a367c13a89d282bb17a40ae8260809b139c08f804c82ab0f4c06589b482630324077c5af0b562e32064cbc50b5a20a200dcd1d1e32006a047cafb000101b603688f280eb061c277883280db169c098807500da00b41e983ad0df21afc065864100f6023c6468b4112aa12140aa8adb1b06094c4a880ef0bc2061c2cc81b90dba03220aac3d300f60eb40c28c110f9a06e460a82011dee3812047c3d301960eb45a0895517a60fcc24289510832026c6b58d8300e6257c0e989c880eb1b6c036802d07a601d479481550bb6022c047839f043e07b20aac60f0c2613042d4407580da0e4401683d300ea3bdc0aa83ef1c7d05561e9839100da01d477b86db0d7e05ec0aa825d176905566b583d280eb055403a817b84a637ea03ac6db0d7e05ec2ec81b5030e061400d895100ea0b441908adb183a12fc1458610836b1adc1d687cd06362bac0ec825882f70eb437c86bd1a3e05ec03a825d12be3acc56982d1036a07645ec41558db600b41d686f90d7e1ae40aa8351030e03246b241558d721b6c00882530476397c307815500c6281456d8599052e10d41cf805e80db01b41e941318d7e0f4c38b8227053204c437c85a6853329ec31c8cf2844f0f4c1d688f283e3103c12b83a282132f7c38840d3850a032c31f86c1005a24d463a825f16ea2f246de8287054a034c1c88673005a0f0407e810903e22f946b041098d2e3352069c0cb01fa0a8c0698ecb17920adc2f18551110e35bc6948cd302120a640ea8b0d128600ac1d18227179e094405d83ed0ad90a9612f82a3126a2dd414386c10c7e0a146de8bc9019631d4016839f054a0aac0698ecb13be0aa450d8a2b083e31f40b88ccf033e344a152c0d304be2f245ba893505460a9476582a705570e3c00242a781a611044ef8a1b1456107c52a86450ce635d2152c0d31d96034c6b7838f000a042214cc1d51c262c345488942850f1b0431f870d050b1ac41f2427f923e276a12cc48515b5032e5b9807b075a18fc12f8259019509ee36886471c3109e6360827f0dfa1af2134cb130096384a0b4c9a100961fea06bc6b70d72035a0a2c1691c0904de3648d51197103ce09b814501e500364c7800d130d099e08386d90fea1a842bb87c911d1093e184824e84c702940508d0c83770b8418841b7837606dc0638b3884c3)) (q (ReplayFast.packedGroup 6 0x2c9a033c295153a0a3c145802901861a8c35f87070d4a21e405c80670a76312c6f28c71028e14642768b7918b206146d540678d7e02e414a828b034600a406186a30e0e1a940338091168a146440d8c5906da29ca033c6bf10f22a744d1804901720dac0118bc309e61a7c35387090e021c1c7ac8c07070e2ef409287911da2019c02680071896142c0ac40678d8603f473c819300ce2b3a014c9b700521a8c06181af0e0e3cb42388099134e3164360864d148d026636080c300521b243518707035e0c2434f86a5019e0db411186430982144428e86e9107a1cf428f40298d46030c0d787071e5a1864279869f0d4a00a462c867b1382130425e84a3174a30ac2888c3707da026423f87d8813330ac62184250f26111c0ac8c19006e057c05a4029818606bc46287070d46190c1118f2d08e2026416382c5159e00a45cd409990161c1c3518643044606ec5678985005300a414a828b153a2f0c04c82ef0bf20894615881b088e013c3a287471c823b44138806706d6064c03041bb8d461c1c0638e1c835f030c339869718b1030e14a80c283470a3c5cd40c38516030c19c833b0d4e1a943b481a31e12349c2c887588347349c07f80e881870ce41c7833b1a4e03a42a180c31e1103a64d18159153a310c3b584571831030e08e81bd0e0e1c0427986c10d3e1afc35284470a862b3473e83c101d205a459f8a8f18022c5c13180c2831b0cbc31a838f0376068c14586a70d4618d4796869f0e121b0c1c380c51cf60cb40ed818c83470dac3518f2d0d3e1a9c0d688070346128c0d7847115320a2c1c38073180e2a745cd8bc3159e2d3c04c87d083770e3c19786350d463cb438489cb040a084440381af08e20b1c0dc828b031b1a7c3538387031a123c06641af8d3e1d5a0d4c3b704cd06465ae8190813b027415f83148333203c2df84bd1702127204bcefd012d064660b8be1096e0edc1a186270c4a1d041e783d11952370c05381c50ed9062612b852c830f02ac254885081c319342e2836b10fe038460285e71b4a1ef441e81bb0be21cf477a877d1c4a129c0558aaa830b3cb453941838a0639ca0bfc17f057a0afc5e5417f97060aec5c3417d8e021c241f1876882f739ec07e403f8e920d9401f416182c2336a0b1c69b0fed05761d282850331055e05c8b6f030504be446801a824700b4494410b95f22bb43408b0481ff14ec00d40f183b236ba054ce4b16ee16f203ec87301fe22da01ec51d0dce006c03e80a9110e21fc6e8883d1dd61cf401e8a230002032c57d8eed0e1e1a5c734403d8a3a006c03e80a9007a03c437388871ba200140bd89ae81e33b74054c9b90a3a006c03e803d041a210c07886cb0dd620d46c5883d0be21494054812f135629347af8afb000a05ec52340f1944e28a443f88351b1602a201ec03d0a3a1b9c0788a230f32221a078c0f10036147403e820d108617cc2bb887f021620d46c581231c66291a091cafb02b9042e00d86e7148a110477d8edc807b01f400d86e704b600f42208edd071624c4708890f0c8201ec3f985f2807b171c03e801b0a3a042c03d8123007a1b2c3758ce71b2a20dc2028243092100f601e8a288217055c016810a82af096c00d851d0a521b2c3758ce7106e20d4202880b1b160a740b181571c220e2c49d827b1265058e488827b1211042e49c8e11120d01f600d807d02c623d429486cb0a4a2e14509810b19ce1014761416380fa23d403e801b0a5214945098a2f1df62e12085cdf7146501f603e810a81e3006c28e86e7110e03c479f800481e31b9c1c7888680fb058c0be807d088e006c28e817f030a2344078826f148d0616223800115f6293407888d282ff19542e586cb10fe20e441e84f51b4d01f6223801b148a23540008afb14a201f4525417d82c601840bd8edd071e01820bdc87f107a1cf441b88191016006c36584470aaa1474673882f005e09bc0bd8647041505ee1c78eec82c7111c00d851d144e058c1378a2882c703c4465415d8d2e20e2058c0b1034a3922086c3ad0219055e417802d049621b20aac1571d76151414a8121183d036e4468a0d10c61b447288f010612190c1ce839110be036c42e40f190fe191c738883d0aea1ef441c82e30e7a03c434140b183a602c204fc09f150105361fa8418827f2bec0e1412f8d9e091200cc62f003104a602d8408824718e40a640f5804637b40dd407d90fe20f439e864d0f7a30142f38e250aea01f2078c0ab095209fa077c6eb106e20f4331873d01af0b044c18e6881630694189408f825e23ba03ec4a905c602ac13f40578036000606b884317e2015c31b871b0002283456a8767098603d433e400181ae1c6c03e8001048e023c75f80ef16d501f60788e5700ae18dc38d81230162105420b807c824703c406b871b17e2015c31b8e57093a12ec09140f181ae2fc402b86370d821c6c09486ff027e127474f87f307e60ffc2b384bb0bd6010c78f8e511b62048c07883290ef22cd41d7800513420d9c1ae413f8c6e1c6c09f412981ae2fc402b86370d821c6c09487f3027f0b3434a40f185960a1a06bc71b0c6e1a5414780570c6e1b0438d8e5701e224645b885490b6a1ac434a824101ae392409140d781e22dc4358871b0c6e24647168a0d027e152472581af034e035c0ef41518782269420e865c827f0e44078c13f01e2) (ReplayFast.packedGroup 6 0x380c026401f85c2007c62884a9123e1d6c3158c07169e073c5d78b26803f390438487010e0e07643c684c3180e00340268021009e1d34732801f06d60a845088bdc803f076417086c10d7e1b0c05c82690796083c18a8bdb056e2f740fb822b0f4e1224593400d80521b0434f86a70e121c0435f87070d8603f439b803f035a031416b81c905fe014405c400381861afc361893300522a7408880270136002c36087090e02007c17080a107960e341cd83e3063a00341d887a906863ba477a87cb009e000c010802501d60d6c36b87af0f6e0ddc7ba8b5515ba2d8c07e8077007d007e0148111176e2d6401c80850042009400f802315ca2eb455a813302d612540298bbb17661d3c2d884a50f550216027874d1cca1cac5d48ec10ed20df40458b0e80732d644d180290d461c2438083cb07360f8c011804f0e9a1d3c7328579063a165c3978085178e2efc26b878b0f1a16747298e7680471b043618021003e008c5728ab516fe03f401c8e8f007d030e0148a9d0222009c04d800b0d821afc36180a107960e341cd83d7001a030c15b80cd17520b8c18e87a91dd22aa402780210169033636086c305c20c743d48ee91dea1f2c554804f0006008405b8ae115e207dc1b8817915ad030e01481110e121c04383831f0f523ba477a8aa9009e000c01080b5009a02de36180fd029e06b45528489158102d63618ab51c062b92052c6c30042007c0118ae1012a2ac2050c00b178600a454e8111004e026c17080a506321ea47748ef500a6174c09980a0814b1b04361893303f6384452340a186d61da204ccbdb05a5009e54e8c43004e023e047800b98860a2400582b705f601a60148bf317360ae45ee400b851200a454e800b00d236141bd8381005204445f98b9b180e2c9c01182e3039a2d3462c867701d230dc22384a51cfd01a61448029153a04440058bf317362f74034844702b203a440d8c590eca30da034c00b05122a7401486a30e0e2fcc5cd809918b20c0c478400b953a00a4005809b0bea1c243838c4300d231643048c2b02b2029414480a080d31a8c34f864300d21832005c09b153a002c3048c4318b201a60348289173501a634082e50132111c22b8c190d0e01a4567409980461b0c340893305ca1b04531824b148d002e0148a9d022209f404d85f50d821b0c6218c2b1b76056405284a70c86101452e800b1736008c4be87450e8e38e42ad8427186e125404c8bdd11fa028c34e8250814b056423789a281430b6c5cd8495004625f461b8b911f4d026e0148bf28133188c11c4097805205fc55e8ab105722ae204ac1651c050246003804c811f00a414b408b827621e2031c2e104ee25f2014c295153a018c04780290e0e07fc04587d2811f011c03181591345022e343849880cf268c360870718862a742248c1917a6188401b876e80c7019c0458295012200a438487010e0e1b0c5bc8a9d00c60504593804d019a023a048c2950d8600a438487010e0e068c5bc8a9d0122064c07e819f00990246046859d00462dec1c18b27037e03345a7408f818a05ea045c0b700ce1a8c34f87010d7e1c1c14583df017202540488205011e3cb40458806812302dc34f86a717b22fbc04b81d7070d023e033828b012a1a8c34f8205011e026c3098433100d023e047806705160254102859d052a111c0d18a9d0132008c33f82e90946310c05287ac811f019c1458095052a111c01481a3153a02342ce8091011e16d46218c510952203204ac6bf07be02e405b869f0d4e1e943e0838681231a8c3838f2d0052019c35f83df0172023405b869f0e02201c102808b81161d5c19f8471102e0632046c6bf01b1022e048808d02ed019e014805d00ce022c00d408f807a312a045c091011a024c2a38565024233ea033c39b0d461c1c00d8c470a8e35fc033808b0ee20aaa045c01b0e022b6c103832480cf006c2a38d7f188e0e6c380806715b6081c2e040678d461a7c35f87070b2a0cfc3e184550ee2022c539838f1342302a031c13b052a2a72014c28b00521a8c34f80b500c60bc4031839b0d4600a47298063011e0824033829500c600a4351869f153a184c5e18b790a160f540508b270c2a301a047c6bf0fca0602031c0290d46023c0318327067636cc04a8769189e006a031c0630052165404d8dab011e1da40fe801a81371a8c34f80c280c7023c35f80b900c6023c04d81e503c21a7c352851503ba075c27981330e121c043838b79169e2c9c0e38237052a05ac3a58a9d1976013204dc321078d018e190808f00521b04351869f0d7e1a9414582950ed2296476b86131ca610ec4d18adb00c60474067851502e2079c04d81690201026e36087090d4a2f4c04d80d1031d033e4d1802908761b0454f850508b22d9c0ba408f811e049c04880290d3e1a9c38086bf0d4a0a0c0d5838f0dc60bdc0f285150b7e154a047c0290d461a7c04780c38126022a047c0290d461a7c04780b70506025405ac43b0c25023e00d87010b8216fc01482830d461a7c282861280cf1c0473e8dca8053019c01486c10e121c0435f87070d860f541ef8c0716f20cac1c681a305160a541cd808f17862a7443c837102822c9c02680c519b605ea04cc6bf0ce629cc62c4067803613cc38487010e0e068c1458bc3044a019c099838f0a7e313c62583bf000e301c026811302a6))) (q (q (ReplayFast.packedGroup 6 0x8d2011c0030f0100860018b1a803f000c3ae401d800614d200ac003170100460018f0a801f097c004c01d001e0054008801b0006001431e8d9904261acc35486b10d6a09e45f184950a2637440048a1717ae100c4e386970536185a00ecbc9001d00560078bc9000a005428e801b007a052c1a24015937200b4008801d000a00541a2401d800a24cc46b897903660e6c44a401580061be400d871f001e18f401686e71c7615dc1cd81570b7d004602b800f809626d2006c0a703dd002e41589a2800f057400d4003801a31640058003001a00a438087070d22017400786bf000e005403a4007801e147400580030022001c361805d01fa1c04383801f0b810046001800b00ba003401486bf0e021c1c348800f002213cc0328c59002b2fcc3408c428023003c38487010e0e0242003c00300161194007851d0d3e1c2438087070d4a00442798517000e009a008c0030016017400684651b76003c35f85c9051a1cc2005c00d00061a8c34f800b1346003c615844f1885003e0078c4b00060a4c001846708d2111c0068c59000630ac60c8b9b051a0dfc5e1400f801e000c02386bf1896057c01885510a1630ac1498066801f312c0078011002a111c00d859d0b6a00340148c59164e2fcc6218c2b16f2070417284310156129c39c4015801a00a4383870100061b0438486bf0d86268c62c8b2717e6310c61582e509561a04055844918322f4c0fc814516f2013409a81c1017a13543938b8e8023003c001870708ce2f5c2b18498801f004400a800d00061a8c34f801d001e2e94005c00b051a183a005c00b0e0e00d200ec00308ce30aa00ac011001a00a438087070d221a7c3528c4d17da2c8428a85b9189230f461282e5096e073c34080ab06e60c040ff84471739004620d800d1b762e94001828d0e62271459384fb18a1003e00187010d7e15442a5816f0b7d003600182930022000c00a80290e021c1c34a846908ce003c351869f0d7e143c006891300d219dc24c400d8022000c00a800d0d7e05cc234800f0d862d047094015801a0044007800300521b0438487010d7e1c1c3618c4b000e13cc5cd89471492092c044891300b633ec6778098801b0034625801b001a0054001801108d21c1c01286c300e603f400e801f835a128200ec701004616fa00ac00302e60082006c51d0022000c01487090d7e1c1c361800d003a0b6c01280fd036e016c00a85230e1e081404b8bdb19f5005600880030e121b0c02d828d1672031400a80fd036e30d4019870700520b6c28e869f0d4e1afc07d8e7d0f162f6c1c380970ed223fc3c1401d801a21e400187090e021c1c361804d012a01cc5bc813d164d00360068011800600740b980110e02170400d401d8022003c00187090d7e1b0c07c8e13003d0046007800300521c2435f8707016605b4149805f0062004401b82db1226025c17f82af0c46127a007c01d0c8600e43a18df3001e0744001829300520a346258bf317362f0c0fc846705c6089460c8c43185600bc05584a9030e0f9c7148e15085a230418880bb164e0dac08a400f8c8600e46f983b100060074149816d0166017c018800f051a00fc08a8029159e2fcc5cd8bc313ce2c9a01fc00300521a7c353836b01ce0e1a01cc2730a3a33ec00d401d8c862f0400e401f803e0092013c0730099009638087070e120132011c00300521a7c3538b9918ba05f2010c16715f9007e00186c302ce03f200ec01b0e0216fa006c05d0005002e00186c11dfd000e00180290335000e00d800d0006002c0b881e9071e009c4d186c10e023ac467d8577003a01840ce8972803b009c54e80030266002c0b8859d00520444029874b0ad214e4625400d80060e6c4c8400b804e268c001801b0e020c92001ca9d001a000c5bc814110f1000e006800300522a7408880270136002c36086c3011e007457c80fd03da00fa00ec6c10e121c0438386c30d022de40268bc318b203f439b803f1eae0314164806f164e2f745b2813b00da301c3c58c50801b310c54e80271346026c00580290d461a7c38487010e0e1b0c00e85f51ca6183c3098433011a0a5c5e1801f009a03f41028211123a003200fc6c10d7e1b0c010806306d602e41098268803b026c001868100522a74088802700161afc00f80a5009e1d143a68e411cca00745e38b9f05c2089407a836b01720f2c1eb809d181602dc48f88c10216315459581d900fe2e542798007189900760148111009e1d1c7688745003a1b0c0118b7f004a02d4572806b032603f2012cb7f004a064c0358ab5015e069459b80bf00722e8c05186190ce500e617f867701e22ecc5df81cb0159009636086bf0d862c4c70981371619008e0148111009e1d3473287450d821afc36182e10046009401c8ab115c201445898e131b4a2c32028c0af1c8200740c981a5166602fc0288b8305fe19dc0788b93172e072c25740518d7e0a843ca836b17160f5c05c403985c200a408886bf01ea0dac05c83cb062a0adc15c80390426006a01cc6c10d7e1c1c3618269192a2ba405786770bbd0096170804f0e9a39943a38ed10d7e009407a809d06d60f2c05c402595c2068404f4023809e1d1c76887451c821b0c07e8193013e1b0c07e81ad0d7e2ac411280f506d602e41eb80b6803f1c2438087070d862f0c62c801f0e8a2aa40278acf0042) (ReplayFast.packedGroup 6 0xfac027401587a200541e740278686195432f864d0cc21b3c3218027005100c60ce80151661009e02b83b700c602cc013886480530edc031802900622dcc01388688063018c1db8027114500a603183b7114a009e00986d8804b0094530891716e6297a012c0570166245200ec7750c9a190c51480b3120d00560e089e280271d0435088530f921c541e88f2f079d00461a1884d109e214c3d886a10c4e0d6443d8f40800711bc0204001811a05c4041802d000201cc05d80a5011e16d407e8013000607e4333800999a2319c0148cce8007020c0468171000201cc05280bb011e16d4009805b0bea0144020828d052a0a4c21080ab001100060008b41000500266958cad1a4a0fe46a140079a9235540088c8080070234041801b014a16d40008003002a001c00440158006006c000808d02e2020c05280c88007006c02d804700060004046808f010602940b881ff018e01040228031052a0a4c00a80ab1aaa01246a64015808e23f40568d48800f069424d4003811a020c00d80a50422081404785d70dee016c01680831cc6016430682fb006e11e2000c01b042208140468083014a000403480070006398c07b40078c9e007403d803d02b5000e02d808d00d2000c05780148007020c00d8001014a02340b8802d16d216d4047805b000e02c400181b90fa6127404982810dfe007c30986b71741001e041801b014a00045e9864f011a07e41028d8d000e08e415782f30049001e0d38083003600040528bd3040a3634011808d03f208440b8805b011e0184003828b00ca00cc0684007805a193c52e8b6910f203cc47940038106006c00080a50c9e0abc102805b00ea0234403802d14ba2f4c0b88b6903f2023c2da806903d20d44058809b0dfe06c400180270fa63c043068007017a02e42e184db005a016c03c80ab07a22afc3e488e50df6237a058c70b1d99026e04d81b9015f1254062405182e202c40188051008100062e78d37011a006c047863d081e000202cc0830bae045a00ac0af002a2e9a020c059008101460ff87fd0013014400440d18ffa1842067c08b1de102d60f180b4819b022c2de408d81060234065c08b0035031e0418e5e808301046b3402196d20d84010405380a6048a062c0530465000653b80008187055400040b180a602c205fc0db000102f602981508177014c72440b980a636aa05bc6df000102d60958000816714dc00040ad80a61fe2055c05317c9029e5b08000814b3ae400040a39d6e0002050cebb0001027e2a08000813b30fc000409b9852000204cc2210001025e02983ae812b151400040918a920002047c53d000102366e9800081171c6400040898de20002042c6dd0001020e36d80008103014c503407f80a6264a03cc053132101de0298a0880eb014c1e3407380a6086a038c053141d01be029892280db014c480406b80a6240a034c6f30001019e029899e80730004506803880cb014c2fd4063873e0002030c0010e322e5472585be80bf2834000405d80a6325c4c8400580020e441cf8161172a0012023c0530781005624b8014802f00042a28ebb0251004e7bf81ff087a004c1fd8a0b002e011a02dc3910001005e0ff843d00a2005c02d405980ba32140248c86808335b40208c8a80a30144680801100b1017600880291ac5016e0e9818a80b3340c6be85611aed00160c1800480ab058c3fa4053873a0002028cc9109fa31b2027c45d1345013622f89a2809711844d140498892268a020c44d134500a622889a28023115c4d1400f8092268a005c5271345002619a89b0800f12144d84001800226f2002c3bd136100060008029000e000401480570dce034c3908005000200a443f883d0be2032c02b800f126a268c1a28195136e04b44d783b3137100160008b750051000600d86c7036a00044c8838d0012090c741804a800300a4000800b10fe20dc41e883510321cf46c580050d6e173c34b8839009a01045268a51021226c2002c3cb000a00a4027813f1c5e0a0c52c8c1b00220622027c697137601363de83bb077220e443f883d0e7a17c441b8819079600141b586c71cd2226c341890d121e061c2e5860b0f2e187a020c8190ab226ec734890d15de243a005c0290002002c0288de1107a1cf441b8663137600a406b88f2801700a4000804d00161b1c298804f0081014612180290a5a21fc41e873d136e23cc43e89ba809f0e3c43c4041805225e4004804111c901360da836b042a0022025cca9129d00a601489b48083090c0774029809621fc41b88190b8e01540da8b3d0486202c58484050a3600a44d1824d080e1ec432082b71176037c02080831c3e26ea025c9b900960e3c01485e3009a0d141e28058809b015402680c70dce00d40388720805300a41c7804a80530154014887f106e206440586c7029226e4038801a805300a4026887f106e1ec40da83590d32015440585e5080a020443f883700aa19041a2848d137201044dd402980aa19040268079036a0d4c025887f106e07540708041161a250c06a8029023634741a2404d825e0152011c0230035011e18089b0808708a471b403f8f361b62012cb6d052e0534012402f898200ba01ec04317a619043b740399d762712001c003033100de00187be806b000c086403380060462017c003046100a6001810e804f000c57940258006)) (q (ReplayFast.packedGroup 5 0x29d40cb8010802b006c002811f012a13a2008c05f000600ec2df8bd30042208c206400d911a0012005c057000b018c43c802d00b626ec0558005001a01e406e80e501c6002c00d805f002a04d40a081eb028607cc4a78343002239ac60b86d31e82377c3a981910ca612dc35087e30f920f3c1878681009a012c00c84f707ce010c2724015800a01e4055801b00be022c1e88ca30f921f143508d8b002a000400b85770b7d00664658a27014e241a00bc7151bbe1b444b6401580f225d47b389c48017006c0558005001a01e4045805f0142025400b800b068600445ae81a91389002e0458079026625d40078ca3015207a409a8143019a33943c58cf6800b001402d805c800b003400c8005001607a4012801b014a1b1400a8079003a190c389401d827204cc1b58e4b00022504007804719d5005600c836b008e001400d80950266002c00c836b004a392c0f48ce5020e00544a48ca30071002e00d80a3000b006400e81070036017c005813306d601542bf8005008e33a200ec01b00be24e2005c00b1271006602d8924801b00b4006892a802b00b402d806f020e01fa002c08b000a02a2006c00d0027016c4a7400d80f2375c3d787b70036017c7b3801b0b3a375c3d887c70f5e1edc6c58a291e82021c3698be1182e0edc6e48bd1001a04142c0855705de08b4264400d9bae1ec43e387af0f6e362c7a0808717c2305c1db8105096e0bbc1e7800d07a1003e007805b0c9a257402d800f0caa25dc317811f19f1003e007802d0c9a190c04e8944801f01e400c800f0b8a0d0c32f864d0cc21b3c1db80131e8200c400a87c7105a13e4012801c80331dd4007c6550c9a190c007801900ee020408f862f0d15009602f801a8033003c326805700cd003e2fa8019004a0d0c3d7833d0f6e003c6e1402580ae32a41218bc90d2d003e36786610cbe003c2fb826d004a3d041db87c9109e0f441e78be1061a07141a185a3004e375c3d784cd09f2155c0f74027826a067c3bb4025876e0d0c3dc87410d421ec441688530f9232a46eb80c117c20f441e78249038a0c341858e370ad6137427085a30b0500661db83430caa193432180191b861a843e489d913ae0f3c08f824e8033018c43c800f04d60dac02383b7056e0d0c32a864d0c8627644eb8019023e18bc6f4803e803317d44ec89d71386027c00c80ec801f19543268643001e009403b80b300d9009602b807116e601aa007c6430c9a19540138025010a0edc1a1865f0cc21b3c0098dc31e8217dc13685f9020600c42bb81cf002a1f1c3e487b1105a1bd41ac8ca909b2030401582510a2a1e1c28e80ff1c5618ac5598c6f001e) (q (ReplayFast.packedGroup 3 0x16c4ba836f0c860024059890d04961d4c00d810700be2712004c079001a25d41db8a43000e293434b877f00122432008c0cb0021002606580348007001400d8003019618e400684e900be394404885cd052a2c3407e80088007000404c801b00be39440488bf1052a03f4007800300762f4c01180b5081a02fc15b8096801f2f5c11f400d801a018c43c400d8026001c03c800f06dd001e00d8063000e03f4006805f10da016c002811f002a014c78084e91ca204c43218061052a07fc206800903d23af403e400780be018c436805b000a015c08f80150c723c042748e510ece022414a805d008e07d4003801f005e) (ReplayFast.packedGroup 2 0x790002001c001800100360254002809f016e033c0618d2103d206744ac40078142006a001c02d00190006016800b0036000c00280990002020c048805f1ca22fc414a800f002221e2001c00d0006018c4484003800600345218079000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32371 : (runProg 6 (evenMask 217) (s32371,get4 s32371 0) p32371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h42 h46 h52 h63 h64 h84 h92 h93 h102 h104 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u3 := (R (R (R (R Z4381 u29 29) u42 42) u93 93) u106 106)
  have u67 := (R (R (R (R Z4382 u29 29) u42 42) u93 93) u106 106)
  have u5 := (R (R (R (R Z4383 u29 29) u42 42) u93 93) u106 106)
  have u69 := (R (R (R (R Z4384 u29 29) u42 42) u93 93) u106 106)
  have good : Claims4 f s32371 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z785,Z5625,Z785,Z785⟩,⟨(R u65 Z1704 65),Z6586,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2652⟩,⟨⟨(R u7 Z314 7),(R (R Z4824 u29 29) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z950 84),Z5968,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1895 u5 5) u38 38),(R (R Z6854 u52 52) u116 116),(R (R Z1895 u5 5) u38 38),(R (R Z1895 u5 5) u38 38)⟩,Z2888⟩,⟨⟨(R Z492 u106 106),Z5241,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u71 Z1172 71),(R (R Z6162 u52 52) u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2217,(R (R Z7375 u52 52) u116 116),Z2217,Z2217⟩,(R u126 Z3200 126)⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z5478,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,⟨(R u92 Z1375 92),Z6352,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u63 Z2415 63),(R (R Z7851 u52 52) u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z810,(R (R Z5754 u42 42) u106 106),Z810,Z810⟩,⟨Z1779,(R Z6634 u104 104),Z1779,Z1779⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u7 Z339 7),Z4876,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1047 u5 5) u29 29),Z6028,(R (R Z1047 u5 5) u29 29),(R (R Z1047 u5 5) u29 29)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z6950,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,(R u121 Z2950 121)⟩,⟨⟨Z531,(R (R Z5313 u29 29) u93 93),Z531,Z531⟩,⟨(R u84 Z1209 84),Z6218,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2248,(R (R Z7520 u52 52) u116 116),Z2248,Z2248⟩,(R Z3315 u127 127)⟩,⟨⟨(R u46 Z670 46),(R (R Z5519 u29 29) u93 93),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u92 Z1443 92),Z6400,(R u92 Z1443 92),(R u92 Z1443 92)⟩,(R u46 Z2456 46),Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z859,(R (R Z5772 u42 42) u106 106),Z859,Z859⟩,⟨(R Z1815 u67 67),(R Z6680 u104 104),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u126 (R u102 Z2818 102) 126)⟩,⟨⟨(R u1 Z396 1),(R (R Z4981 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6066,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z7084,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z557,(R (R Z5377 u42 42) u106 106),Z557,Z557⟩,⟨Z1235,Z6260,Z1235,Z1235⟩,⟨Z2276,Z7701,Z2276,Z2276⟩,Z3339⟩,⟨⟨(R u7 Z710 7),(R (R Z5552 u29 29) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6440,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R (R Z2506 u104 104) u110 110),Z3610⟩⟩,⟨⟨⟨Z247,(R (R Z4774 u42 42) u106 106),Z247,Z247⟩,⟨(R u84 Z904 84),Z5811,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1844 u52 52),Z6720,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u63 Z2843 63)⟩,⟨⟨Z451,(R (R Z5208 u29 29) u93 93),Z451,Z451⟩,⟨(R u7 Z1135 7),Z6114,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2100 57),Z7204,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u92 Z582 92),(R (R Z5433 u42 42) u106 106),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u92 Z1317 92),Z6316,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2310,(R (R Z7796 u52 52) u116 116),Z2310,Z2310⟩,Z3386⟩,⟨⟨(R u71 Z748 71),(R (R Z5581 u29 29) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1652,Z6492,Z1652,Z1652⟩,Z2556,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z794,Z5640,Z794,Z794⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z6596 u52 52) u116 116),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z2658⟩,⟨⟨(R u71 Z320 71),(R (R Z4859 u42 42) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 (R u84 Z998 84) 92),Z5980,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u102 Z1902 102),(R (R Z6872 u52 52) u116 116),(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z2913⟩,⟨⟨Z509,(R (R Z5269 u42 42) u106 106),Z509,Z509⟩,⟨Z1182,Z6172,Z1182,Z1182⟩,⟨Z2223,Z7435,Z2223,Z2223⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z5497,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z6360,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,Z2431,Z3489⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z821 1),(R (R Z5758 u42 42) u106 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1789 u3 3),Z6644,(R Z1789 u3 3),(R Z1789 u3 3)⟩,Z2769⟩,⟨⟨(R u7 Z343 7),(R (R Z4923 u29 29) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1056,Z6038,Z1056,Z1056⟩,⟨(R u7 Z1986 7),Z6983,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2954 121)⟩,⟨⟨(R Z540 u67 67),(R (R Z5327 u29 29) u93 93),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1217,(R (R Z6228 u52 52) u116 116),Z1217,Z1217⟩,⟨Z2252,(R (R Z7562 u52 52) u116 116),Z2252,Z2252⟩,Z3320⟩,⟨⟨Z683,(R (R Z5527 u29 29) u93 93),Z683,Z683⟩,⟨(R u126 Z1544 126),Z6414,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2463,Z3547⟩⟩,⟨⟨⟨Z159,Z3880,Z159,Z159⟩,⟨Z881,(R (R Z5777 u42 42) u106 106),Z881,Z881⟩,⟨Z1819,Z6690,Z1819,Z1819⟩,Z2828⟩,⟨⟨(R u65 Z421 65),(R (R Z4992 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1108,(R Z6082 u104 104),Z1108,Z1108⟩,⟨Z2036,Z7141,Z2036,Z2036⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z569 u28 28),Z5387,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u121 Z1270 121),(R Z6276 u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2287,(R (R Z7774 u52 52) u116 116),Z2287,Z2287⟩,Z3353⟩,⟨⟨(R u7 Z719 7),(R (R Z5561 u29 29) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6448,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u57 Z2515 57),Z3616⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z4781,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨Z915,Z5828,Z915,Z915⟩,⟨Z1859,Z6760,Z1859,Z1859⟩,Z2855⟩,⟨⟨Z461,Z5214,Z461,Z461⟩,⟨(R u7 Z1143 7),Z6122,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),(R (R Z7263 u52 52) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z587,Z5449,Z587,Z587⟩,⟨Z1339,Z6324,Z1339,Z1339⟩,⟨(R Z2342 u110 110),(R (R Z7813 u52 52) u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3417⟩,⟨⟨Z758,Z5593,Z758,Z758⟩,⟨(R u1 Z1666 1),(R Z6514 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z799,(R (R Z5663 u42 42) u106 106),Z799,Z799⟩,⟨(R u102 Z1750 102),(R Z6610 u104 104),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R Z2662 u116 116)⟩,⟨⟨(R u71 Z331 71),(R (R Z4863 u42 42) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1008 84),Z5996,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1923 u69 69),(R (R Z6881 u52 52) u116 116),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R Z2928 u104 104)⟩,⟨⟨(R Z517 u3 3),(R (R Z5274 u42 42) u106 106),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1198,Z6184,Z1198,Z1198⟩,⟨Z2236,Z7460,Z2236,Z2236⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R (R (R (R Z5511 u29 29) u42 42) u93 93) u106 106),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z6376,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,Z2440,Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3841,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z840 65),(R (R Z5763 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1796,(R Z6654 u104 104),Z1796,Z1796⟩,(R u126 Z2803 126)⟩,⟨⟨(R u71 Z363 71),(R (R Z4938 u29 29) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1073 u69 69) u93 93),Z6046,(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨(R u7 Z1993 7),(R (R Z7032 u52 52) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2958 121)⟩,⟨⟨(R Z545 u67 67),(R (R Z5336 u29 29) u93 93),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1222,Z6236,Z1222,Z1222⟩,⟨Z2262,Z7627,Z2262,Z2262⟩,Z3324⟩,⟨⟨Z692,(R (R (R (R Z5543 u29 29) u42 42) u93 93) u106 106),Z692,Z692⟩,⟨Z1553,Z6424,Z1553,Z1553⟩,Z2472,Z3564⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z3885,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R Z887 u20 20),(R (R Z5783 u42 42) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1825,(R (R Z6702 u52 52) u116 116),Z1825,Z1825⟩,(R u63 Z2833 63)⟩,⟨⟨(R u65 Z428 65),(R (R Z5015 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1123,(R (R Z6096 u52 52) u116 116),Z1123,Z1123⟩,⟨(R Z2052 u38 38),(R (R (R Z7165 u52 52) u104 104) u116 116),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z574,(R (R Z5422 u29 29) u93 93),Z574,Z574⟩,⟨(R Z1282 u93 93),(R (R Z6288 u52 52) u116 116),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2292 u106 106),(R (R Z7785 u52 52) u116 116),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3372⟩,⟨⟨(R u7 Z725 7),(R (R Z5567 u29 29) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6464,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2538 121),Z3633⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z4799 u29 29) u93 93),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z938 u3 3) u20 20),Z5848,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R Z1868 u116 116),(R (R Z6791 u52 52) u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z2864⟩,⟨⟨Z467,(R (R Z5222 u29 29) u93 93),Z467,Z467⟩,⟨(R u7 Z1149 7),Z6134,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2131 u106 106),(R (R (R Z7285 u52 52) u104 104) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u92 Z3107 92)⟩,⟨⟨(R u92 Z591 92),(R (R Z5466 u42 42) u106 106),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨Z1358,(R Z6332 u104 104),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7829,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3428⟩,⟨⟨Z774,(R (R Z5611 u42 42) u106 106),Z774,Z774⟩,⟨(R u65 Z1689 65),Z6524,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2611,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3803,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z805,(R (R Z5668 u42 42) u106 106),Z805,Z805⟩,⟨(R Z1762 u106 106),(R (R Z6622 u52 52) u116 116),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2719⟩,⟨⟨(R u7 Z335 7),Z4868,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1023,Z6016,Z1023,Z1023⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z6905,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,(R u57 Z2946 57)⟩,⟨⟨Z522,Z5288,Z522,Z522⟩,⟨(R Z1205 u20 20),Z6200,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2240,(R (R Z7484 u52 52) u116 116),Z2240,Z2240⟩,(R u126 Z3302 126)⟩,⟨⟨(R u46 Z656 46),(R (R Z5515 u29 29) u93 93),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z6392,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,(R Z2452 u127 127),Z3517⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z849 65),(R (R Z5768 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R (R Z6668 u52 52) u116 116),Z1805,Z1805⟩,(R u126 (R u102 Z2812 102) 126)⟩,⟨⟨(R Z386 u104 104),(R (R Z4966 u29 29) u93 93),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1077,Z6054,Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z7073,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z550,(R (R Z5373 u42 42) u106 106),Z550,Z550⟩,⟨(R u84 Z1226 84),Z6244,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2268 u42 42),(R (R Z7658 u52 52) u116 116),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3328⟩,⟨⟨(R Z703 u110 110),(R (R (R (R Z5547 u29 29) u42 42) u93 93) u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u63 Z1562 63),(R Z6432 u104 104),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R (R Z2501 u104 104) u110 110),Z3574⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4744,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z897,Z5794,Z897,Z897⟩,⟨Z1833,(R (R Z6710 u52 52) u116 116),Z1833,Z1833⟩,Z2838⟩,⟨⟨Z440,(R (R Z5019 u42 42) u106 106),Z440,Z440⟩,⟨Z1127,Z6104,Z1127,Z1127⟩,⟨Z2083,Z7185,Z2083,Z2083⟩,(R u57 Z3034 57)⟩,⟨⟨(R u92 Z578 92),(R (R Z5426 u29 29) u93 93),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6298,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2297 46),Z7791,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3378⟩,⟨⟨(R u71 Z740 71),(R (R Z5574 u29 29) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,Z6480,Z1640,Z1640⟩,(R u121 Z2547 121),Z3644⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R (R (R Z4816 u29 29) u42 42) u93 93) u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z943 u3 3),Z5956,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1885,Z6818,Z1885,Z1885⟩,(R Z2875 u127 127)⟩,⟨⟨Z487,(R (R Z5231 u29 29) u93 93),Z487,Z487⟩,⟨(R u71 Z1165 71),(R Z6150 u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2202,Z7298,Z2202,Z2202⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z606,(R (R Z5470 u42 42) u106 106),Z606,Z606⟩,⟨(R Z1365 u28 28),(R (R Z6342 u52 52) u116 116),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2402,(R (R Z7838 u52 52) u116 116),Z2402,Z2402⟩,Z3445⟩,⟨⟨Z779,(R (R Z5615 u42 42) u106 106),Z779,Z779⟩,⟨(R u65 Z1698 65),Z6572,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2632,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z787,Z5628,Z787,Z787⟩,⟨Z1706,Z6588,Z1706,Z1706⟩,Z2655⟩,⟨⟨(R u7 Z315 7),(R (R Z4828 u42 42) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z952 84),Z5970,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1897 u5 5),Z6855,(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z493,Z5244,Z493,Z493⟩,⟨(R u71 Z1174 71),(R (R Z6164 u52 52) u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2219,(R (R (R Z7390 u52 52) u104 104) u116 116),Z2219,Z2219⟩,(R u126 Z3201 126)⟩,⟨⟨Z626,Z5479,Z626,Z626⟩,⟨(R u92 Z1377 92),Z6354,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2423,(R (R Z7852 u52 52) u116 116),Z2423,Z2423⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,(R (R Z5755 u42 42) u106 106),Z811,Z811⟩,⟨Z1782,(R Z6636 u104 104),Z1782,Z1782⟩,Z2761⟩,⟨⟨(R u7 Z340 7),Z4891,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1049 u5 5) u29 29),Z6032,(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,⟨Z1977,(R (R Z6957 u52 52) u116 116),Z1977,Z1977⟩,(R u121 Z2951 121)⟩,⟨⟨Z532,Z5314,Z532,Z532⟩,⟨Z1210,Z6220,Z1210,Z1210⟩,⟨Z2249,Z7535,Z2249,Z2249⟩,Z3317⟩,⟨⟨Z679,(R (R (R (R Z5522 u29 29) u42 42) u93 93) u106 106),Z679,Z679⟩,⟨(R u126 Z1539 126),Z6402,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u46 Z2458 46),Z3528⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z864,(R (R Z5774 u42 42) u106 106),Z864,Z864⟩,⟨(R Z1816 u67 67),(R (R (R Z6682 u52 52) u104 104) u116 116),(R Z1816 u67 67),(R Z1816 u67 67)⟩,Z2825⟩,⟨⟨(R u1 Z398 1),Z4982,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6068,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z7107,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z559,(R (R Z5378 u42 42) u106 106),Z559,Z559⟩,⟨(R u57 Z1239 57),Z6264,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2277,(R (R Z7703 u52 52) u116 116),Z2277,Z2277⟩,Z3341⟩,⟨⟨(R u7 Z713 7),(R (R Z5553 u29 29) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z6442 u52 52) u116 116),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z2507,Z3613⟩⟩,⟨⟨⟨Z259,Z4775,Z259,Z259⟩,⟨(R u84 Z905 84),Z5818,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1846,Z6739,Z1846,Z1846⟩,Z2848⟩,⟨⟨Z452,Z5210,Z452,Z452⟩,⟨(R u7 Z1137 7),Z6116,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2102 57),Z7227,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z3059 121)⟩,⟨⟨Z583,Z5434,Z583,Z583⟩,⟨(R u92 Z1326 92),Z6318,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2332,(R (R Z7801 u52 52) u116 116),Z2332,Z2332⟩,Z3388⟩,⟨⟨(R u71 Z749 71),(R (R Z5582 u29 29) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1656,Z6500,Z1656,Z1656⟩,Z2560,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z795,Z5643,Z795,Z795⟩,⟨(R u102 Z1739 102),Z6598,(R u102 Z1739 102),(R u102 Z1739 102)⟩,Z2659⟩,⟨⟨(R u71 Z321 71),(R (R Z4860 u42 42) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z5984,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u102 Z1903 102),(R (R (R Z6876 u52 52) u104 104) u116 116),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨Z512,(R (R Z5270 u42 42) u106 106),Z512,Z512⟩,⟨Z1184,Z6176,Z1184,Z1184⟩,⟨Z2224,(R (R Z7442 u52 52) u116 116),Z2224,Z2224⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z647 u69 69),Z5500,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u92 Z1423 92),Z6366,(R u92 Z1423 92),(R u92 Z1423 92)⟩,Z2432,Z3491⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),(R (R Z5759 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u3 3),(R (R Z6646 u52 52) u116 116),(R Z1790 u3 3),(R Z1790 u3 3)⟩,Z2770⟩,⟨⟨(R u7 Z344 7),(R (R Z4927 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1062,Z6040,Z1062,Z1062⟩,⟨(R u7 Z1987 7),(R (R Z6990 u52 52) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z541 u67 67),(R (R (R (R Z5330 u29 29) u42 42) u93 93) u106 106),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u84 Z1219 84),Z6230,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2259,(R (R Z7603 u52 52) u116 116),Z2259,Z2259⟩,Z3321⟩,⟨⟨Z686,(R (R Z5529 u29 29) u93 93),Z686,Z686⟩,⟨(R u126 Z1545 126),Z6416,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u46 Z2465 46),Z3548⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3881,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨Z882,(R (R Z5779 u42 42) u106 106),Z882,Z882⟩,⟨Z1820,(R (R Z6694 u52 52) u116 116),Z1820,Z1820⟩,Z2829⟩,⟨⟨(R u65 Z422 65),(R (R Z5012 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1113,(R Z6084 u104 104),Z1113,Z1113⟩,⟨Z2047,(R (R Z7143 u52 52) u116 116),Z2047,Z2047⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z570 u28 28),(R (R Z5418 u29 29) u93 93),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u121 Z1271 121),Z6280,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2289 u106 106),Z7775,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3355⟩,⟨⟨(R u7 Z720 7),(R (R Z5562 u29 29) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,Z6450,Z1606,Z1606⟩,(R u57 Z2518 57),Z3619⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4782,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z917,Z5829,Z917,Z917⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z6762 u52 52) u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,Z2857⟩,⟨⟨(R Z462 u42 42),Z5217,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u7 Z1145 7),Z6124,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),Z7264,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u92 Z588 92),Z5451,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨Z1341,Z6326,Z1341,Z1341⟩,⟨(R Z2344 u110 110),(R (R Z7815 u52 52) u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3422⟩,⟨⟨Z764,(R (R Z5608 u42 42) u106 106),Z764,Z764⟩,⟨(R u1 Z1668 1),(R Z6516 u104 104),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2596,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z800,(R (R Z5664 u42 42) u106 106),Z800,Z800⟩,⟨(R u102 Z1751 102),(R Z6612 u104 104),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R Z2663 u116 116)⟩,⟨⟨(R u71 Z332 71),(R (R Z4864 u42 42) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z6004,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u102 Z1956 102),Z6892,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨(R Z518 u3 3),(R (R Z5275 u42 42) u106 106),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1202,Z6188,Z1202,Z1202⟩,⟨Z2237,(R (R Z7472 u52 52) u116 116),Z2237,Z2237⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z652,(R (R Z5512 u29 29) u93 93),Z652,Z652⟩,⟨(R u92 Z1430 92),Z6378,(R u92 Z1430 92),(R u92 Z1430 92)⟩,(R Z2448 u127 127),Z3501⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z843 65),(R (R Z5764 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,(R Z6656 u104 104),Z1797,Z1797⟩,(R u126 (R u102 Z2806 102) 126)⟩,⟨⟨(R u71 Z365 71),(R (R Z4942 u42 42) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1074 u69 69) u93 93),Z6048,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u7 Z1995 7),Z7049,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2959 121)⟩,⟨⟨Z546,(R (R Z5337 u29 29) u93 93),Z546,Z546⟩,⟨Z1223,Z6238,Z1223,Z1223⟩,⟨(R Z2263 u42 42),(R (R Z7628 u52 52) u116 116),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3325⟩,⟨⟨(R Z700 u110 110),(R (R (R (R Z5544 u29 29) u42 42) u93 93) u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1558,Z6426,Z1558,Z1558⟩,Z2486,Z3566⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),Z3886,(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨(R u84 Z891 84),(R (R Z5784 u42 42) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1827,(R (R Z6704 u52 52) u116 116),Z1827,Z1827⟩,(R u63 Z2834 63)⟩,⟨⟨(R u65 Z430 65),(R (R Z5016 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1124,Z6098,Z1124,Z1124⟩,⟨(R Z2053 u38 38),(R (R Z7168 u52 52) u116 116),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u92 Z575 92),(R (R Z5423 u29 29) u93 93),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1288,Z6292,Z1288,Z1288⟩,⟨(R Z2294 u106 106),(R Z7787 u104 104),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3373⟩,⟨⟨(R u71 Z733 71),(R (R Z5568 u29 29) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6468,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2541 121),Z3635⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z4803 u42 42) u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z940 u3 3) u20 20),Z5864,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6794,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R Z2872 u127 127)⟩,⟨⟨Z472,(R (R (R (R Z5225 u29 29) u42 42) u93 93) u106 106),Z472,Z472⟩,⟨(R u71 Z1158 71),Z6136,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,Z7287,Z2189,Z2189⟩,(R u92 Z3116 92)⟩,⟨⟨(R u92 Z592 92),(R (R Z5467 u42 42) u106 106),(R u92 Z592 92),(R u92 Z592 92)⟩,⟨Z1360,Z6334,Z1360,Z1360⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z7830 u52 52) u116 116),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3437⟩,⟨⟨Z775,(R (R Z5612 u42 42) u106 106),Z775,Z775⟩,⟨(R u65 Z1692 65),(R (R Z6526 u52 52) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2612 u116 116),Z3703⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3805,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z807,(R (R Z5670 u42 42) u106 106),Z807,Z807⟩,⟨Z1765,Z6628,Z1765,Z1765⟩,Z2735⟩,⟨⟨(R u7 Z336 7),Z4869,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1027,Z6020,Z1027,Z1027⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z6906,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,(R u57 Z2947 57)⟩,⟨⟨Z523,Z5303,Z523,Z523⟩,⟨Z1206,Z6208,Z1206,Z1206⟩,⟨Z2241,Z7503,Z2241,Z2241⟩,(R u126 Z3304 126)⟩,⟨⟨Z657,(R (R Z5516 u29 29) u93 93),Z657,Z657⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z6394 u52 52) u116 116),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,(R Z2453 u127 127),Z3519⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z851 65),(R (R Z5769 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,Z6672,Z1808,Z1808⟩,(R u126 Z2813 126)⟩,⟨⟨Z387,(R (R (R (R Z4969 u29 29) u42 42) u93 93) u106 106),Z387,Z387⟩,⟨Z1079,Z6056,Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z7078,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z551,(R (R Z5374 u42 42) u106 106),Z551,Z551⟩,⟨(R u84 Z1227 84),Z6248,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2273,(R (R (R Z7680 u52 52) u104 104) u116 116),Z2273,Z2273⟩,Z3333⟩,⟨⟨(R Z704 u110 110),(R (R (R (R Z5548 u29 29) u42 42) u93 93) u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u63 Z1563 63),Z6434,(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R (R Z2502 u104 104) u110 110),Z3575⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4749,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z901 84),Z5799,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1836,(R (R Z6712 u52 52) u116 116),Z1836,Z1836⟩,(R u63 Z2839 63)⟩,⟨⟨Z441,Z5048,Z441,Z441⟩,⟨Z1128,Z6108,Z1128,Z1128⟩,⟨(R u57 Z2095 57),Z7198,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3046 121)⟩,⟨⟨Z579,(R (R Z5427 u29 29) u93 93),Z579,Z579⟩,⟨(R (R Z1312 u28 28) u58 58),Z6300,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2299 46),(R (R Z7792 u52 52) u116 116),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3382⟩,⟨⟨(R u71 Z742 71),(R (R Z5577 u29 29) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u92 Z1644 92),Z6484,(R u92 Z1644 92),(R u92 Z1644 92)⟩,(R u121 Z2548 121),Z3645⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z4818 u29 29) u93 93),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z945 84),Z5960,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1888,(R (R Z6827 u52 52) u116 116),Z1888,Z1888⟩,(R Z2876 u127 127)⟩,⟨⟨(R Z488 u106 106),(R (R Z5232 u29 29) u93 93),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u71 Z1167 71),(R Z6152 u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R (R Z7351 u52 52) u116 116),Z2207,Z2207⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R Z620 u5 5) u29 29),(R (R Z5471 u42 42) u106 106),(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,⟨(R u92 Z1372 92),(R (R Z6344 u52 52) u116 116),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u63 Z2404 63),(R (R (R Z7844 u52 52) u104 104) u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3446⟩,⟨⟨Z780,Z5617,Z780,Z780⟩,⟨(R u65 Z1700 65),Z6576,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2634 u52 52),Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z788,Z5629,Z788,Z788⟩,⟨Z1712,Z6592,Z1712,Z1712⟩,Z2656⟩,⟨⟨(R u7 Z316 7),Z4836,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z969 u67 67),Z5972,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u102 Z1899 102),(R (R Z6861 u52 52) u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z499,(R (R Z5248 u42 42) u106 106),Z499,Z499⟩,⟨(R u71 Z1175 71),Z6166,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2220,Z7392,Z2220,Z2220⟩,(R u126 Z3203 126)⟩,⟨⟨Z629,Z5483,Z629,Z629⟩,⟨Z1384,Z6356,Z1384,Z1384⟩,Z2428,Z3472⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),(R (R Z5756 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u3 3),Z6638,(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2766⟩,⟨⟨(R u7 Z341 7),Z4898,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1050,Z6034,Z1050,Z1050⟩,⟨(R u7 Z1981 7),Z6973,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2952 121)⟩,⟨⟨Z535,(R (R Z5317 u42 42) u106 106),Z535,Z535⟩,⟨(R u84 Z1213 84),Z6224,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2250,(R (R Z7537 u52 52) u116 116),Z2250,Z2250⟩,Z3318⟩,⟨⟨Z680,(R (R Z5523 u29 29) u93 93),Z680,Z680⟩,⟨(R u126 Z1541 126),Z6404,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2459,Z3545⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,⟨Z869,(R (R Z5775 u42 42) u106 106),Z869,Z869⟩,⟨(R Z1817 u67 67),(R (R (R Z6684 u52 52) u104 104) u116 116),(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2826⟩,⟨⟨(R u65 Z415 65),Z4983,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1103,Z6076,Z1103,Z1103⟩,⟨(R Z2024 u104 104),Z7137,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3018⟩,⟨⟨Z561,(R (R Z5379 u42 42) u106 106),Z561,Z561⟩,⟨(R u57 Z1244 57),Z6268,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2285,Z7727,Z2285,Z2285⟩,Z3351⟩,⟨⟨(R u7 Z714 7),(R (R Z5554 u29 29) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z6444 u52 52) u116 116),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u57 Z2509 57),Z3614⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4778,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u84 Z906 84),Z5820,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1848,Z6744,Z1848,Z1848⟩,Z2852⟩,⟨⟨Z454,(R (R Z5212 u42 42) u106 106),Z454,Z454⟩,⟨(R u7 Z1139 7),Z6118,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2105 u42 42),Z7261,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u92 Z584 92),Z5439,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u92 Z1328 92),Z6320,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2334,(R (R Z7806 u52 52) u116 116),Z2334,Z2334⟩,Z3390⟩,⟨⟨(R u71 Z751 71),(R (R Z5588 u42 42) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,Z6508,Z1659,Z1659⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3778,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z797,Z5644,Z797,Z797⟩,⟨Z1741,Z6600,Z1741,Z1741⟩,(R Z2660 u116 116)⟩,⟨⟨(R u71 Z322 71),(R (R Z4861 u42 42) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z5988,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u102 Z1905 102),Z6878,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R Z2926 u116 116)⟩,⟨⟨(R Z514 u3 3),(R (R Z5272 u42 42) u106 106),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1196,Z6180,Z1196,Z1196⟩,⟨Z2232,(R Z7456 u104 104),Z2232,Z2232⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z5501,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z6368,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,Z2434,Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z825 1),(R (R Z5761 u42 42) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1791 u3 3),(R (R Z6648 u52 52) u116 116),(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z2771⟩,⟨⟨(R u71 Z361 71),Z4930,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1070 u69 69) u93 93),Z6042,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u7 Z1990 7),(R (R Z7007 u52 52) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z543 u67 67),(R (R Z5332 u29 29) u93 93),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u84 Z1220 84),Z6232,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2260,(R (R Z7616 u52 52) u116 116),Z2260,Z2260⟩,Z3322⟩,⟨⟨Z689,(R (R Z5530 u29 29) u93 93),Z689,Z689⟩,⟨(R u126 Z1546 126),Z6418,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u46 Z2467 46),Z3550⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3882,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z884,(R (R Z5780 u42 42) u106 106),Z884,Z884⟩,⟨Z1822,Z6698,Z1822,Z1822⟩,(R u63 Z2830 63)⟩,⟨⟨(R u65 Z424 65),(R (R Z5013 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1114,Z6092,Z1114,Z1114⟩,⟨Z2048,Z7144,Z2048,Z2048⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z571 u28 28),(R (R Z5419 u29 29) u93 93),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u121 Z1276 121),Z6284,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2290 u106 106),(R (R Z7780 u52 52) u116 116),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3357⟩,⟨⟨(R u7 Z722 7),(R (R Z5563 u29 29) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,Z6452,Z1614,Z1614⟩,(R u57 Z2524 57),Z3620⟩⟩,⟨⟨⟨(R u102 Z286 102),(R (R Z4785 u29 29) u93 93),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z932,Z5832,Z932,Z932⟩,⟨(R Z1866 u104 104),(R (R Z6777 u52 52) u116 116),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2858⟩,⟨⟨(R Z464 u42 42),Z5218,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u7 Z1146 7),Z6126,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R (R Z7270 u52 52) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u92 Z589 92),(R (R Z5464 u42 42) u106 106),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1353,Z6328,Z1353,Z1353⟩,⟨(R Z2345 u110 110),(R (R (R Z7825 u52 52) u104 104) u116 116),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3425⟩,⟨⟨Z770,(R (R Z5609 u42 42) u106 106),Z770,Z770⟩,⟨(R u1 Z1672 1),Z6518,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2607 u116 116),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z802,(R (R Z5665 u42 42) u106 106),Z802,Z802⟩,⟨Z1754,Z6616,Z1754,Z1754⟩,(R Z2664 u116 116)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4865 u42 42) u106 106),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z6008,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u102 Z1957 102),(R (R Z6899 u52 52) u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨(R Z519 u3 3),Z5279,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1203 u20 20),Z6192,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2238,(R (R (R Z7481 u52 52) u104 104) u116 116),Z2238,Z2238⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z653,(R (R Z5513 u29 29) u93 93),Z653,Z653⟩,⟨(R u92 (R u84 Z1431 84) 92),Z6380,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,(R Z2450 u127 127),Z3503⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z845 65),(R (R Z5765 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1799,Z6664,Z1799,Z1799⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z366 71),(R (R Z4952 u29 29) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1075 u69 69) u93 93),Z6050,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R u7 Z1996 7),(R (R Z7051 u52 52) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2960 121)⟩,⟨⟨Z547,(R (R Z5342 u42 42) u106 106),Z547,Z547⟩,⟨Z1224,Z6240,Z1224,Z1224⟩,⟨(R Z2264 u42 42),Z7634,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3326⟩,⟨⟨(R Z701 u110 110),(R (R (R (R Z5545 u29 29) u42 42) u93 93) u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1559,Z6428,Z1559,Z1559⟩,Z2487,Z3570⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4741 u42 42) u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z892 84),(R (R Z5786 u42 42) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1829,Z6706,Z1829,Z1829⟩,(R u63 Z2836 63)⟩,⟨⟨(R u65 Z431 65),(R (R Z5017 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1125,Z6100,Z1125,Z1125⟩,⟨(R Z2054 u38 38),(R (R Z7172 u52 52) u116 116),(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u57 Z3032 57)⟩,⟨⟨Z576,(R (R Z5424 u29 29) u93 93),Z576,Z576⟩,⟨Z1296,Z6294,Z1296,Z1296⟩,⟨Z2295,(R (R (R Z7789 u52 52) u104 104) u116 116),Z2295,Z2295⟩,Z3375⟩,⟨⟨(R u71 Z736 71),(R (R Z5570 u29 29) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u92 Z1637 92),Z6472,(R u92 Z1637 92),(R u92 Z1637 92)⟩,(R u121 Z2542 121),Z3641⟩⟩,⟨⟨⟨Z290,(R (R Z4813 u29 29) u93 93),Z290,Z290⟩,⟨(R (R Z941 u3 3) u20 20),Z5866,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6795,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R Z2873 u127 127)⟩,⟨⟨Z477,(R (R Z5227 u29 29) u93 93),Z477,Z477⟩,⟨(R u71 Z1161 71),Z6144,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,(R (R Z7288 u52 52) u116 116),Z2194,Z2194⟩,(R Z3118 u116 116)⟩,⟨⟨Z594,(R (R Z5468 u42 42) u106 106),Z594,Z594⟩,⟨(R Z1363 u28 28),Z6338,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z7832 u52 52) u116 116),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3441⟩,⟨⟨Z776,(R (R Z5613 u42 42) u106 106),Z776,Z776⟩,⟨(R u65 Z1694 65),(R (R Z6528 u52 52) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2613,Z3716⟩⟩⟩,⟨⟨⟨⟨Z35,Z3806,Z35,Z35⟩,⟨Z808,Z5691,Z808,Z808⟩,⟨Z1770,Z6630,Z1770,Z1770⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u7 Z337 7),Z4870,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1044 u5 5) u29 29),(R (R Z6022 u52 52) u116 116),(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z6923,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z526,Z5304,Z526,Z526⟩,⟨(R Z1207 u20 20),Z6212,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2242,(R (R Z7510 u52 52) u116 116),Z2242,Z2242⟩,(R u126 Z3305 126)⟩,⟨⟨Z663,(R (R Z5517 u29 29) u93 93),Z663,Z663⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z6396 u52 52) u116 116),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,Z2454,Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z854 65),(R (R Z5770 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u67 67),(R Z6674 u104 104),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u126 (R u102 Z2815 102) 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z4976 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1082,Z6058,Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R (R Z7080 u52 52) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2964 121)⟩,⟨⟨Z553,(R (R Z5375 u42 42) u106 106),Z553,Z553⟩,⟨Z1228,Z6252,Z1228,Z1228⟩,⟨Z2274,Z7682,Z2274,Z2274⟩,Z3335⟩,⟨⟨Z705,(R (R (R (R Z5549 u29 29) u42 42) u93 93) u106 106),Z705,Z705⟩,⟨(R Z1574 u29 29),Z6436,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R Z2503 u110 110),Z3579⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4769,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z902 84),Z5800,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1842 u52 52),Z6717,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u63 Z2840 63)⟩,⟨⟨Z443,(R (R Z5194 u29 29) u93 93),Z443,Z443⟩,⟨Z1129,Z6110,Z1129,Z1129⟩,⟨(R u57 Z2097 57),(R (R Z7200 u52 52) u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u92 Z580 92),(R (R Z5428 u29 29) u93 93),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 Z1315 92),Z6304,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u46 Z2300 46),Z7793,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3384⟩,⟨⟨(R u71 Z745 71),(R (R Z5578 u29 29) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1646,(R (R Z6486 u52 52) u116 116),Z1646,Z1646⟩,(R u121 Z2550 121),Z3649⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4821 u29 29) u93 93),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z947 84),Z5962,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1893 u5 5) u38 38),(R (R Z6837 u52 52) u116 116),(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,(R Z2877 u127 127)⟩,⟨⟨(R Z489 u106 106),(R (R Z5237 u42 42) u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u71 Z1169 71),Z6154,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,Z7367,Z2212,Z2212⟩,(R u126 Z3197 126)⟩,⟨⟨(R Z621 u5 5),Z5473,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u92 Z1373 92),Z6348,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u63 Z2407 63),(R (R (R Z7846 u52 52) u104 104) u116 116),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3447⟩,⟨⟨Z782,Z5618,Z782,Z782⟩,⟨(R u65 Z1701 65),Z6580,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2635 u52 52),Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z791,Z5639,Z791,Z791⟩,⟨Z1715,(R (R Z6594 u52 52) u116 116),Z1715,Z1715⟩,Z2657⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4839 u42 42) u106 106),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u84 Z997 84),Z5976,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1900 102),(R (R Z6867 u52 52) u116 116),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z503,(R (R Z5268 u42 42) u106 106),Z503,Z503⟩,⟨Z1177,Z6168,Z1177,Z1177⟩,⟨Z2222,(R (R Z7393 u52 52) u116 116),Z2222,Z2222⟩,(R u126 Z3204 126)⟩,⟨⟨Z632,Z5496,Z632,Z632⟩,⟨Z1393,Z6358,Z1393,Z1393⟩,Z2429,Z3488⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),(R (R Z5757 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1788 u3 3),Z6640,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2767⟩,⟨⟨(R u7 Z342 7),Z4901,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1053,Z6036,Z1053,Z1053⟩,⟨(R u7 Z1984 7),(R (R Z6980 u52 52) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2953 121)⟩,⟨⟨Z538,Z5325,Z538,Z538⟩,⟨(R u84 Z1215 84),(R (R Z6226 u52 52) u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2251,(R (R (R Z7559 u52 52) u104 104) u116 116),Z2251,Z2251⟩,Z3319⟩,⟨⟨Z681,(R (R Z5524 u29 29) u93 93),Z681,Z681⟩,⟨(R u126 Z1542 126),Z6408,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2461,Z3546⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨Z873,(R (R Z5776 u42 42) u106 106),Z873,Z873⟩,⟨Z1818,(R Z6688 u104 104),Z1818,Z1818⟩,(R u63 Z2827 63)⟩,⟨⟨(R u65 Z418 65),Z4987,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1105,Z6080,Z1105,Z1105⟩,⟨Z2035,(R Z7140 u104 104),Z2035,Z2035⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z564,(R (R Z5380 u42 42) u106 106),Z564,Z564⟩,⟨(R u57 Z1245 57),Z6272,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2286,(R (R Z7728 u52 52) u116 116),Z2286,Z2286⟩,Z3352⟩,⟨⟨(R u7 Z716 7),(R (R Z5559 u29 29) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1604 u127 127),Z6446,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u57 Z2512 57),Z3615⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z4780,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z910,Z5821,Z910,Z910⟩,⟨Z1853,(R (R Z6746 u52 52) u116 116),Z1853,Z1853⟩,Z2854⟩,⟨⟨Z457,Z5213,Z457,Z457⟩,⟨(R u7 Z1141 7),Z6120,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),Z7262,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3071⟩,⟨⟨(R u92 Z586 92),(R (R Z5444 u42 42) u106 106),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1331,Z6322,Z1331,Z1331⟩,⟨Z2336,(R (R (R Z7810 u52 52) u104 104) u116 116),Z2336,Z2336⟩,Z3413⟩,⟨⟨Z754,Z5591,Z754,Z754⟩,⟨(R u1 Z1663 1),Z6512,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z798,Z5647,Z798,Z798⟩,⟨(R u102 Z1744 102),Z6604,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R Z2661 u116 116)⟩,⟨⟨(R u71 Z330 71),(R (R Z4862 u42 42) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z5994,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1911,(R (R Z6879 u52 52) u116 116),Z1911,Z1911⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨(R Z515 u3 3),(R (R Z5273 u42 42) u106 106),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1197,Z6182,Z1197,Z1197⟩,⟨Z2233,(R (R Z7459 u52 52) u116 116),Z2233,Z2233⟩,(R u63 Z3231 63)⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5506,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z6372,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,Z2438,Z3498⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z827 1),(R (R Z5762 u42 42) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1794,Z6652,Z1794,Z1794⟩,(R u126 Z2800 126)⟩,⟨⟨(R u71 Z362 71),Z4933,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1072 u69 69),Z6044,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1992 7),Z7031,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z544 u67 67),(R (R Z5335 u29 29) u93 93),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u84 Z1221 84),Z6234,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2261,(R (R (R Z7625 u52 52) u104 104) u116 116),Z2261,Z2261⟩,Z3323⟩,⟨⟨Z690,(R (R (R (R Z5542 u29 29) u42 42) u93 93) u106 106),Z690,Z690⟩,⟨(R Z1547 u93 93),Z6420,(R Z1547 u93 93),(R Z1547 u93 93)⟩,(R u46 Z2469 46),Z3563⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3883,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R Z885 u20 20),(R (R Z5781 u42 42) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1823,Z6700,Z1823,Z1823⟩,Z2831⟩,⟨⟨(R u65 Z427 65),(R (R Z5014 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1118,(R (R Z6094 u52 52) u116 116),Z1118,Z1118⟩,⟨Z2049,(R (R Z7156 u52 52) u116 116),Z2049,Z2049⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z573,(R (R (R (R Z5421 u29 29) u42 42) u93 93) u106 106),Z573,Z573⟩,⟨(R u121 Z1277 121),(R (R Z6286 u52 52) u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2291 u106 106),Z7783,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3359⟩,⟨⟨(R u7 Z723 7),(R (R Z5566 u29 29) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6460,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2535 121),Z3632⟩⟩,⟨⟨⟨Z287,(R (R Z4789 u42 42) u106 106),Z287,Z287⟩,⟨Z935,Z5845,Z935,Z935⟩,⟨(R (R Z1867 u104 104) u116 116),Z6789,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z2863⟩,⟨⟨(R Z465 u42 42),Z5220,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u7 Z1148 7),Z6128,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R (R Z7276 u52 52) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z590,(R (R Z5465 u42 42) u106 106),Z590,Z590⟩,⟨Z1355,(R Z6330 u104 104),Z1355,Z1355⟩,⟨(R Z2346 u110 110),(R (R Z7828 u52 52) u116 116),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3427⟩,⟨⟨Z771,(R (R Z5610 u42 42) u106 106),Z771,Z771⟩,⟨(R u1 Z1674 1),Z6520,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R Z2608 u116 116),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z803,(R (R Z5666 u42 42) u106 106),Z803,Z803⟩,⟨(R u102 Z1757 102),Z6620,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2665⟩,⟨⟨Z334,(R (R Z4866 u42 42) u106 106),Z334,Z334⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z6012 u104 104),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1969 102),Z6903,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u57 Z2945 57)⟩,⟨⟨Z520,Z5282,Z520,Z520⟩,⟨(R Z1204 u20 20),Z6198,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2239,Z7483,Z2239,Z2239⟩,(R u126 Z3301 126)⟩,⟨⟨Z654,(R (R Z5514 u29 29) u93 93),Z654,Z654⟩,⟨(R u92 (R u84 Z1434 84) 92),Z6390,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,(R Z2451 u127 127),Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z847 65),(R (R Z5766 u42 42) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1802,(R (R Z6666 u52 52) u116 116),Z1802,Z1802⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z368 71),(R (R Z4956 u42 42) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1076,Z6052,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z7059,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z548,(R (R Z5353 u42 42) u106 106),Z548,Z548⟩,⟨(R u84 Z1225 84),Z6242,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2266 u42 42),(R (R Z7641 u52 52) u116 116),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3327⟩,⟨⟨(R Z702 u110 110),(R (R (R (R Z5546 u29 29) u42 42) u93 93) u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u63 Z1560 63),(R Z6430 u104 104),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2499,Z3572⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4743,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z894 84),Z5793,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1831,Z6708,Z1831,Z1831⟩,Z2837⟩,⟨⟨Z436,(R (R Z5018 u42 42) u106 106),Z436,Z436⟩,⟨Z1126,Z6102,Z1126,Z1126⟩,⟨Z2055,Z7179,Z2055,Z2055⟩,(R u57 Z3033 57)⟩,⟨⟨Z577,(R (R Z5425 u29 29) u93 93),Z577,Z577⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6296,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2296 46),(R Z7790 u104 104),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3376⟩,⟨⟨(R u71 Z739 71),(R (R Z5573 u29 29) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u92 Z1638 92),(R Z6476 u104 104),(R u92 Z1638 92),(R u92 Z1638 92)⟩,(R u121 Z2544 121),Z3642⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z4814 u29 29) u93 93),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z942 u3 3) u20 20),Z5869,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1871,(R (R Z6816 u52 52) u116 116),Z1871,Z1871⟩,Z2874⟩,⟨⟨Z483,(R (R Z5230 u29 29) u93 93),Z483,Z483⟩,⟨(R u71 Z1163 71),Z6148,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2200,Z7289,Z2200,Z2200⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z599,(R (R Z5469 u42 42) u106 106),Z599,Z599⟩,⟨(R Z1364 u28 28),Z6340,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,(R (R (R Z7835 u52 52) u104 104) u116 116),Z2401,Z2401⟩,Z3443⟩,⟨⟨Z777,(R (R Z5614 u42 42) u106 106),Z777,Z777⟩,⟨(R u65 Z1695 65),Z6532,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2626,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3821,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z809,(R (R Z5753 u42 42) u106 106),Z809,Z809⟩,⟨Z1773,Z6632,Z1773,Z1773⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u7 Z338 7),Z4872,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1046 u5 5),(R (R Z6024 u52 52) u116 116),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6937,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u121 Z2949 121)⟩,⟨⟨Z529,Z5307,Z529,Z529⟩,⟨(R Z1208 u20 20),(R Z6216 u104 104),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2247,Z7513,Z2247,Z2247⟩,(R u126 Z3306 126)⟩,⟨⟨(R u46 Z665 46),(R (R Z5518 u29 29) u93 93),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z6398,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,(R u46 Z2455 46),Z3522⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),(R (R Z5771 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u67 67),(R Z6678 u104 104),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z4977 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1088,Z6060,Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z7083,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z555,(R (R Z5376 u42 42) u106 106),Z555,Z555⟩,⟨Z1232,Z6258,Z1232,Z1232⟩,⟨Z2275,(R (R Z7683 u52 52) u116 116),Z2275,Z2275⟩,Z3337⟩,⟨⟨(R u7 Z707 7),(R (R Z5551 u29 29) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1600 u93 93),Z6438,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R (R Z2504 u104 104) u110 110),Z3609⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4771,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u84 Z903 84),Z5804,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1843 u52 52),Z6719,(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u63 Z2842 63)⟩,⟨⟨Z446,(R (R Z5198 u42 42) u106 106),Z446,Z446⟩,⟨(R u7 Z1132 7),Z6112,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),Z7203,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3048 121)⟩,⟨⟨Z581,(R (R Z5429 u29 29) u93 93),Z581,Z581⟩,⟨(R u92 Z1316 92),Z6308,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u46 Z2304 46),Z7795,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3385⟩,⟨⟨(R u71 Z746 71),(R (R Z5579 u29 29) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u92 Z1649 92),(R (R Z6488 u52 52) u116 116),(R u92 Z1649 92),(R u92 Z1649 92)⟩,(R u121 Z2551 121),Z3651⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4822 u29 29) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z948 84),Z5964,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1894 u5 5) u38 38),Z6852,(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,Z2878⟩,⟨⟨(R Z490 u106 106),Z5239,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u71 Z1171 71),Z6160,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2213,(R (R Z7368 u52 52) u116 116),Z2213,Z2213⟩,(R u126 Z3199 126)⟩,⟨⟨(R (R Z623 u5 5) u29 29),Z5476,(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,⟨(R u92 Z1374 92),Z6350,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u63 Z2413 63),(R (R Z7849 u52 52) u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3469⟩,⟨⟨Z783,Z5619,Z783,Z783⟩,⟨(R u65 Z1703 65),(R Z6584 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2651,Z3729⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32371 ok32371)
